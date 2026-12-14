#!/usr/bin/env python3
"""Offline proof verification given an installed Lean/Mathlib pair.

Use the archived sources or extract_abc.py to populate the working directory.
No OAI, reduction or application object files are distributed. The default
build regenerates all of them. The optional retry flag is for interrupted,
local builds only.
"""
import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import time
import zipfile

import build_abc as build
import compact
import sources
from extract_abc import NAME

HERE = Path(__file__).resolve().parent
FORMAL = '9097e2f90e66d2f6244209cb1c07f7120d17ec53'
OTHER = {
    'R1':'f1a7b6f93dfda2032585c4dfd3d11c40db0b37b57da1933ca01ecfab10f72f2d',
    'R3':'f0f8a99f07b9c54204ca87284daa385445875e285e52899a6b9ac1f4274639ab',
}
MODS = ['Statement137','Reduction137','Fixed137','Polynomial137',
        'ThreeTerms','Windows137','Close137','Solution137',
        'ChooseBound','ChooseUpper','ChooseMany','Rows','Seven','High','Uniform',
        'Quantitative137','Short137','Counts','Band','Minimum','Sharp137',
        'Near','Localize','Half','Ramanujan','ExactMin','Conclusions137',
        'Inclusive137','ShiftBound137','Extensions137','Positions137','All137',
        'Fold137','Loss137','FoldLoss137','Cluster137','RowContent137','Pell137',
        'Density137','Joint137','FoldMain137','Example137','Suite137']
MOVING = ['Range137','Transition137','Linear137','Outer137','Moving137','Jumps137',
          'Average137','Break137','PrimeBase137','PrimeTable137','Tail137','ThreeBands137',
          'Hundred137','Threshold137']
CONSEQUENCES = ['Center137','Consequences137']
FIVE = ['SixRatio137','Five137']
EFFECTIVE = ['ExplicitLow137','ExplicitHigh137','Effective137','ExplicitPair137','ExplicitFrontier137']
EXACT = ['Quotient137','Weights137','Table420','Bands420','Burn420','PrimeRange137',
         'Refined137','ExplicitTail137','ExplicitMinimum137','Theta420','Outer420','Edge420','ExplicitRam137']
AX = '[propext, Classical.choice, Quot.sound]'

def sha(data):
    return hashlib.sha256(data).hexdigest()

def put(file, raw):
    file.parent.mkdir(parents=True, exist_ok=True)
    if file.exists() and file.read_bytes()==raw:
        return
    file.write_bytes(raw)

def upstream(base, archive, squares=False):
    """Extract only the expected files, checking every byte against the pins."""
    def take(name):
        if archive:
            return archive.read(name)
        return (base/name).read_bytes()
    manifest=take('closure.json')
    g=json.loads(manifest)
    if build.graph_hash(g)!=build.GRAPH_HASH:
        raise ValueError('unexpected source manifest')
    put(base/'closure.json',manifest)
    if squares:g=build.square_graph(g)
    for k,info in g['modules'].items():
        if not NAME.fullmatch(k):
            raise ValueError(k)
        name='src/'+k.replace('.','/')+'.lean'
        data=take(name)
        if hashlib.sha1(b'blob '+str(len(data)).encode()+b'\0'+data).hexdigest()!=info['sha']:
            raise ValueError(name)
        put(base/name,data)
    print('verified',len(g['modules']),'OpenAI files against the pinned graph', flush=True)
    all_lts={a:c for a,b,c,d in sources.ITEMS}
    all_lts.update(OTHER)
    for label,digest in all_lts.items():
        name='lts/pinned-factors.'+label+'.lean'
        data=take(name)
        if sha(data)!=digest:
            raise ValueError(name)
        put(base/name,data)
    for label,folder,digest,module in sources.ITEMS:
        raw=(base/'lts'/('pinned-factors.'+label+'.lean')).read_bytes()
        if (HERE/(module+'.lean')).read_text(encoding='utf-8')!=sources.render(label,raw):
            raise ValueError('generated module does not match original '+module)
    print('verified 5 LTS sources and 3 adapted modules', flush=True)

def audit_names(text):
    return re.findall(r'^#print axioms\s+(\S+)',text,flags=re.M)

def check_axioms(names, out):
    for name in names:
        # The polynomial identity is proved by ring and has only propext.
        expected='[propext]' if name=='E137Proof.Cubic.identity' else AX
        if ("'"+name+"' depends on axioms: "+expected) not in out:
            raise ValueError('missing or unexpected axiom report for '+name)
    if 'sorryAx' in out or re.search(r'\b(declaration uses|declaration contains).*sorry',out):
        raise ValueError('unverified proof')
    return names

def command_args():
    a=argparse.ArgumentParser(description=__doc__)
    a.add_argument('work',type=Path,help='write build files here')
    a.add_argument('--toolchain',type=Path,help='the installation containing bin/lean')
    p=a.add_mutually_exclusive_group()
    p.add_argument('--mathlib',type=Path,help='4.34.1 mode, path to the pinned Mathlib checkout')
    p.add_argument('--formal',type=Path,help='4.33.1 mode, path to the pinned Formal Conjectures checkout')
    a.add_argument('--archive',type=Path,default=HERE/'upstream.zip')
    a.add_argument('--sources-only',action='store_true',help='verify and extract the sources, then stop')
    a.add_argument('--jobs',type=int,default=2)
    a.add_argument('--threads',type=int,default=2)
    a.add_argument('--retry-abc',action='store_true',help='resume a trusted local build of the 507 modules')
    mode=a.add_mutually_exclusive_group()
    mode.add_argument('--squares-only',action='store_true',
                      help='use a separate work directory with 504 modules and no general ABC conclusion')
    mode.add_argument('--compact-only',action='store_true',help='check the short solution only')
    mode.add_argument('--threshold-only',action='store_true',
                      help='rebuild the moving-threshold extension after a full core verification')
    mode.add_argument('--consequences-only',action='store_true',
                      help='rebuild the extra inequalities after a full core verification')
    mode.add_argument('--five-only',action='store_true',
                      help='rebuild the shorter quartic argument after a full core verification')
    mode.add_argument('--effective-only',action='store_true',
                      help='add the effective proof and explicit length after the core build')
    mode.add_argument('--exact-only',action='store_true',
                      help='rebuild the explicit minimum after the effective proof')
    a.add_argument('--replay',action='store_true',help='rebuild the kernel proof closure in an empty environment')
    return a.parse_args()

def main():
    a=command_args()
    base=a.work.resolve()
    base.mkdir(parents=True,exist_ok=True)
    if a.archive.is_file():
        with zipfile.ZipFile(a.archive) as archive:
            upstream(base,archive,a.squares_only)
    else:
        upstream(base,None,a.squares_only)
    if a.squares_only:
        build.clean_square_tree(base)
        if a.sources_only:return
    if a.sources_only:
        from effective_inputs import supplement
        g,shared,extra=supplement(json.loads((base/'closure.json').read_bytes()),base)
        print('Effective ABC supplement',len(extra),'modules,',len(shared),'shared,',len(g['order']),'total')
        return
    if not a.toolchain or not (a.mathlib or a.formal):
        raise ValueError('provide --toolchain and either --mathlib or --formal')
    tool=a.toolchain.resolve()
    lean=tool/'bin'/('lean.exe' if os.name=='nt' else 'lean')
    formal=a.formal.resolve() if a.formal else None
    if formal:
        if subprocess.check_output(['git','-C',str(formal),'rev-parse','HEAD']).decode().strip()!=FORMAL:
            raise ValueError('unexpected Formal Conjectures revision')
        if not (formal/'.lake/build/lib/lean/FormalConjecturesUtil.olean').is_file():
            raise ValueError('first use lake build FormalConjecturesUtil')
        ml=formal/'.lake/packages/mathlib'
        abc=base/'port433'
        output=base/'proof433'
    else:
        ml=a.mathlib.resolve()
        abc=base/'oleans'
        output=base/'proof434'
    output.mkdir(exist_ok=True)
    cmd=[sys.executable,'-B','-X','utf8',str(HERE/'build_abc.py'),str(base),
          '--toolchain',str(tool),'--mathlib',str(ml),'--jobs',str(a.jobs),'--threads',str(a.threads)]
    if a.squares_only:cmd+=['--squares-only']
    if a.retry_abc:
        cmd+=['--retry']
    if formal:
        cmd+=['--platform']
    subprocess.run(cmd,check=True)
    dirs=[output,abc]+([formal/'.lake/build/lib/lean'] if formal else [])
    env=build.get_env(ml,tool,*dirs)
    env['LEAN_NUM_THREADS']=str(a.threads)
    exe=[str(lean),'-j'+str(a.threads)]
    records=[]
    def run(label,cmd):
        log=output/(label+'.log')
        t=time.monotonic()
        with log.open('wb') as stream:
            rc=subprocess.run(cmd,env=env,cwd=base,stdout=stream,stderr=subprocess.STDOUT).returncode
        out=log.read_text(encoding='utf-8',errors='replace')
        if rc:
            print(out[-4500:],flush=True)
            raise SystemExit(f'{label} failed with code {rc}, see {log}')
        print(f'{label} OK in {time.monotonic()-t:.1f}s',flush=True)
        return out
    def compile_module(name,raw):
        f=output/(name.replace('.','/')+'.lean')
        put(f,raw)
        out=run(name,exe+['-R',str(output),'-o',str(f.with_suffix('.olean')),str(f)])
        names=check_axioms(audit_names(raw.decode('utf-8')),out)
        records.append(dict(module=name,sha256=sha(raw),axioms_checked=names))
    def replay(name,roots):
        if not a.replay:
            return
        out=run('Replay'+name,exe+['--run',str(HERE/('Replay433.lean' if formal else 'Replay137.lean')),name,*roots])
        if 'fresh closure replay OK' not in out or any('replayed '+r+'\n' not in out for r in roots):
            raise ValueError('missing replay result')
        print(out,flush=True)
    def origins(name):
        if a.replay:
            result=run('Origins'+name,exe+['--run',str(HERE/'Origins137.lean'),name])
            if 'dependency audit OK' not in result:
                raise ValueError('target dependency audit failed '+name)
    def extension(extra,filename):
        # Separate audit roots and receipt to allow the extension to be rechecked
        # on its own after the main build. It is included in the default build.
        core=output/'receipt.json'
        report=json.loads(core.read_bytes())
        if (report['formal']!=(FORMAL if formal else None) or report['abc']!=build.REV or
            report['source_graph']!=build.GRAPH_HASH or
            report['lean']!=subprocess.check_output([str(lean),'--version'],env=env).decode().strip() or
            report['mathlib']!=subprocess.check_output(['git','-C',str(ml),'rev-parse','HEAD']).decode().strip()):
            raise ValueError('different core build')
        known={r['module']:r['sha256'] for r in report['modules']}
        for m in MODS:
            if known.get(m)!=sha((HERE/(m+'.lean')).read_bytes()) or not (output/(m+'.olean')).is_file():
                raise ValueError('complete the normal core build first, check '+m)
        pos=len(records)
        for m in extra:
            compile_module(m,(HERE/(m+'.lean')).read_bytes())
        replay(extra[-1],audit_names((HERE/(extra[-1]+'.lean')).read_text(encoding='utf-8')))
        new=dict(core_sha256=sha(core.read_bytes()),replay=bool(a.replay),modules=records[pos:])
        if filename=='exact.json':
            new['effective_sha256']=sha((output/'effective.json').read_bytes())
            new['threshold_sha256']=sha((output/'threshold.json').read_bytes())
        put(output/filename,(json.dumps(new,indent=2,ensure_ascii=False)+'\n').encode())
        print('verified',len(extra),'additional modules, report',output/filename)
    def effective():
        subprocess.run(cmd+['--effective'],check=True)
        extension(EFFECTIVE+(['Effective433','EffectiveSet433'] if formal else []),'effective.json')
    def exact():
        prior=json.loads((output/'threshold.json').read_bytes())
        if prior['core_sha256']!=sha((output/'receipt.json').read_bytes()):
            raise ValueError('threshold proof belongs to a different build')
        old={r['module']:r for r in prior['modules']}
        for m in MOVING:
            if old.get(m,{}).get('sha256')!=sha((HERE/(m+'.lean')).read_bytes()) or not (output/(m+'.olean')).is_file():
                raise ValueError('rebuild the threshold proof first, check '+m)
        saved=json.loads((output/'effective.json').read_bytes())
        if saved['core_sha256']!=sha((output/'receipt.json').read_bytes()):
            raise ValueError('effective proof belongs to a different build')
        known={r['module']:r['sha256'] for r in saved['modules']}
        for m in EFFECTIVE:
            if known.get(m)!=sha((HERE/(m+'.lean')).read_bytes()) or not (output/(m+'.olean')).is_file():
                raise ValueError('rebuild the effective proof first, check '+m)
        extension(EXACT+(['ExplicitThreshold433'] if formal else []),'exact.json')
        if a.replay:
            target='ExplicitThreshold433' if formal else 'ExplicitRam137'
            origins(target)
            report=run('ExplicitRoutes',exe+['--run',str(HERE/'ExplicitRoutes.lean'),target])
            if 'explicit route audit OK' not in report:
                raise ValueError('missing explicit route results')
    def five():
        target='Five433' if formal else 'Five137'
        extension(FIVE+(['Five433'] if formal else []),'five.json')
        if a.replay:
            report=run('FiveRoutes',exe+['--run',str(HERE/'Routes.lean'),target])
            if 'quartic route audit OK' not in report:
                raise ValueError('missing quartic route results')
    if a.squares_only:
        # This is a separate build. It never compiles the final ABC theorems.
        if formal:
            name='FormalConjectures/ErdosProblems/137.lean'
            raw=subprocess.check_output(['git','-C',str(formal),'show',FORMAL+':'+name])
            f=output/name
            put(f,raw)
            run('FC137',exe+['-R',str(output),'-o',str(f.with_suffix('.olean')),str(f)])
            records.append(dict(module=name[:-5].replace('/','.'),sha256=sha(raw),types_only=True))
            r2='OMAReductions.R_Erdos137_erdos_137_variants_multiple_powerful_factors_R2'
            for label,key in [('R2',r2),('R2.H2.R1',r2+'_H2_R1'),('R2.H1','FormalR2H1')]:
                compile_module(key,(base/'lts'/('pinned-factors.'+label+'.lean')).read_bytes())
        else:
            for key in ['Statement137','Reduction137','Fixed137','Polynomial137']:
                compile_module(key,(HERE/(key+'.lean')).read_bytes())
        target='SquareTarget433' if formal else 'SquareTarget137'
        for key in ['SquareList137',target]:
            compile_module(key,(HERE/(key+'.lean')).read_bytes())
        replay(target,audit_names((HERE/(target+'.lean')).read_text(encoding='utf-8')))
        result=run('Origins'+target,exe+['--run',str(HERE/'Origins137.lean'),target])
        if 'dependency audit OK' not in result or 'OAI imports 504' not in result:
            raise ValueError('square family dependency check failed')
        build.clean_square_tree(base,True)
        receipt=dict(lean=subprocess.check_output([str(lean),'--version'],env=env).decode().strip(),
                     mathlib=subprocess.check_output(['git','-C',str(ml),'rev-parse','HEAD']).decode().strip(),
                     formal=FORMAL if formal else None,abc=build.REV,sources=504,
                     excluded=sorted(build.DROPPED),replay=bool(a.replay),modules=records)
        put(output/'squares.json',(json.dumps(receipt,indent=2,ensure_ascii=False)+'\n').encode())
        print('verified square-family solution',target,'in separate work directory')
        return
    if a.five_only:
        five()
        return
    if a.exact_only:
        exact()
        return
    if a.effective_only:
        effective()
        return
    if a.threshold_only:
        extension(MOVING,'threshold.json')
        return
    if a.consequences_only:
        extension(CONSEQUENCES,'consequences.json')
        return
    if formal:
        # Compile the two *unmodified* statements from Git objects. They contain
        # the upstream sorry proofs. Only their types are used in our theorems.
        for sub in ['ErdosProblems/137','Wikipedia/ABC']:
            name='FormalConjectures/'+sub+'.lean'
            raw=subprocess.check_output(['git','-C',str(formal),'show',FORMAL+':'+name])
            f=output/name
            put(f,raw)
            run('FC'+f.stem,exe+['-R',str(output),'-o',str(f.with_suffix('.olean')),str(f)])
            records.append(dict(module=name[:-5].replace('/','.'),sha256=sha(raw),types_only=True))
    small='Compact433' if formal else 'CompactNative'
    target='OMA.solution' if formal else compact.PID
    proof=compact.make(not formal).encode()
    checked=HERE/'proofs'/(compact.PID+'.lean')
    if formal and checked.is_file() and proof!=checked.read_bytes():
        raise ValueError('short audit source not identical to reconstructed output')
    compile_module(small,proof)
    roots=[target,'E137Proof.Elementary.many','E137Proof.Elementary.many_high']
    code=['import '+small]+['#print axioms '+r for r in roots]
    compile_module('Audit'+small,('\n'.join(code)+'\n').encode())
    replay(small,roots)
    origins(small)
    if not a.compact_only:
        for mod in MODS:
            compile_module(mod,(HERE/(mod+'.lean')).read_bytes())
        replay('Suite137',audit_names((HERE/'Suite137.lean').read_text(encoding='utf-8')))
        if formal:
            for label in ['R1','R3']:
                compile_module('Formal'+label,(base/'lts'/('pinned-factors.'+label+'.lean')).read_bytes())
            for mod in ['Compare433','Platform433','Audit433','AuditPlus433']:
                compile_module(mod,(HERE/(mod+'.lean')).read_bytes())
            replay('AuditPlus433',audit_names((HERE/'AuditPlus433.lean').read_text(encoding='utf-8')))
            # Another independent environment. No edits to the merged R2 files,
            # even to the module imports. OMA.solution here is R2.H1.
            r2='OMAReductions.R_Erdos137_erdos_137_variants_multiple_powerful_factors_R2'
            for label,name in [('R2',r2),('R2.H2.R1',r2+'_H2_R1'),('R2.H1','FormalR2H1')]:
                compile_module(name,(base/'lts'/('pinned-factors.'+label+'.lean')).read_bytes())
            verbatim=(HERE/'Verbatim433.lean').read_bytes()
            compile_module('Verbatim433',verbatim)
            replay('Verbatim433',audit_names(verbatim.decode('utf-8')))
        if a.replay:
            route='AuditPlus433' if formal else 'Suite137'
            audit=run('Routes',exe+['--run',str(HERE/'Routes.lean'),route])
            if 'route audit OK' not in audit:
                raise ValueError('missing route results')
    receipt=dict(lean=subprocess.check_output([str(lean),'--version'],env=env).decode().strip(),
                 mathlib=subprocess.check_output(['git','-C',str(ml),'rev-parse','HEAD']).decode().strip(),
                 formal=FORMAL if formal else None,source_graph=build.GRAPH_HASH,
                 abc=build.REV,short_file_sha256=sha(proof),replay=bool(a.replay),
                 expected_axioms=AX,modules=records)
    put(output/'receipt.json',(json.dumps(receipt,indent=2,ensure_ascii=False)+'\n').encode())
    print('verified',len(records),'core modules besides the 507 ABC imports, report',output/'receipt.json')
    if not a.compact_only:
        extension(MOVING,'threshold.json')
        extension(CONSEQUENCES,'consequences.json')
        effective()
        exact()
        five()

if __name__=='__main__':
    main()
