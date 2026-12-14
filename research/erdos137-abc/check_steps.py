#!/usr/bin/env python3
"""Check the R2.H2.R2 submissions, link them to R2.H1 and replay each root."""
import argparse
import json
import os
import shutil
import time
from pathlib import Path
import re
import subprocess as sp
import build_abc as build, compact, port433, verify
from verify import HERE, sha, put
from compare_exports import ensure

RID=compact.PID+'.R2.H2.R2'
NS='OMA.R_'+RID.replace('.','_')
MOD='OMAReductions.'+NS[4:]
R2='OMAReductions.'+compact.R2[4:]
SUB=['reductions/'+RID+'.lean','proofs/'+RID+'.H2.lean','proofs/'+RID+'.H1.lean']
DIGEST=['e445b30ababf0404377181de1d9d891c98fb97e226109db19206143bd0dde889',
        '3efc2a3609004fd3d6f5a170052cfcea6c0f6ac26d8c01f571b1302734d85a80',
        '95db051332aeec65b2933fcb772f718cec1773f20a391a9022a587c0130d3823']
PREVIOUS={'FormalR2H1':'94e85a50b5ce98edf7e2c45685e8dc72a87cf81b5b83561de78bdfbd9f38f0f4',
          R2:'fa515b25f83095f04cff2c59973d232f17098e728bd333d3818d2d773ef9793a',
          'FormalConjectures.ErdosProblems.137':'aec701ac8a19a3959478c27efc22b135b5ba4d073f7cde4000973f1bb3d0576c'}
STEP='E137Proof.TripleStep.'
ROOTS={MOD:NS+'.main','StepRaw433':'OMA.solution','StepPilot433':'OMA.solution','StepClose433':STEP+'solution'}
IMPORTS={MOD:0,'StepRaw433':0,'StepPilot433':507,'StepClose433':504}
LABEL={MOD:'Reduction','StepRaw433':'Arithmetic','StepPilot433':'Pilot','StepClose433':'Complete'}
FILES=SUB+['StepList433.lean','StepClose433.lean']
def log_names():
    return [f'{kind}{key}.log' for key in LABEL.values() for kind in ['Replay','Origins']]+['steps.json']

def inspector():
    prefix=(HERE/'Origins137.lean').read_text(encoding='utf-8').split('    if mod == "Compact433"')[0]
    ensure(prefix.endswith('fun env => do\n'),'dependency inspector prefix')
    return (prefix+'''    if mod == "StepClose433" then
      let imports := env.header.moduleNames
      for m in imports do
        if [`OAI.NumberTheory.ABC.Main,`OAI.NumberTheory.ABC.Rational.Reduction,
            `OAI.NumberTheory.ABC.Rational.Deduction].contains m ||
            m.toString.startsWith "OAI.NumberTheory.ABC.Effective." then
          throw (IO.userError s!"unexpected import {m}")
      inspectTarget env `E137Proof.TripleStep.solution
        [assembly, obstruction, `E137Proof.TripleStep.small_list,
         `E137Proof.TripleStep.of_list, `E137Proof.TripleStep.arithmetic,
         `E137Proof.TripleStep.window, `OMA.R_Erdos137_erdos_137_variants_multiple_powerful_factors_R2_H2_R2.main,
         `OMA.R_Erdos137_erdos_137_variants_multiple_powerful_factors_R2.main, `OMA.solution]
        ([abc,constant,reduction,forb,eff,target,`OAI.NumberTheory.ABC.Conjecture,
          `OAI.NumberTheory.ABC.Rational.of_forbidden,`E137Proof.FiniteABC] ++ excluded)
    else if mod == "StepPilot433" then
      inspectTarget env `OMA.solution [abc,constant,assembly,obstruction]
        ([eff,target,`OMA.R_Erdos137_erdos_137_variants_multiple_powerful_factors_R2_H2_R2.main] ++ excluded)
    else if mod == "StepRaw433" then
      inspectTarget env `OMA.solution [`E137SevenShifts.gcd_bound, `E137SevenShifts.rad_bound]
        ([abc,constant,reduction,forb,assembly,obstruction,eff,target,`OMA.R_Erdos137_erdos_137_variants_multiple_powerful_factors_R2_H2_R2.main] ++ excluded)
    else if mod == "OMAReductions.R_Erdos137_erdos_137_variants_multiple_powerful_factors_R2_H2_R2" then
      inspectTarget env `OMA.R_Erdos137_erdos_137_variants_multiple_powerful_factors_R2_H2_R2.main [`OMA.R_Erdos137_erdos_137_variants_multiple_powerful_factors_R2_H2_R2.seven_upper, `OMA.R_Erdos137_erdos_137_variants_multiple_powerful_factors_R2_H2_R2.lower]
        ([abc,constant,reduction,forb,assembly,obstruction,eff,target] ++ excluded)
    else throw (IO.userError "unsupported step proof")
    IO.println "dependency audit OK"
    return 0
''').encode()

def sources():
    raw,arith,pilot=[(HERE/f).read_bytes() for f in SUB]
    ensure(list(map(sha,[raw,arith,pilot]))==DIGEST,'changed submission')
    before=b'theorem OMA.solution : '
    ensure(arith.count(before)==1 and arith.count(b'OMA.solution')==1,'unexpected name')
    renamed=arith.replace(before,b'theorem E137Proof.TripleStep.arithmetic : ')
    return {MOD:raw,'StepRaw433':arith,'StepPilot433':pilot,'StepArithmetic433':renamed,
            'StepList433':(HERE/'StepList433.lean').read_bytes(),
            'StepClose433':(HERE/'StepClose433.lean').read_bytes()}

def summary(dest,mods):
    rows={}
    for m in mods:
        key=LABEL[m]
        root=ROOTS[m]
        origins=(dest/('Origins'+key+'.log')).read_text(encoding='utf-8')
        replay=(dest/('Replay'+key+'.log')).read_text(encoding='utf-8')
        ensure(origins.startswith('root '+root+'\n') and origins.rstrip().endswith('dependency audit OK'),
               'incomplete origins '+m)
        num=lambda tag:int(re.search('^'+tag+r' (\d+)$',origins,re.M).group(1))
        n=num('OAI imports')
        counts=[int(s) for s in re.findall(r'^source \S+ (\d+)$',origins,re.M)]
        used=num('OAI contributing modules')
        decls=num('OAI reachable declarations')
        ensure(n==len(counts)==IMPORTS[m] and sum(counts)==decls and sum(k>0 for k in counts)==used,
               'source counts '+m)
        ensure('excludes sorryAx' in origins and 'excludes ABC.abc' in origins and
               'excludes '+compact.PID in origins,'forbidden premise check '+m)
        ensure(('uses OAI.NumberTheory.ABC.abc\n' if m=='StepPilot433' else
                'excludes OAI.NumberTheory.ABC.abc\n') in origins,'ABC dependence '+m)
        if m=='StepClose433':
            for dep in [NS+'.main',compact.R2+'.main',STEP+'small_list',STEP+'of_list',STEP+'arithmetic',
                        'OMA.solution','OAI.NumberTheory.ABC.finite_obstruction']:
                ensure('uses '+dep+'\n' in origins,'missing '+dep)
        ensure('fresh closure replay OK' in replay and 'replayed '+root+'\n' in replay and
               set(re.findall(r'^axiom (\S+)$',replay,re.M))=={'propext','Classical.choice','Quot.sound'},
               'bad replay '+m)
        size=int(re.search(r'(\d+) declarations in the proof closure',replay).group(1))
        ensure(size==num('reachable declarations'),'independent closure counts '+m)
        rows[key]=dict(root=root,module=m,reachable=size,oai_imports=n,oai_modules=used,oai_declarations=decls)
    return dict(formal=verify.FORMAL,mathlib=port433.OLDMATHLIB,lean=port433.OLDLEAN,
                prerequisite=PREVIOUS,sha256={k:sha(b) for k,b in sources().items()},
                inspector=sha(inspector()),results=rows)

def inspect(dest):
    actual=summary(dest,ROOTS)
    ensure(json.loads((dest/'steps.json').read_bytes())==actual,'inconsistent step receipts')
    return actual

def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('work',type=Path,help='a completed 4.33.1 build, regular or --squares-only')
    p.add_argument('--formal',required=True,type=Path)
    p.add_argument('--toolchain',required=True,type=Path)
    p.add_argument('--dest',type=Path,help='copy the validated logs and JSON here')
    p.add_argument('--only',choices=['ordinary','pilot','link','all'],default='all')
    opt=p.parse_args()
    base=opt.work.resolve()
    tool=opt.toolchain.resolve()
    fc=opt.formal.resolve()
    ml=fc/'.lake/packages/mathlib'
    out=base/'proof433'
    abc=base/'port433'
    isolated=(out/'squares.json').exists()
    if isolated:build.clean_square_tree(base,True)
    for checkout,pin in [(fc,verify.FORMAL),(ml,port433.OLDMATHLIB)]:
        ensure(sp.check_output(['git','-C',str(checkout),'rev-parse','HEAD']).decode().strip()==pin,
               'different checkout')
    source=lambda k:out/(k.replace('.','/')+'.lean')
    for k,v in PREVIOUS.items():
        f=source(k)
        ensure(sha(f.read_bytes())==v and f.with_suffix('.olean').is_file(),'prerequisite '+k)
    env=build.get_env(ml,tool,out,abc,fc/'.lake/build/lib/lean')
    env['LEAN_NUM_THREADS']='1'
    lean=tool/'bin'/('lean.exe' if os.name=='nt' else 'lean')
    ver=sp.check_output([str(lean),'--version'],env=env).decode().strip()
    ensure('4.33.1' in ver and port433.OLDLEAN in ver,'wrong toolchain')
    logdir=out/'step_logs'
    logdir.mkdir(exist_ok=True)
    guard=int(os.environ.get('E137_MIN_FREE_MIB','0')) * 2**20
    def run(name,args):
        while guard and shutil.disk_usage(base).free<guard:
            time.sleep(20)
        path=logdir/(name+'.log')
        with path.open('wb') as file:
            r=sp.run([str(lean),'-j1',*map(str,args)],env=env,cwd=base,stdout=file,stderr=sp.STDOUT)
        s=path.read_text(encoding='utf-8',errors='strict')
        if r.returncode:
            print(s[-2900:])
            raise SystemExit('failed '+name)
        print('checked',name,flush=True)
        return s
    inspector_file=logdir/'StepOrigins.lean'
    put(inspector_file,inspector())
    keys={'ordinary':[MOD,'StepRaw433'],'pilot':['StepPilot433'],'link':['StepClose433'],'all':list(ROOTS)}[opt.only]
    if isolated:ensure('StepPilot433' not in keys,'the general ABC theorem is unavailable in this directory')
    wanted=set(keys)|{MOD}
    if 'StepClose433' in keys:wanted.update(['StepArithmetic433','StepList433'])
    for mod,data in sources().items():
        if mod not in wanted:continue
        f=source(mod)
        put(f,data)
        args=['-R',out,'-o',f.with_suffix('.olean'),f]
        if mod==MOD:args=['-DautoImplicit=false','-DrelaxedAutoImplicit=false',*args]
        text=run(mod,args)
        if 'sorryAx' in text or 'uses `sorry`' in text:raise ValueError('placeholder')
        names=verify.audit_names(data.decode())
        if names:verify.check_axioms(names,text)
        if mod not in keys:continue
        k=LABEL[mod]
        run('Origins'+k,['--run',inspector_file,mod])
        run('Replay'+k,['--run',HERE/'Replay433.lean',mod,ROOTS[mod]])
        print(summary(logdir,[mod])['results'][k],flush=True)
    if opt.dest:
        dest=opt.dest.resolve()
        dest.mkdir(parents=True,exist_ok=True)
        for name in keys:
            for prefix in ['Replay','Origins']:
                f=prefix+LABEL[name]+'.log'
                data=(logdir/f).read_text(encoding='utf-8')
                ensure(not re.search(r'(?i)([a-z]:[\\/]Users[\\/]|/home/|[?&]lease=)',data),'local path')
                put(dest/f,data.encode())
        if all((dest/f).exists() for f in log_names()[:-1]):
            put(dest/'steps.json',(json.dumps(summary(dest,ROOTS),indent=2)+'\n').encode())
            inspect(dest)

if __name__=='__main__':
    main()
