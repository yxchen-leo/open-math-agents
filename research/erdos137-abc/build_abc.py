"""Rebuild each OAI dependency from its pinned source, without unrelated projects.

The Lean and Mathlib revisions are checked. The command emits local logs and
a journal of compilation inputs. No prebuilt OpenAI objects are downloaded.
"""
from pathlib import Path
import argparse
import hashlib
import json
import os
import subprocess
import shutil
import time
from concurrent.futures import ThreadPoolExecutor, wait, FIRST_COMPLETED
from extract_abc import REV, ROOT, NAME

MATHLIB = 'd13f23b723b8a846827a245b89c10fc7d3f11612'
COMPILER = '5045d0056413266e57c625dcd7c365b10e377c52'
GRAPH_HASH = 'b9cd2490502226a29dbe7ad5720a29251d9ae05f336fd471823d15a298e3638a'
def graph_hash(graph):
    data=json.dumps(graph,sort_keys=True,separators=(',',':'),ensure_ascii=False).encode()
    return hashlib.sha256(data).hexdigest()

SQUARE_ROOTS=['OAI.NumberTheory.ABC.'+s for s in [
    'FiniteObstruction','Rational.ListAux','Rational.Assembly','Rational.Transfer',
    'Vanishing.Stability','Vanishing.Target','Count.Main','Zero.Main',
    'Rational.ProbesMain','Rational.Residual','Rational.Split']]
DROPPED={'OAI.NumberTheory.ABC.'+s for s in ['Main','Rational.Reduction','Rational.Deduction']}

def square_graph(graph):
    """Restrict to the source closure of the fixed square-family argument."""
    if graph_hash(graph)!=GRAPH_HASH or graph['rev']!=REV:
        raise ValueError('different source graph')
    keep=set()
    modules=graph['modules']
    def add(key):
        if key in keep:return
        keep.add(key)
        for dep in modules[key]['imports']:add(dep)
    for key in SQUARE_ROOTS:add(key)
    if len(keep)!=504 or set(modules)-keep!=DROPPED:
        raise ValueError('different closure for the square-family argument')
    return {**graph,'order':[k for k in graph['order'] if k in keep],
            'modules':{k:modules[k] for k in sorted(keep)}}

def clean_square_tree(base,built=False):
    """Reject extra OAI sources or object modules anywhere on either project path."""
    graph=square_graph(json.loads((base/'closure.json').read_bytes()))
    expect=set(graph['modules'])
    def read(root,pattern):
        return {'.'.join(p.relative_to(root).with_suffix('').parts)
                for p in (root/'OAI').rglob(pattern)}
    if read(base/'src','*.lean')!=expect:
        raise ValueError('use a separate work directory for --squares-only')
    for folder in ['port433','oleans','proof433','proof434']:
        root=base/folder
        if not root.exists():continue
        modules=read(root,'*.olean')
        if not modules<=expect or (folder in ['proof433','proof434'] and modules):
            raise ValueError('unexpected OAI modules on the search path')
        if built and folder in ['port433','oleans'] and modules!=expect:
            raise ValueError('incomplete square-only build')
        if (root/'src'/'OAI').exists() and not read(root/'src','*.lean')<=expect:
            raise ValueError('unexpected ported sources')

def lean_path(*dirs):
    return os.pathsep.join(str(x.resolve()) for x in dirs)
def get_env(ml, tool, *dirs):
    packages=ml/'.lake/packages'
    if not packages.exists() and ml.parent.name=='packages':
        packages=ml.parent
    deps = [p/'.lake/build/lib/lean' for p in packages.iterdir() if p.is_dir() and p.resolve()!=ml.resolve()]
    lib = ml/'.lake/build/lib/lean'
    env = {**os.environ,'LEAN_PATH':lean_path(*dirs,lib,*deps),
           'PATH':str(tool/'bin')+os.pathsep+os.environ['PATH']}
    return env

def main():
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument('path',type=Path)
    ap.add_argument('--toolchain',type=Path)
    ap.add_argument('--mathlib',type=Path)
    ap.add_argument('--platform',action='store_true',help='apply the documented Lean 4.33.1 compatibility changes')
    ap.add_argument('--effective',action='store_true',help='add the effective ABC proof after the core')
    ap.add_argument('--jobs',type=int,default=4)
    ap.add_argument('--threads',type=int,default=2)
    ap.add_argument('--squares-only',action='store_true',help='only the 504 precursors of the square-family proof')
    ap.add_argument('--build',type=Path)
    ap.add_argument('--retry',action='store_true',help='reuse successful modules from this run on unchanged sources')
    opt=ap.parse_args()
    base=opt.path.resolve()
    tool=(opt.toolchain or base/'lean-4.34.1-windows').resolve()
    ml=(opt.mathlib or base/'mathlib').resolve()
    lean=tool/'bin'/('lean.exe' if os.name=='nt' else 'lean')
    src=base/'src'
    build=(opt.build or base/('port433' if opt.platform else 'oleans')).resolve()
    build.mkdir(exist_ok=True,parents=True)
    logs=build/'logs'
    logs.mkdir(exist_ok=True)
    journal=build/('effective-events.jsonl' if opt.effective else 'events.jsonl')
    env=get_env(ml,tool,build)
    version=subprocess.check_output([str(lean),'--version'],env=env).decode().strip()
    print(version,flush=True)
    if opt.platform:
        from port433 import convert, OLDLEAN, OLDMATHLIB, module_name
        pin_compiler,pin_mathlib,ver=OLDLEAN,OLDMATHLIB,'4.33.1'
    else:
        pin_compiler,pin_mathlib,ver=COMPILER,MATHLIB,'4.34.1'
    if 'version '+ver not in version or pin_compiler not in version:
        raise ValueError('use the official Lean '+ver+' release')
    if subprocess.check_output(['git','-C',str(ml),'rev-parse','HEAD']).decode().strip()!=pin_mathlib:
        raise ValueError('unexpected Mathlib revision')
    graph=json.loads((base/'closure.json').read_text(encoding='utf-8'))
    if graph_hash(graph)!=GRAPH_HASH or graph['rev']!=REV:
        raise ValueError('Unexpected ABC graph. Regenerate from pinned OpenAI sources.')
    keyroot=ROOT
    if opt.squares_only:
        if opt.effective or opt.build:
            raise ValueError('use a fresh directory for the square-family proof')
        graph=square_graph(graph)
        clean_square_tree(base)
        keyroot=SQUARE_ROOTS[0]
    if opt.effective:
        from effective_inputs import supplement,ROOT as effective_root
        graph,common,_=supplement(graph,base)
        keyroot=effective_root
    mods=graph['modules']
    if len(mods)!=(504 if opt.squares_only else 569 if opt.effective else 507) or keyroot not in mods:
        raise ValueError('Incomplete dependency graph')
    def path(root,name,suffix):
        if not NAME.fullmatch(name):
            raise ValueError(name)
        return root/(name.replace('.','/')+suffix)
    for name,row in mods.items():
        data=path(src,name,'.lean').read_bytes()
        if hashlib.sha1(b'blob '+str(len(data)).encode()+b'\0'+data).hexdigest()!=row['sha']:
            raise ValueError('unverified source: '+name)
    if opt.platform:
        new=build/'src'
        for name,row in mods.items():
            edited=convert(name,path(src,name,'.lean').read_text(encoding='utf-8')).encode()
            p=path(new,name,'.lean')
            p.parent.mkdir(parents=True,exist_ok=True)
            if not p.exists() or p.read_bytes()!=edited:
                p.write_bytes(edited)
            row['sha']=hashlib.sha256(edited).hexdigest()
        src=new
        graph['mathlib']=[module_name(m) for m in graph['mathlib']]
    missing=[m for m in graph['mathlib'] if not (ml/'.lake/build/lib/lean'/(m.replace('.','/')+'.olean')).exists()]
    if missing:
        raise FileNotFoundError(f'Mathlib cache incomplete: {len(missing)} missing, e.g. {missing[:4]}')
    if opt.jobs<1 or opt.threads<1:
        raise ValueError('jobs and threads must be positive')
    print('verified source graph and direct Mathlib dependencies',flush=True)
    start=time.time()
    # Optional scheduling aid on machines sharing disk space with a swap file.
    # No limit is imposed unless the person running this build sets one.
    reserve=int(os.environ.get('E137_MIN_FREE_MIB', '0')) * 2**20
    def compile_one(name):
        if reserve and shutil.disk_usage(build).free < reserve:
            print('waiting for free disk space before',name,flush=True)
            while shutil.disk_usage(build).free < reserve:
                time.sleep(20)
        out=path(build,name,'.olean')
        out.parent.mkdir(exist_ok=True,parents=True)
        log=logs/(name+'.log')
        args=[str(lean),'-j'+str(opt.threads),'-DautoImplicit=false',
              '-R',str(src),'-o',str(out),str(path(src,name,'.lean'))]
        t=time.time()
        with log.open('wb') as fd:
            rc=subprocess.run(args,env=env,stdout=fd,stderr=subprocess.STDOUT,cwd=base).returncode
        return dict(name=name,sha=mods[name]['sha'],rc=rc,elapsed=round(time.time()-t,2))
    done=set()
    if opt.effective:
        entries=[json.loads(line) for line in (build/'events.jsonl').read_text(encoding='utf-8').splitlines()]
        prev={e['name']:e for e in entries}
        for k in common:
            if (k not in prev or prev[k]['rc']!=0 or prev[k]['sha']!=mods[k]['sha']
                or not path(build,k,'.olean').is_file() or not set(mods[k]['imports'])<=common):
                raise ValueError('compile the shared core first, check '+k)
        done.update(common)
        print('verified',len(common),'shared ABC modules',flush=True)
    if opt.retry and journal.exists():
        for line in journal.read_text(encoding='utf-8').splitlines():
            prev=json.loads(line)
            k=prev['name']
            if prev['rc']==0 and prev['sha']==mods[k]['sha'] and path(build,k,'.olean').is_file():
                done.add(k)
            else:
                done.discard(k)
        for k in graph['order']:
            if not set(mods[k]['imports'])<=done:
                done.discard(k)
        print('reuse',len(done),flush=True)
    costs={}
    for key in reversed(graph['order']):
        cost=costs.get(key,0)+mods[key]['size']
        for dep in mods[key]['imports']:
            costs[dep]=max(cost,costs.get(dep,0))
    pending=set(mods)-done
    failures=[]
    active={}
    with ThreadPoolExecutor(max_workers=opt.jobs) as pool, journal.open('a' if opt.retry else 'w',encoding='utf-8') as output:
        while pending or active:
            ready=[k for k in pending if set(mods[k]['imports'])<=done]
            ready.sort(key=lambda k:(-costs.get(k,0),k))
            for k in ready[:opt.jobs-len(active)]:
                active[pool.submit(compile_one,k)]=k
                pending.remove(k)
            if not active:
                break
            for f in wait(active,return_when=FIRST_COMPLETED).done:
                result=f.result()
                output.write(json.dumps(result)+'\n')
                output.flush()
                key=active.pop(f)
                if result['rc']==0:
                    done.add(key)
                    if len(done)%10==0 or result['elapsed']>90 or len(done)==len(mods):
                        print(f'{len(done)}/{len(mods)}   {time.time()-start:.1f}s   {key}',flush=True)
                else:
                    failures.append(key)
                    print('failed',key,result['rc'],flush=True)
    if failures or pending or active or keyroot not in done:
        print('failed',failures,'blocked',len(pending),'done',len(done),flush=True)
        return 1
    label='SquareAudit' if opt.squares_only else 'EffectiveAudit' if opt.effective else 'AbcAudit'
    log=build/(label+'.log')
    audit=build/(label+'.lean')
    if opt.squares_only:
        clean_square_tree(base,True)
        names=['OAI.NumberTheory.ABC.finite_obstruction','OAI.NumberTheory.ABC.Rational.assemble']
    elif opt.effective:
        from effective_inputs import THEOREMS
        names=THEOREMS
    else:
        names=['OAI.NumberTheory.ABC.abc.variants.lt_constant_mul','OAI.NumberTheory.ABC.abc']
    imports=SQUARE_ROOTS if opt.squares_only else [keyroot]
    audit.write_text(''.join('import '+k+'\n' for k in imports)+''.join('#print axioms '+k+'\n' for k in names),encoding='utf-8')
    with log.open('wb') as fd:
        subprocess.run([str(lean),'-j'+str(opt.threads),'-R',str(build),str(audit)],check=True,
                       env=env,cwd=base,stdout=fd,stderr=subprocess.STDOUT)
    text=log.read_text(encoding='utf-8')
    print(text)
    if text.count('depends on axioms: [propext, Classical.choice, Quot.sound]')!=2:
        raise RuntimeError('unexpected axioms, see '+str(log))
    print('OK',len(done),'modules',ver,'ported' if opt.platform else 'pinned')
    return 0

if __name__=='__main__':
    raise SystemExit(main())
