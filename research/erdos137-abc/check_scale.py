#!/usr/bin/env python3
"""Compile and replay a fixed-parameter application after verify.py --squares-only."""
import argparse
import json
import os
from pathlib import Path
import subprocess as sp
import build_abc as build, one_scale, port433
from verify import FORMAL,HERE,sha,put,audit_names,check_axioms
from compare_exports import ensure

def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('work',type=Path)
    p.add_argument('--toolchain',type=Path,required=True)
    target=p.add_mutually_exclusive_group(required=True)
    target.add_argument('--formal',type=Path)
    target.add_argument('--mathlib',type=Path)
    p.add_argument('--threads',type=int,default=1)
    variants=p.add_mutually_exclusive_group()
    variants.add_argument('--pair',action='store_true',help='check the proof using decreasing gap vectors')
    variants.add_argument('--cubic',action='store_true',help='check the four-shift proof in place of the seven-shift one')
    a=p.parse_args()
    formal=a.formal.resolve() if a.formal else None
    work=a.work.resolve()
    build.clean_square_tree(work,True)
    ml=formal/'.lake/packages/mathlib' if formal else a.mathlib.resolve()
    tool=a.toolchain.resolve()
    out=work/('proof433' if formal else 'proof434')
    abc=work/('port433' if formal else 'oleans')
    key='OneScale433' if formal else 'OneScale137'
    maker=one_scale
    if a.cubic:
        import cubic_app
        maker=cubic_app
        key='Cubic433' if formal else 'Cubic137'
    if a.pair:
        import pair_app
        maker=pair_app
        key='Pair433' if formal else 'Pair137'
    source=out/(key+'.lean')
    receipt=out/'squares.json'
    old=json.loads(receipt.read_bytes())
    pin=port433.OLDLEAN if formal else build.COMPILER
    if formal:
        ensure(sp.check_output(['git','-C',str(formal),'rev-parse','HEAD']).decode().strip()==FORMAL,
               'wrong Formal Conjectures revision')
        fc=out/'FormalConjectures/ErdosProblems/137.lean'
        ensure(fc.with_suffix('.olean').is_file() and sha(fc.read_bytes())==old['modules'][0]['sha256'],
               'missing or different original statement')
    ensure(old['mathlib']==sp.check_output(['git','-C',str(ml),'rev-parse','HEAD']).decode().strip(),
           'changed Mathlib checkout')
    dirs=[out,abc]+([formal/'.lake/build/lib/lean'] if formal else [])
    env=build.get_env(ml,tool,*dirs)
    env['LEAN_NUM_THREADS']=str(a.threads)
    lean=tool/'bin'/('lean.exe' if os.name=='nt' else 'lean')
    version=sp.check_output([str(lean),'--version'],env=env).decode().strip()
    ensure(old['lean']==version and pin in version and old['sources']==504 and
           old['excluded']==sorted(build.DROPPED),'unexpected square build')
    src=maker.make(bool(formal)).encode()
    ensure(src==(HERE/(key+'.lean')).read_bytes(),'different single-file application')
    put(source,src)
    def run(name,args):
        path=out/(name+'.log')
        with path.open('wb') as f:
            r=sp.run([str(lean),'-j'+str(a.threads),*map(str,args)],env=env,cwd=work,stdout=f,stderr=sp.STDOUT)
        result=path.read_text(encoding='utf-8',errors='replace')
        if r.returncode:
            print(result[-2000:])
            raise SystemExit('failed '+name)
        print('verified',name,flush=True)
        return result
    text=run(key,['-R',out,'-o',source.with_suffix('.olean'),source])
    roots=check_axioms(audit_names(src.decode()),text)
    if a.cubic or a.pair:
        ensure(roots==maker.ROOTS,'unexpected roots for '+key)
    else:
        ensure(len(roots)==6 and roots[-1]=='OMA.solution','unexpected roots')
    replay=run('Replay'+key,['--run',HERE/('Replay433.lean' if formal else 'Replay137.lean'),key,*roots])
    ensure('fresh closure replay OK' in replay and all('replayed '+n+'\n' in replay for n in roots),
           'replay mismatch')
    print(replay,flush=True)
    origins=run('Origins'+key,['--run',HERE/'Origins137.lean',key])
    ensure('dependency audit OK' in origins and 'OAI imports 504' in origins,'origin audit failed')
    result=dict(square_sha256=sha(receipt.read_bytes()),module=key,sha256=sha(src),replay=True,
                axioms_checked=roots,axiom_report=[s for s in text.splitlines() if ' depends on axioms: ' in s])
    put(out/('pair.json' if a.pair else 'cubic.json' if a.cubic else 'scale.json'),(json.dumps(result,indent=2,ensure_ascii=False)+'\n').encode())

if __name__=='__main__':
    main()
