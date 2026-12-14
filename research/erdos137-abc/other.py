#!/usr/bin/env python3
"""Optional second kernel check using a dedicated pinned Lean4Lean source tree."""
from pathlib import Path
import argparse
import os
import subprocess as sp
import json
import shutil
import verify
import build_abc
import port433

L4='0048ed71e784ecb5344de3c056cc415e8564f016'
L4OLD='61ff34ddcc852e9cec61a73f3e688b6b2011b78e'
BAT='f2effa3d803fda822b1f97b806c47cf2adfbcbc2'
BATOLD='4488d40d070b9700d4d5a6aa342f0d40c31b2a2d'
HERE=verify.HERE

def rev(p):
    return sp.check_output(['git','-C',str(p),'rev-parse','HEAD']).decode().strip()

def write_new(path,data):
    if path.exists() and path.read_bytes()!=data:
        raise FileExistsError(f'Use a dedicated clone, existing {path.name} differs')
    verify.put(path,data)

def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('work',type=Path,help='the same build directory used with verify.py')
    p.add_argument('--lean4lean',type=Path,required=True,help='dedicated copy of the pinned Lean4Lean source')
    p.add_argument('--toolchain',type=Path,required=True,help='the installation containing bin/lean')
    m=p.add_mutually_exclusive_group(required=True)
    m.add_argument('--mathlib',type=Path)
    m.add_argument('--formal',type=Path)
    p.add_argument('--jobs',type=int,default=2)
    p.add_argument('--build-only',action='store_true')
    p.add_argument('--no-build',action='store_true',help='reuse the locally built audit program')
    import check_steps
    p.add_argument('--module',action='append',choices=['CompactNative','Compact433','Audit433','Verbatim433',
                   'Suite137','Threshold137','Consequences137','Five137','Five433','SquareTarget433','SquareTarget137','OneScale433','OneScale137','Cubic433','Cubic137','Pair433','Pair137','Effective137','Effective433','EffectiveSet433','ExplicitFrontier137','ExplicitRam137','ExplicitThreshold433','FoldMain137','AuditPlus433','Conclusions137','Inclusive137','Extensions137','Positions137','All137',*check_steps.ROOTS])
    args=p.parse_args()
    formal=args.formal.resolve() if args.formal else None
    tool=args.toolchain.resolve()
    ld=args.lean4lean.resolve()
    base=args.work.resolve()
    ml=formal/'.lake/packages/mathlib' if formal else args.mathlib.resolve()
    pin,batpin,mpin,compiler=(L4OLD,BATOLD,port433.OLDMATHLIB,port433.OLDLEAN) if formal else (
        L4,BAT,build_abc.MATHLIB,build_abc.COMPILER)
    if rev(ml)!=mpin or rev(ld)!=pin or (formal and rev(formal)!=verify.FORMAL):
        raise ValueError('revision mismatch')
    ext='.exe' if os.name=='nt' else ''
    env={**os.environ,'PATH':str(tool/'bin')+os.pathsep+os.environ['PATH'],
         'LEAN_NUM_THREADS':str(args.jobs),'LEAN_SYSROOT':str(tool)}
    env.pop('LEAN_PATH',None)
    version=sp.check_output([str(tool/'bin'/('lean'+ext)),'--version'],env=env).decode().strip()
    if compiler not in version:
        raise ValueError('wrong toolchain')
    runner=ld/'.lake/build/bin'/('replay137'+ext)
    if not args.no_build:
        sp.run(['git','-C',str(ld),'diff','--exit-code','HEAD','--','Lean4Lean','lakefile.toml',
                'lake-manifest.json'],check=True)
        spec=json.loads((ld/'lake-manifest.json').read_bytes())['packages']
        if len(spec)!=1 or spec[0]['name']!='batteries' or spec[0]['rev']!=batpin:
            raise ValueError('unexpected dependency')
        bat=(formal or ml)/'.lake/packages/batteries'
        tgt=ld/'.lake/packages/batteries'
        if not tgt.exists() and bat.is_dir() and rev(bat)==batpin:
            tgt.parent.mkdir(parents=True,exist_ok=True)
            sp.run(['git','clone','--local','--no-hardlinks','-q',str(bat),str(tgt)],check=True)
            sp.run(['git','-C',str(tgt),'remote','set-url','origin',spec[0]['url']],check=True)
        if not tgt.exists() or rev(tgt)!=batpin:
            raise ValueError('first provide the pinned batteries dependency '+batpin)
        sp.run(['git','-C',str(tgt),'diff','--exit-code','HEAD','--','Batteries','Batteries.lean'],check=True)
        extra='''\n[[lean_exe]]
name = "replay137"
root = "ReplayOther"
supportInterpreter = true
'''
        config=ld/'lakefile.audit.toml'
        data=(ld/'lakefile.toml').read_text(encoding='utf-8')+extra
        if not config.exists() or config.read_text(encoding='utf-8').strip()!=data.strip():
            write_new(config,data.encode())
        write_new(ld/'ReplayOther.lean',(HERE/'ReplayOther.lean').read_bytes())
        sp.run([str(tool/'bin'/('lake'+ext)),'-f',config.name,'build','replay137'],env=env,
               cwd=ld,check=True)
        if os.name=='nt':
            for dll in ['libInit_shared.dll','libleanshared_1.dll','libleanshared_2.dll',
                        'libleanshared.dll','libc++.dll','zlib1.dll','libLake_shared.dll']:
                path=runner.parent/dll
                if not path.exists():
                    shutil.copyfile(tool/'bin'/dll,path)
                if verify.sha((tool/'bin'/dll).read_bytes())!=verify.sha(path.read_bytes()):
                    raise ValueError('wrong library '+dll)
    if args.build_only:
        return
    output=base/('proof433' if formal else 'proof434')
    abc=base/('port433' if formal else 'oleans')
    dirs=[output,abc]+([formal/'.lake/build/lib/lean'] if formal else [])
    env={**build_abc.get_env(ml,tool,*dirs),'LEAN_NUM_THREADS':str(args.jobs),'LEAN_SYSROOT':str(tool)}
    mods=args.module or (['Compact433','AuditPlus433','Verbatim433','Suite137'] if formal else ['CompactNative','Suite137'])+['Threshold137']
    if not args.module:
        if (output/'consequences.json').is_file():
            mods.append('Consequences137')
        if (output/'effective.json').is_file():
            mods.append('EffectiveSet433' if formal else 'ExplicitFrontier137')
        if (output/'exact.json').is_file():
            mods.append('ExplicitThreshold433' if formal else 'ExplicitRam137')
        if (output/'five.json').is_file():
            mods.append('Five433' if formal else 'Five137')
    if not args.module and (output/'squares.json').is_file():
        mods=['SquareTarget433' if formal else 'SquareTarget137']
        if (output/'scale.json').is_file():
            mods.append('OneScale433' if formal else 'OneScale137')
        if (output/'cubic.json').is_file():
            mods.append('Cubic433' if formal else 'Cubic137')
        if (output/'pair.json').is_file():
            mods.append('Pair433' if formal else 'Pair137')
    for name in mods:
        audit='Audit'+name if name.startswith('Compact') else name
        if name in check_steps.ROOTS:
            if not args.formal:
                raise ValueError('the platform steps need the formal-conjectures checkout')
            path=output/(name.replace('.','/')+'.lean')
            if path.read_bytes()!=check_steps.sources()[name]:
                raise ValueError('different step input '+name)
            roots=[check_steps.ROOTS[name]]
        else:
            roots=verify.audit_names((output/(audit+'.lean')).read_text(encoding='utf-8'))
        if not roots:
            raise ValueError('no theorems selected for '+name)
        print('Lean4Lean',pin,version,name,flush=True)
        log=output/('Other'+name+'.log')
        with log.open('wb') as f:
            rc=sp.run([str(runner),name,*roots],env=env,cwd=output,stdout=f,stderr=sp.STDOUT).returncode
        out=log.read_text(encoding='utf-8',errors='replace')
        print(out,flush=True)
        if rc or 'Lean4Lean fresh closure replay OK' not in out or any(
                'replayed '+r+'\n' not in out for r in roots):
            raise SystemExit('replay failed '+str(rc))
    print('OK',len(mods),'replays')

if __name__=='__main__':
    main()
