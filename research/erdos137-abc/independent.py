#!/usr/bin/env python3
"""Optional independent check of the exported kernel declarations with nanoda."""
from pathlib import Path
import argparse
import hashlib
import json
import os
import re
import shutil
import subprocess as sp
import time
import verify
import other
import build_abc
import port433

NANO='7aa17cf6d5aca6a298db935f5a317076db2d1e25'
EXP33='15f6055e299ad5b89345e533cc2192f4cc00f659'
EXP34='076e8e57707e813375e8f9da8bf989799ace9680'
ALLOWED=['propext','Classical.choice','Quot.sound']

def inspect_export(file,compiler,roots):
    """Read name entries and declaration headers, checking the requested theorems."""
    names={0:''}
    refs={}
    axioms=[]
    sha=hashlib.sha256()
    with file.open('rb') as stream:
        meta=stream.readline()
        sha.update(meta)
        data=json.loads(meta)['meta']
        if data['lean']['githash']!=compiler:
            raise ValueError('incorrect Lean version')
        for line in stream:
            sha.update(line)
            if not line.startswith((b'{"in":',b'{"str":',b'{"num":',b'{"thm":',b'{"axiom":')):
                continue
            obj=json.loads(line)
            if 'in' in obj:
                t=obj['str'] if 'str' in obj else obj['num']
                pre=names[t['pre']]
                names[obj['in']]=(pre+'.' if pre else '')+str(t.get('str',t.get('i')))
            if 'axiom' in obj:
                axioms.append(names[obj['axiom']['name']])
            if 'thm' in obj:
                thm=obj['thm']
                name=names[thm['name']]
                if name in roots:
                    if name in refs or 'value' not in thm:
                        raise ValueError('duplicate or missing body for '+name)
                    refs[name]=dict(type=thm['type'],value=thm['value'])
    if sorted(axioms)!=sorted(ALLOWED):
        raise ValueError('unexpected exported axioms '+str(axioms))
    if set(refs)!=set(roots):
        raise ValueError('missing theorems '+str(set(roots)-set(refs)))
    return dict(meta=data,sha256=sha.hexdigest(),bytes=file.stat().st_size,axioms=axioms,proofs=refs)

def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('work',type=Path,help='same build directory as verify.py')
    p.add_argument('--lean4export',type=Path,required=True)
    p.add_argument('--nanoda',type=Path,required=True)
    p.add_argument('--toolchain',type=Path,required=True)
    m=p.add_mutually_exclusive_group(required=True)
    m.add_argument('--mathlib',type=Path)
    m.add_argument('--formal',type=Path)
    p.add_argument('--jobs',type=int,default=2)
    p.add_argument('--no-build',action='store_true',help='use previously built checkers')
    p.add_argument('--build-only',action='store_true')
    p.add_argument('--no-cargo',action='store_true',help='nanoda_bin was already built with cargo')
    p.add_argument('--offline',action='store_true',help='cargo --offline')
    p.add_argument('--check-existing',action='store_true',help='recheck local .ndjson exports')
    import check_steps
    p.add_argument('--module',action='append',choices=['CompactNative','Compact433','Audit433','Verbatim433',
                   'Suite137','Threshold137','Consequences137','Five137','Five433','SquareTarget433','SquareTarget137','OneScale433','OneScale137','Cubic433','Cubic137','Pair433','Pair137','Effective137','Effective433','EffectiveSet433','ExplicitFrontier137','ExplicitRam137','ExplicitThreshold433','FoldMain137','AuditPlus433','Conclusions137','Inclusive137','Extensions137','All137','Positions137',*check_steps.ROOTS])
    a=p.parse_args()
    if a.jobs<1:
        raise ValueError('jobs must be positive')
    base=a.work.resolve()
    fc=a.formal.resolve() if a.formal else None
    ml=fc/'.lake/packages/mathlib' if fc else a.mathlib.resolve()
    exp,nano,tool=[x.resolve() for x in (a.lean4export,a.nanoda,a.toolchain)]
    pin,mpin,compiler=(EXP33,port433.OLDMATHLIB,port433.OLDLEAN) if fc else (
        EXP34,build_abc.MATHLIB,build_abc.COMPILER)
    if other.rev(ml)!=mpin or (fc and other.rev(fc)!=verify.FORMAL):
        raise ValueError('incorrect math dependencies')
    for path,commit in [(exp,pin),(nano,NANO)]:
        if other.rev(path)!=commit:
            raise ValueError('incorrect version '+str(path))
        sp.run(['git','-C',str(path),'diff','--exit-code','HEAD'],check=True)
    ext='.exe' if os.name=='nt' else ''
    env={**os.environ,'PATH':str(tool/'bin')+os.pathsep+os.environ['PATH'],
         'LEAN_NUM_THREADS':str(a.jobs),'LEAN_SYSROOT':str(tool)}
    env.pop('LEAN_PATH',None)
    version=sp.check_output([str(tool/'bin'/('lean'+ext)),'--version'],env=env).decode().strip()
    if compiler not in version:
        raise ValueError('wrong toolchain')
    exporter=exp/'.lake/build/bin'/('lean4export'+ext)
    checker=nano/'target/release'/('nanoda_bin'+ext)
    if not a.no_build:
        sp.run([str(tool/'bin'/('lake'+ext)),'build','lean4export'],env=env,cwd=exp,check=True)
        if os.name=='nt':
            for dll in ['libInit_shared.dll','libleanshared_1.dll','libleanshared_2.dll',
                        'libleanshared.dll','libc++.dll','zlib1.dll','libLake_shared.dll']:
                path=exporter.parent/dll
                if not path.exists():
                    shutil.copyfile(tool/'bin'/dll,path)
                if verify.sha((tool/'bin'/dll).read_bytes())!=verify.sha(path.read_bytes()):
                    raise ValueError('wrong library '+dll)
        if not a.no_cargo:
            cmd=['cargo','build','--release','--locked','--bin','nanoda_bin','-j',str(a.jobs)]
            if a.offline:
                cmd.append('--offline')
            sp.run(cmd,cwd=nano,check=True)
    if a.build_only:
        return
    output=base/('proof433' if fc else 'proof434')
    abc=base/('port433' if fc else 'oleans')
    dirs=[output,abc]+([fc/'.lake/build/lib/lean'] if fc else [])
    env={**build_abc.get_env(ml,tool,*dirs),'LEAN_NUM_THREADS':str(a.jobs),'LEAN_SYSROOT':str(tool)}
    mods=a.module or (['Compact433','AuditPlus433','Verbatim433','Suite137'] if fc else ['CompactNative','Suite137'])+['Threshold137']
    if not a.module:
        if (output/'consequences.json').is_file():
            mods.append('Consequences137')
        if (output/'effective.json').is_file():
            mods.append('EffectiveSet433' if fc else 'ExplicitFrontier137')
        if (output/'exact.json').is_file():
            mods.append('ExplicitThreshold433' if fc else 'ExplicitRam137')
        if (output/'five.json').is_file():
            mods.append('Five433' if fc else 'Five137')
    if not a.module and (output/'squares.json').is_file():
        mods=['SquareTarget433' if fc else 'SquareTarget137']
        if (output/'scale.json').is_file():
            mods.append('OneScale433' if fc else 'OneScale137')
        if (output/'cubic.json').is_file():
            mods.append('Cubic433' if fc else 'Cubic137')
        if (output/'pair.json').is_file():
            mods.append('Pair433' if fc else 'Pair137')
    for name in mods:
        audit='Audit'+name if name.startswith('Compact') else name
        if name in check_steps.ROOTS:
            if not a.formal:
                raise ValueError('the platform steps need the formal-conjectures checkout')
            path=output/(name.replace('.','/')+'.lean')
            if path.read_bytes()!=check_steps.sources()[name]:
                raise ValueError('different step input '+name)
            roots=[check_steps.ROOTS[name]]
        else:
            roots=verify.audit_names((output/(audit+'.lean')).read_text(encoding='utf-8'))
        if not roots:
            raise ValueError('no theorems selected for '+name)
        outfile=output/(name+'.ndjson')
        t=time.monotonic()
        if not a.check_existing:
            print('Exporting',name,len(roots),'roots',flush=True)
            with outfile.open('wb') as out:
                sp.run([str(exporter),name,'--',*roots],cwd=output,env=env,stdout=out,check=True)
        print('Inspecting proof export with',outfile.stat().st_size,'bytes',flush=True)
        report=inspect_export(outfile,compiler,roots)
        print('export sha256',report['sha256'],'time',round(time.monotonic()-t,2),flush=True)
        config=dict(export_file_path=outfile.name,use_stdin=False,num_threads=a.jobs,
            stack_size_bytes=134217728,permitted_axioms=ALLOWED,
            unpermitted_axiom_hard_error=True,nat_extension=True,string_extension=True,
            print_success_message=True,print_axioms=True,pp_declars=roots,
            pp_output_path='Readback'+name+'.txt',pp_options={'proofs':False,'width':105})
        (output/config['pp_output_path']).write_text('',encoding='utf-8')
        f=output/('Nanoda'+name+'.json')
        f.write_text(json.dumps(config,indent=2)+'\n',encoding='utf-8')
        log=output/('Nanoda'+name+'.log')
        print('Checking',name,'with nanoda',NANO,flush=True)
        t=time.monotonic()
        with log.open('wb') as out:
            rc=sp.run([str(checker),f.name],cwd=output,stdout=out,stderr=sp.STDOUT).returncode
        result=log.read_text(encoding='utf-8',errors='replace').strip()
        print('exit',rc,'after',round(time.monotonic()-t,2),'seconds',result[-2000:],flush=True)
        if rc or not re.fullmatch(r'Checked [1-9][0-9]* declarations with no errors',result):
            raise ValueError('independent check failed')
        readback=(output/('Readback'+name+'.txt')).read_text(encoding='utf-8')
        for item in roots+ALLOWED:
            if item not in readback:
                raise ValueError('missing from nanoda readback '+item)
        report.update(nanoda=NANO,lean4export=pin,summary=result,exit_code=rc,config=config)
        (output/('Independent'+name+'.json')).write_text(
            json.dumps(report,indent=2,ensure_ascii=False)+'\n',encoding='utf-8')

if __name__=='__main__':
    main()
