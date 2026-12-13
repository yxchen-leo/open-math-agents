#!/usr/bin/env python3
"""Check three independent applications against the original files in PR 277120.

The six Git blobs of @bennybuoy are compared and compiled without edits.
Each pair lives in its own environment. Its H1 theorem is called OMA.solution.
None of these proposals is used by any of the three proofs of the main goal.
"""
import argparse
import hashlib
import json
import os
from pathlib import Path
import subprocess as sp
import zipfile

import build_abc
import other
import port433
import sources
import verify
from compare_exports import ensure

REV='d4ae474b699520df752e589579825b515eba0fa9'
ARCHIVE='f6a0915f543d50d758117310f0d3b34e4a0c777e2843f12934f0f81fa173ae28'
PROBLEM=sources.PROBLEM
BASE='R_'+PROBLEM.replace('.','_')+'_'
ROUTES=[('R1.H2.R1','superexponential'), ('R2.H2.R2','no_run'), ('R3.H2.R1','twelve')]
BLOBS=[
    '1f9a4190516ff48b77fc074b0c7186db0ec3faaa',
    '268cb806cbe6626259d16c6018c2975d4df910bf',
    'd88e62bcf2df74685e537466714449f66e33ae43',
    '883ff7ec1477999e1f2171f3292e6393a3b55b3a',
    '7b0650a0ab102570549d59175726c43fc1e8509a',
    'afb03ee8ddb661e9409ed2bcbfe53b96ad5bd03c',
]

def unpack():
    arc=verify.HERE/'PR277120.zip'
    ensure(verify.sha(arc.read_bytes())==ARCHIVE,'proposal archive')
    files=['proofs/'+PROBLEM+'.'+k+'.H1.lean' for k,_ in ROUTES]
    files+=['reductions/'+PROBLEM+'.'+k+'.lean' for k,_ in ROUTES]
    public={}
    with zipfile.ZipFile(arc) as z:
        ensure(z.namelist()==files and z.testzip() is None,'unexpected zip members')
        for path,expected in zip(files,BLOBS,strict=True):
            b=z.read(path)
            sha=hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()
            ensure(sha==expected,'changed PR file '+path)
            public[path]=b
    return public

def bridge(label,proof):
    index=label[:2]
    root='E137Proof.Consequences.'+proof
    parent='OMA.'+BASE+index
    step='OMA.'+BASE+label.replace('.','_')
    module='Center137' if index=='R2' else 'Consequences137'
    tag='E137Audit.'+index
    code=f"""import Peer{index}
import {module}

example : (type_of% @OMA.solution) = {step}.H1 := rfl
example : (type_of% @{root}) = {step}.H2 := rfl

theorem {tag}_additional : {step}.H2 :=
  {root}

theorem {tag}_via_proposal : {parent}.H2 :=
  {step}.main OMA.solution {tag}_additional

#print axioms OMA.solution
#print axioms {tag}_additional
#print axioms {tag}_via_proposal
"""
    return dict(source=code,proof=root,peer='OMA.solution',proposal=step+'.H2',target=parent+'.H2',
                assembled=tag+'_via_proposal',expected_axioms=verify.AX,type_checked_by_rfl=True)

def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('work',type=Path)
    p.add_argument('--formal',type=Path,required=True)
    p.add_argument('--toolchain',type=Path,required=True)
    p.add_argument('--only',choices=['R1','R2','R3'])
    a=p.parse_args()
    upstream=unpack()
    fc=a.formal.resolve()
    tool=a.toolchain.resolve()
    ml=fc/'.lake/packages/mathlib'
    base=a.work.resolve()
    out=base/'proof433'
    for name in verify.CONSEQUENCES:
        raw=(verify.HERE/(name+'.lean')).read_bytes()
        ensure((out/(name+'.lean')).read_bytes()==raw and (out/(name+'.olean')).is_file(),
               'compile the current '+name)
    lean=tool/'bin'/('lean.exe' if os.name=='nt' else 'lean')
    ensure(other.rev(fc)==verify.FORMAL and other.rev(ml)==port433.OLDMATHLIB,'wrong checkout')
    for label,proof in ROUTES:
        idx=label[:2]
        if a.only and a.only!=idx:
            continue
        extra=base/'pr277120'/idx
        env=build_abc.get_env(ml,tool,extra,out,base/'port433',fc/'.lake/build/lib/lean')
        env.update(LEAN_SYSROOT=str(tool),LEAN_NUM_THREADS='2')
        ensure(port433.OLDLEAN in sp.check_output([str(lean),'--version'],env=env).decode(),'compiler')
        original=(base/'lts'/('pinned-factors.'+idx+'.lean')).read_bytes()
        digest=(sources.ITEMS[0][2] if idx=='R2' else verify.OTHER[idx])
        ensure(verify.sha(original)==digest,'parent reduction '+idx)
        def check(name,code):
            f=extra/(name.replace('.','/')+'.lean')
            verify.put(f,code)
            log=extra/(name+'.log')
            with log.open('wb') as stream:
                rc=sp.run([str(lean),'-j2','-R',str(extra),'-o',str(f.with_suffix('.olean')),str(f)],
                          cwd=extra,env=env,stdout=stream,stderr=sp.STDOUT).returncode
            result=log.read_text(encoding='utf-8',errors='replace')
            if rc:
                raise ValueError(result[-3000:])
            verify.check_axioms(verify.audit_names(code.decode()),result)
            print('Checked',name,flush=True)
            return result
        prefix='OMAReductions.'+BASE
        check(prefix+idx,original)
        check(prefix+label.replace('.','_'),upstream['reductions/'+PROBLEM+'.'+label+'.lean'])
        check('Peer'+idx,upstream['proofs/'+PROBLEM+'.'+label+'.H1.lean'])
        report=bridge(label,proof)
        log=check('Link'+idx,report['source'].encode())
        ax=[line for line in log.splitlines() if ' depends on axioms: ' in line]
        ensure(len(ax)==3,'unexpected axiom output')
        record=dict(commit=REV,parent_sha256=digest,archive_sha256=ARCHIVE,**report,axiom_report=ax)
        verify.put(out/('Link'+idx+'.json'),(json.dumps(record,indent=2)+'\n').encode())
        print(*ax,sep='\n',flush=True)

if __name__=='__main__':
    main()
