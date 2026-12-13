#!/usr/bin/env python3
"""Compare a consequence with the H2 named in PR 276861.

The proposition is also written out in FoldMain137. This audit is optional.
None of the actual Erdős proofs import the proposed reduction.
"""
from pathlib import Path
import argparse
import json
import os
import subprocess as sp
import build_abc
import other
import port433
import verify

PR='e9cea6a290ac6053e4795fb1e0c374050a72cef9'
DIGEST='f5f9be4cbd258bec7a09a420460e1f5fedfab0d08b346bc78b42f850c2e81953'
R3='R_Erdos137_erdos_137_variants_multiple_powerful_factors_R3'
NAME='OMA.'+R3+'_H2_R1.H2'
BRIDGE=f"""import Proposal276861
import FoldMain137

/-! The type of the proved sparsity assertion agrees with the proposed step. -/

example : (type_of% @E137Proof.Fold.proposed_step) = {NAME} := rfl

theorem E137Audit.pell_proposal : {NAME} :=
  E137Proof.Fold.proposed_step

#print axioms E137Audit.pell_proposal
"""

def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('work',type=Path)
    p.add_argument('--formal',type=Path,required=True)
    p.add_argument('--toolchain',type=Path,required=True)
    p.add_argument('--proposal',type=Path,default=verify.HERE/'PR276861.lean.txt')
    a=p.parse_args()
    fc=a.formal.resolve()
    tool=a.toolchain.resolve()
    ml=fc/'.lake/packages/mathlib'
    base=a.work.resolve()
    out=base/'proof433'
    extra=base/'proposal'
    r3=(base/'lts/pinned-factors.R3.lean').read_bytes()
    if verify.sha(r3)!=verify.OTHER['R3']:
        raise ValueError('wrong merged R3')
    proposal=(a.proposal.read_text(encoding='utf-8-sig').rstrip()+'\n')
    if verify.sha(proposal.encode())!=DIGEST:
        raise ValueError('unexpected version of proposal')
    body=proposal.split('def H2 : Prop :=\n',1)[1].split('/-- A logarithmically',1)[0].strip()
    proper=(verify.HERE/'FoldMain137.lean').read_text(encoding='utf-8')
    if body not in proper or (out/'FoldMain137.lean').read_text(encoding='utf-8')!=proper:
        raise ValueError('proposal type or checked proof source changed')
    env=build_abc.get_env(ml,tool,extra,out,base/'port433',fc/'.lake/build/lib/lean')
    env.update(LEAN_SYSROOT=str(tool),LEAN_NUM_THREADS='2')
    lean=tool/'bin'/('lean.exe' if os.name=='nt' else 'lean')
    if other.rev(fc)!=verify.FORMAL or other.rev(ml)!=port433.OLDMATHLIB or port433.OLDLEAN not in (
            sp.check_output([str(lean),'--version'],env=env).decode()):
        raise ValueError('wrong version')
    def check(name,code):
        f=extra/(name.replace('.','/')+'.lean')
        verify.put(f,code)
        log=extra/(name+'.log')
        with log.open('wb') as stream:
            rc=sp.run([str(lean),'-j2','-R',str(extra),'-o',str(f.with_suffix('.olean')),str(f)],
                      cwd=extra,env=env,stdout=stream,stderr=sp.STDOUT).returncode
        if rc:
            raise ValueError(log.read_text(encoding='utf-8',errors='replace')[-2000:])
        print('Checked',name,flush=True)
        return log.read_text(encoding='utf-8',errors='replace')
    check('OMAReductions.'+R3,r3)
    check('Proposal276861',proposal.encode())
    result=check('PellBridge433',BRIDGE.encode())
    verify.check_axioms(['E137Audit.pell_proposal'],result)
    verify.put(out/'PellBridge433.json',(json.dumps(
        dict(commit=PR,normalized_sha256=DIGEST,proposition=NAME,proof='E137Proof.Fold.proposed_step',
             type_checked_by_rfl=True,bridge=BRIDGE,expected_axioms=verify.AX),indent=2)+'\n').encode())
    print(result)

if __name__=='__main__':
    main()
