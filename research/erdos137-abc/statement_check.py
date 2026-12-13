#!/usr/bin/env python3
"""Extra local experiment with the OMA type comparison alone.

This does not run the submission pipeline, change the allowlist or produce
a site verdict. In particular the import lint still rejects the application.
"""
from pathlib import Path
import argparse
import json
import os
import subprocess as sp
import build_abc
import compact
import other
import port433
import verify

GUARD_SHA='026b6e1bdd86b2653ee7ab580fd74037478e3eadae20ccc4942900ce3b9e2d8f'

def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('work',type=Path)
    p.add_argument('--formal',type=Path,required=True)
    p.add_argument('--toolchain',type=Path,required=True)
    p.add_argument('--guard',type=Path,default=verify.HERE/'oma_guard.lean.txt')
    a=p.parse_args()
    fc=a.formal.resolve()
    tool=a.toolchain.resolve()
    ml=fc/'.lake/packages/mathlib'
    base=a.work.resolve()
    out=base/'proof433'
    env=build_abc.get_env(ml,tool,out,base/'port433',fc/'.lake/build/lib/lean')
    env.update(LEAN_SYSROOT=str(tool),LEAN_NUM_THREADS='2')
    lean=tool/'bin'/('lean.exe' if os.name=='nt' else 'lean')
    if other.rev(fc)!=verify.FORMAL or other.rev(ml)!=port433.OLDMATHLIB or port433.OLDLEAN not in (
            sp.check_output([str(lean),'--version'],env=env).decode()):
        raise ValueError('wrong version')
    guard=a.guard.read_text(encoding='utf-8')
    if verify.sha(guard.encode())!=GUARD_SHA:
        raise ValueError('unexpected guard version')
    proof=(verify.HERE/'proofs'/(compact.PID+'.lean')).read_text(encoding='utf-8')
    if proof!=compact.make():
        raise ValueError('source mismatch')
    # Use the insertion point from check.sh. The Lean-specific guard has
    # the same body for the positive run and for the negative control.
    header,body=proof.split('\n\n',1)
    if header.splitlines()!=['import FormalConjectures.ErdosProblems.«137»','import OAI.NumberTheory.ABC.Main']:
        raise ValueError('unexpected application imports')
    prefix=header+'\n\n'+guard.removeprefix('import Lean\n')+'\n\n'
    def run(label,application,root):
        check='#oma_guard proof '+root+' @'+compact.PID
        code=prefix+application+'\n'+check+'\n#print axioms _root_.'+root+'\n'
        path=out/(label+'.lean')
        verify.put(path,code.encode())
        r=sp.run([str(lean),'-j2','--json',path.name],env=env,cwd=out,
                 stdout=sp.PIPE,stderr=sp.STDOUT)
        verify.put(out/(label+'.log'),r.stdout)
        msgs=[json.loads(line) for line in r.stdout.splitlines() if line.startswith(b'{')]
        expected_line=code[:code.rindex(check)].count('\n')+1
        messages=[m for m in msgs if m.get('pos',{}).get('line')==expected_line]
        errors=[m for m in msgs if m.get('severity')=='error']
        if len(messages)!=1:
            raise ValueError(label+' missing message at the guard command')
        got=messages[0]['data']
        print(label,r.returncode,got,flush=True)
        if label=='LocalTypeCheck':
            if r.returncode or errors or got!='OMA guard: ok':
                raise ValueError('failed to match the target')
            verify.check_axioms([root],'\n'.join(m['data'] for m in msgs))
        elif (not r.returncode or len(errors)!=1 or errors[0]!=messages[0]
              or 'OMA guard:' not in got or 'E137Audit.zero_case' not in got):
            raise ValueError('expected a specific rejection of the weakened theorem')
        return dict(theorem=root,command=check,diagnostic=got,exit_code=r.returncode)
    # The original conclusion with k fixed to zero has an elementary proof.
    weak="""theorem E137Audit.zero_case :
    (fun k : ℕ => ∀ᶠ n in Filter.atTop, ∀ (m : ℕ) (_hm : 0 < m),
      letI N := ∏ x ∈ Finset.Ioc m (m + n), x
      ∃ P : Finset ℕ, P.card = k ∧ ∀ p ∈ P, p.Prime ∧ p ∣ N ∧ ¬p^2 ∣ N) 0 := by
  exact Filter.Eventually.of_forall fun _ _ _ => ⟨∅,rfl,by simp⟩
"""
    report=dict(kind='local type comparison only',guard_sha256=GUARD_SHA,
                application_sha256=verify.sha(proof.encode()),target=compact.PID,
                negative=run('LocalWeakControl',weak,'E137Audit.zero_case'),
                positive=run('LocalTypeCheck',body,'OMA.solution'))
    verify.put(out/'LocalTypeCheck.json',(json.dumps(report,indent=2)+'\n').encode())

if __name__=='__main__':
    main()
