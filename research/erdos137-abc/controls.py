#!/usr/bin/env python3
"""Negative controls for the exact-statement audit. Run after the positive checks."""
import argparse
import json
import os
from pathlib import Path
import subprocess as sp
import build_abc
import compact
import independent
import other
import port433
import verify

def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('work',type=Path)
    parser.add_argument('--formal',type=Path,required=True)
    parser.add_argument('--toolchain',type=Path,required=True)
    parser.add_argument('--lean4lean',type=Path,help='built tree used by other.py')
    parser.add_argument('--nanoda',type=Path,help='built tree used by independent.py')
    a=parser.parse_args()
    fc=a.formal.resolve()
    ml=fc/'.lake/packages/mathlib'
    root=a.work.resolve()
    out=root/'proof433'
    tool=a.toolchain.resolve()
    ext='.exe' if os.name=='nt' else ''
    lean=tool/'bin'/('lean'+ext)
    env=build_abc.get_env(ml,tool,out,root/'port433',fc/'.lake/build/lib/lean')
    env.update(LEAN_NUM_THREADS='2',LEAN_SYSROOT=str(tool))
    if other.rev(fc)!=verify.FORMAL or other.rev(ml)!=port433.OLDMATHLIB:
        raise ValueError('unexpected checkout')
    if port433.OLDLEAN not in sp.check_output([str(lean),'--version'],env=env).decode():
        raise ValueError('incorrect Lean')
    result={}
    def expect_failure(label,cmd,needle):
        r=sp.run(cmd,env=env,stdout=sp.PIPE,stderr=sp.STDOUT,cwd=out)
        log=r.stdout.decode('utf-8',errors='replace')
        if r.returncode==0 or needle not in log:
            raise ValueError(label+' did not reject for the expected reason: '+log[-500:])
        result[label]=dict(exit_code=r.returncode,diagnostic=needle)
        print('expected rejection:',label,r.returncode,needle,flush=True)
    # Compact433 imports the untouched upstream module. Request its original
    # declaration (which contains a placeholder), in place of OMA.solution.
    roots=['Compact433',compact.PID]
    msg='unexpected axiom sorryAx'
    expect_failure('upstream_lean',[str(lean),'-j2','--run',str(verify.HERE/'Replay433.lean'),*roots],msg)
    if a.lean4lean:
        ld=a.lean4lean.resolve()
        if other.rev(ld)!=other.L4OLD:
            raise ValueError('incorrect Lean4Lean')
        runner=ld/'.lake/build/bin'/('replay137'+ext)
        expect_failure('upstream_lean4lean',[str(runner),*roots],msg)
    if a.nanoda:
        nd=a.nanoda.resolve()
        if other.rev(nd)!=independent.NANO:
            raise ValueError('incorrect nanoda')
        checker=nd/'target/release'/('nanoda_bin'+ext)
        # Keep exactly the successful export, remove just one allowed axiom.
        report=json.loads((out/'IndependentCompact433.json').read_bytes())
        config=report['config']
        if report['exit_code']!=0 or config['export_file_path']!='Compact433.ndjson':
            raise ValueError('run independent.py first')
        if config['permitted_axioms']!=independent.ALLOWED or not config['unpermitted_axiom_hard_error']:
            raise ValueError('unexpected axiom settings')
        import hashlib
        with (out/'Compact433.ndjson').open('rb') as f:
            h=hashlib.sha256()
            for chunk in iter(lambda:f.read(262144),b''):
                h.update(chunk)
        if h.hexdigest()!=report['sha256']:
            raise ValueError('file does not match its positive control')
        config['permitted_axioms'].remove('propext')
        config.pop('pp_output_path',None)
        config['pp_declars']=[]
        config['print_axioms']=False
        test=out/'DenyPropext.json'
        verify.put(test,(json.dumps(config,indent=2)+'\n').encode())
        expect_failure('nanoda_without_propext',[str(checker),test.name],
                       'export file declares unpermitted axiom "propext"')
        result['nanoda_without_propext']['export_sha256']=h.hexdigest()
    verify.put(out/'controls.json',(json.dumps(result,indent=2)+'\n').encode())

if __name__=='__main__':
    main()
