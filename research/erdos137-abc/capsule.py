#!/usr/bin/env python3
"""Verify the included type comparison and run the independent Rust checker.

For the portable archive only. Requires Python 3.10+ and a separately built
nanoda executable for full verification. No Lean installation is needed.
"""
import argparse
import hashlib
import json
import lzma
from pathlib import Path
import subprocess as sp
import tempfile
import trace_compact
from compare_exports import compare, ensure, sha, TARGET, FC_FILE, PERMITTED

PIN='7aa17cf6d5aca6a298db935f5a317076db2d1e25'
REF='c0d3b7f8c384f035a9decd939004f9caf11c1e75884210130bcff250cd2895b9'
OBJ='21eff3227150324326bec1a8a2b1762d9bc6097842ea2a019fe56ea5d25de949'
SRC='084a03259e51231ed207e432d01e59c4482d406ca629962c8f0113913e15ab66'
ROOTS=['OMA.solution','E137Proof.Elementary.many','E137Proof.Elementary.many_high']
HERE=Path(__file__).resolve().parent

def extract(source, dest, size, digest):
    h=hashlib.sha256()
    done=0
    with lzma.open(source) as source_file, dest.open('xb') as f:
        for b in iter(lambda: source_file.read(1<<20),b''):
            done+=len(b)
            ensure(done<=size,'bad uncompressed size')
            h.update(b)
            f.write(b)
    ensure(size==done and h.hexdigest()==digest, 'bad export '+dest.name)

def run(program, source, expected_error=None, deny_propext=False):
    allowed=[a for a in PERMITTED if not (deny_propext and a=='propext')]
    cfg=dict(export_file_path=source.name,use_stdin=False,num_threads=2,
             stack_size_bytes=134217728,permitted_axioms=allowed,
             unpermitted_axiom_hard_error=True,nat_extension=True,string_extension=True,
             print_success_message=True,print_axioms=not expected_error,
             pp_declars=[] if expected_error else ROOTS,
             pp_options=dict(proofs=False,width=105))
    if not expected_error:
        cfg['pp_output_path']='readback.txt'
    folder=source.parent
    if not expected_error:
        (folder/'readback.txt').touch(exist_ok=False)
    (folder/'nanoda.json').write_bytes((json.dumps(cfg,indent=2)+'\n').encode())
    r=sp.run([str(program),'nanoda.json'],cwd=folder,stdout=sp.PIPE,stderr=sp.STDOUT)
    result=r.stdout.decode('utf-8',errors='replace').strip()
    if expected_error:
        ensure(r.returncode!=0 and expected_error in result, 'unexpected outcome '+result[-450:])
        print('Expected rejection of',source.name,'with',expected_error,flush=True)
    else:
        ensure(r.returncode==0 and result=='Checked 101717 declarations with no errors',
               'nanoda failed '+result[-600:])
        readback=(folder/'readback.txt').read_text(encoding='utf-8')
        printed=(HERE/'ReadbackCompact433.txt').read_text(encoding='utf-8')
        ensure(readback==printed,'unexpected theorem readback')
        print(result,flush=True)
        print(readback,flush=True)

def main():
    p=argparse.ArgumentParser(description=__doc__)
    group=p.add_mutually_exclusive_group(required=True)
    group.add_argument('--nanoda',type=Path,help='path to nanoda_bin at '+PIN)
    group.add_argument('--inspect',action='store_true',help='check data and types only, skip proof checking')
    p.add_argument('--temp',type=Path,help='use an existing directory with at least 1 GB free')
    a=p.parse_args()
    if a.nanoda and not a.nanoda.is_file():
        p.error('missing nanoda_bin')
    ensure(sha((HERE/'proofs'/(TARGET+'.lean')).read_bytes())==SRC, 'changed application file')
    ensure(sha((HERE/'reference'/'137.lean.txt').read_bytes())==FC_FILE,'changed upstream source')
    with tempfile.TemporaryDirectory(prefix='e137_',dir=a.temp) as folder:
        ref=Path(folder)/'Reference433.ndjson'
        obj=Path(folder)/'Compact433.ndjson'
        print('Reading the two compressed exports',flush=True)
        extract(HERE/(ref.name+'.xz'),ref,9776846,REF)
        extract(HERE/(obj.name+'.xz'),obj,922726921,OBJ)
        comparison=compare(ref,obj)
        ensure(comparison==json.loads((HERE/'TypeComparison.json').read_bytes()),'comparison changed')
        print('The exported propositions agree up to bound names.',flush=True)
        print('Positive proof object SHA-256',OBJ,flush=True)
        terms=trace_compact.trace(obj)
        ensure(terms==json.loads((HERE/'TermTrace.json').read_bytes()),'different proof terms')
        print('Checked four proof terms and eight paths, including the call to the ABC theorem.',flush=True)
        if a.inspect:
            print('Inspection only. Proof checking was skipped.')
            return
        checker=a.nanoda.resolve()
        run(checker,ref,'export file declares unpermitted axiom "sorryAx"')
        run(checker,obj,'export file declares unpermitted axiom "propext"',True)
        print('Checking the positive proof export',flush=True)
        run(checker,obj)
    print('Proof accepted by nanoda. Both negative controls rejected as expected.')

if __name__=='__main__':
    main()
