"""Check this directory and optionally rebuild its Lean declarations.

Requires Python >=3.10. Build and compare work in a new, empty directory.
This script does not make network requests.
"""
import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import prepare_references as refs

HERE = Path(__file__).resolve().parent
NAMES = ['PublicSpiralResults', 'PublicCountResults', 'PublicSizeResults',
         'PublicTowerResults', 'PublicFinal']
STANDARD = {'propext', 'Classical.choice', 'Quot.sound'}


def need(b, reason):
    if not b:
        raise ValueError(reason)


def verify_report(n, report):
    names = re.findall(r"^#print axioms (\w+)", (HERE/(n+'.lean')).read_text('utf8'), re.M)
    results = re.findall(r"'Verified\.(\w+)' depends on axioms:\s*\[([^]]*)\]", report, re.S)
    need(len(names) == len(results) == 39, 'expected 39 axiom reports')
    need([name for name,_ in results] == names, 'unrecognized proof list')
    for name, text in results:
        need({s.strip() for s in text.split(',')} <= STANDARD, name)


def integrity():
    for line in (HERE/'SHA256SUMS').read_text('utf8').splitlines():
        h, f = line.split('  ', 1)
        p = (HERE/f).resolve()
        need(p.is_relative_to(HERE), f)
        need(hashlib.sha256(p.read_bytes()).hexdigest() == h, f)
    builds = json.loads((HERE/'logs/builds.json').read_bytes())
    need(len(builds)==10 and len({(a['name'],a['mode']) for a in builds}) == 10,'build index')
    for a in builds:
        need(a['rc']==0 and a['name'] in NAMES,a['name'])
        need(hashlib.sha256((HERE/(a['name']+'.lean')).read_bytes()).hexdigest()==a['sha256'],a['name'])
        need(hashlib.sha256((HERE/'logs'/a['log']['file']).read_bytes()).hexdigest()==a['log']['sha256'],a['log']['file'])
    verify_report(NAMES[-1], (HERE/'logs/PublicFinal.34.txt').read_text('utf8'))
    s = (HERE/'logs/ComparePublic.34.txt').read_text('utf8')
    upstream = json.loads((HERE/'upstream.json').read_bytes())
    keys = [k for k,r in upstream['files'].items() if 'ref' in r]
    need(len(keys)==17, 'upstream')
    for k in keys:
        q='OMA.S_'+k.replace('-','_')
        need('identical: type of '+q+'.main = body of '+q+'.Target' in s,k)
    print('Matched checksums, 10 recorded runs, 39 axiom reports and 17 recorded comparisons.')


def run(work, statements, compare_only, full_replay):
    work.mkdir(parents=True, exist_ok=True)
    need(not any(work.iterdir()),'please choose an empty output directory')
    lean = shutil.which('lean')
    replay = shutil.which('leanchecker')
    need(lean and replay, 'put lean and leanchecker on PATH')
    env = dict(os.environ)
    env['LEAN_PATH']=os.pathsep.join(filter(None, [str(work),env.get('LEAN_PATH')]))

    def call(*args):
        print('+', *args, flush=True)
        r = subprocess.run(args,env=env,stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
        s = r.stdout.decode('utf8',errors='replace')
        print(s,end='',flush=True)
        r.check_returncode()
        return s

    def obj(n):
        return work/(n+'.olean')

    def compile_module(n):
        return call(lean,'-j1','-DElab.async=false','-DautoImplicit=false','-R',work,
                    '-o',obj(n),work/(n+'.lean'))

    need('4.34.1' in call(lean,'--version'), 'use the pinned toolchain')
    for n in NAMES:
        if compare_only and n not in ['PublicSpiralResults','PublicTowerResults']:
            continue
        shutil.copyfile(HERE/(n+'.lean'), work/(n+'.lean'))
        s = compile_module(n)
        need('sorryAx' not in s and "uses 'sorry'" not in s,n)
        if n == 'PublicFinal':
            verify_report(n,s)
            r = call(lean,'-j1','--run',HERE/'external/InterfaceReplay.lean',n)
            need('OK PublicFinal declarations 39 theorems 39' in r, n)
            if not full_replay:
                continue
        call(replay,'-v',n)
    if statements:
        references = refs.get_inputs(work,statements)
        for n in sorted(set(references.values())):
            compile_module(n)  # Unsolved statements are isolated inputs to the comparison.
        for key, ref in references.items():
            geom = ref.startswith('Reference') and ref!='ReferenceTowers'
            exe = HERE/('Compare.lean' if geom else 'CompareTowers.lean')
            mod = 'PublicSpiralResults' if geom else 'PublicTowerResults'
            r = call(lean,'-j1','--run',exe,obj(ref),obj(mod),key[3:] if geom else key)
            need('identical: type of OMA.S_'+key.replace('-','_')+'.main' in r,key)
        print('Compared',len(references),'statement types.')
    if compare_only:
        print('Comparison only. PublicFinal and the Schanuel import have not been checked.')


if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--build',type=Path,help='new empty directory in which to check Lean modules')
    parser.add_argument('--oma',type=Path,help='local OMA repository root at the pinned revision')
    parser.add_argument('--compare-only',action='store_true',help='two modules and the statement audit only')
    parser.add_argument('--private-replay',action='store_true',help='also use ordinary leanchecker on PublicFinal')
    a=parser.parse_args()
    integrity()
    if a.compare_only:
        need(a.oma and a.build and not a.private_replay,'--compare-only needs --build and --oma')
    if a.oma or a.private_replay:
        need(a.build,'please supply --build DIRECTORY')
    if a.build:
        run(a.build.resolve(),a.oma,a.compare_only,a.private_replay)
