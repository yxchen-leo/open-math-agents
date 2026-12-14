#!/usr/bin/env python3
"""Compare reachable OAI names, including private names, in separate Lean environments."""
import argparse
import json
import os
from pathlib import Path
import re
import subprocess as sp
import build_abc as build
import compact, port433, verify, other
from verify import HERE, sha, put
from compare_exports import ensure

A='OAI.NumberTheory.ABC.'
ABC=A+'abc'
OB=A+'finite_obstruction'
COST=A+'Cost.no_transport'
ASS=A+'Rational.assemble'
SPECIAL='E137Proof.TripleStep.solution'
SQUARE='E137Proof.Squares.solution'
MODULES={'Compact433':['OMA.solution',ABC,OB,COST,ASS],
         'StepClose433':[SPECIAL,'E137Proof.TripleStep.small_list'],
         'SquareTarget433':[SQUARE,'E137Proof.Squares.square_list'],
         'OneScale433':['OMA.solution'],
         'Cubic433':['OMA.solution'],
         'Pair433':['OMA.solution']}

def inspector():
    basic=(HERE/'Origins137.lean').read_text(encoding='utf-8')
    code=basic[:basic.index('unsafe def main')]
    code=code.replace('import Lean.CoreM','import Lean.CoreM\nimport Lean.Data.Json')
    code=code.replace('def inspectTarget', '''/-- Exact name components, leaf first. Prefix s or n distinguishes strings and numerals. -/
def parts : Name → List String
  | .anonymous => []
  | .str p s => ("s" ++ s) :: parts p
  | .num p k => ("n" ++ toString k) :: parts p

def inspectTarget''')
    code=code.replace('      count := count + 1','''      let tag := match ci with
        | .thmInfo _ => "theorem"
        | .defnInfo _ => "definition"
        | .opaqueInfo _ => "opaque"
        | .inductInfo _ => "inductive"
        | .ctorInfo _ => "constructor"
        | .recInfo _ => "recursor"
        | .axiomInfo _ => "axiom"
        | .quotInfo _ => "quotient"
      IO.println (toJson ([origin.toString, tag, n.toString] ++ parts n)).compress
      count := count + 1''')
    return (code+'''
unsafe def main (args : List String) : IO UInt32 := do
  initSearchPath (← findSysroot)
  let mod :: targets := args | throw (IO.userError "missing module and roots")
  Lean.withImportModules #[{module := mod.toName}] {} fun env => do
    for n in targets do
      IO.println s!"begin {n}"
      inspectTarget env n.toName []
        [`sorryAx, `ABC.abc,`Erdos137.erdos_137.variants.multiple_powerful_factors]
    IO.println "origin sets OK"
    return 0
''').encode()

def gather(base,tool,fc,mods,isolated=False):
    if isolated:build.clean_square_tree(base,True)
    ml=fc/'.lake/packages/mathlib'
    out=base/'proof433'
    abc=base/'port433'
    env=build.get_env(ml,tool,out,abc,fc/'.lake/build/lib/lean')
    env['LEAN_NUM_THREADS']='1'
    lean=tool/'bin'/('lean.exe' if os.name=='nt' else 'lean')
    ensure(other.rev(fc)==verify.FORMAL and other.rev(ml)==port433.OLDMATHLIB and
           port433.OLDLEAN in sp.check_output([str(lean),'--version'],env=env).decode(),'different inputs')
    folder=out/'name_sets'
    inspector_file=folder/'CompareNames.lean'
    put(inspector_file,inspector())
    for mod in mods:
        names=MODULES[mod]
        f=out/(mod+'.lean')
        expected=compact.make().encode() if mod=='Compact433' else (HERE/f.name).read_bytes()
        ensure(f.read_bytes()==expected,'source mismatch '+mod)
        log=folder/(mod+'.log')
        print('Reading',mod,'from its own environment',flush=True)
        with log.open('wb') as handle:
            rc=sp.run([str(lean),'-j1','--run',inspector_file,mod,*names],env=env,cwd=base,
                      stdout=handle,stderr=sp.STDOUT).returncode
        if rc:
            print(log.read_text(encoding='utf-8',errors='replace')[-1300:])
            raise SystemExit('Lean name query failed')
        parse(log,mod)

def parse(file,mod):
    pieces=file.read_text(encoding='utf-8').split('begin ')
    ensure(pieces[-1].rstrip().endswith('origin sets OK'),'unfinished log')
    ensure(len(pieces)==len(MODULES[mod])+1,'different roots')
    result=[]
    for name,block in zip(MODULES[mod],pieces[1:]):
        lines=block.splitlines()
        ensure(lines[0]==name and 'root '+name in lines,'different target')
        lookup={}
        for s in lines:
            if not s.startswith('['):continue
            source,tag,pretty,*parts=json.loads(s)
            key=tuple(parts)
            ensure(key and key not in lookup and source.startswith('OAI.'),'duplicate OAI name')
            lookup[key]=(source,tag,pretty)
        n=int(re.search('^OAI reachable declarations ([0-9]+)$',block,re.M)[1])
        imports=set(re.findall('^source (\\S+) [0-9]+$',block,re.M))
        ensure(len(lookup)==n>0 and {v[0] for v in lookup.values()}<=imports,'inconsistent origins')
        if mod!='Compact433':
            ensure(not imports.intersection(build.DROPPED) and len(imports)==504,'unexpected imports')
        result.append(lookup)
    return result

def digest(s):
    return sha(json.dumps(sorted((k,*v[1:]) for k,v in s.items()),ensure_ascii=False,separators=(',',':')).encode())
def describe(s):
    return {'names':len(s),'contributing_modules':len({v[0] for v in s.values()}),'names_sha256':digest(s)}
def examples(large,small):
    return [{'source':m,'kind':kind,'name':name} for m,kind,name in
            sorted(large[k] for k in set(large)-set(small))]
def report(work,sep=None):
    def read(w,mod):return parse(w/'proof433/name_sets'/(mod+'.log'),mod)
    direct,abc,ob,cost,ass=read(work,'Compact433')
    closed,small=read(work,'StepClose433')
    groups=[direct,abc,ob,cost,ass,closed,small]
    if sep:
        sq,sq_list=read(sep,'SquareTarget433')
        scale,=read(sep,'OneScale433')
        cb,=read(sep,'Cubic433')
        pair,=read(sep,'Pair433')
        groups+=[sq,sq_list,scale,cb,pair]
    inventory={}
    for g in groups:
        for k,v in g.items():
            ensure(inventory.setdefault(k,v)[1:]==v[1:],'different kind for the same name')
    ensure(set(cost)<=set(ob)<=set(abc) and set(ass)<=set(abc),'component mismatch')
    ensure(set(ob)|set(ass)<=set(closed),'missing core')
    keys=['compact_application','full_abc','finite_obstruction','no_transport','rational_assemble',
          'linked_application','small_list']
    if sep:keys+=['square_application','square_list','one_scale_application','cubic_application','pair_application']
    ans=dict(lean=port433.OLDLEAN,abc=build.REV,query_sha256=sha(inspector()),
             groups={k:describe(g) for k,g in zip(keys,groups)},differences={})
    for k,sub in zip(keys,groups):
        if k in ['full_abc','finite_obstruction','no_transport','rational_assemble']:continue
        left=examples(abc,sub)
        right=examples(sub,abc)
        changed=[{'name':abc[n][2],'full_module':abc[n][0],'this_module':sub[n][0]}
                 for n in sorted(set(abc)&set(sub)) if abc[n][0]!=sub[n][0]]
        ans['differences'][k]=dict(only_in_full_abc=left,only_in_this_proof=right,
                                   same_name_different_module=changed)
    return ans

def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('work',type=Path,help='4.33.1 core and check_steps.py --only all')
    p.add_argument('--separate',type=Path,help='4.33.1 isolated build including check_scale.py')
    p.add_argument('--toolchain',type=Path,required=True)
    p.add_argument('--formal',type=Path,required=True)
    p.add_argument('--only',choices=['core','isolated','both','logs'],default='both')
    p.add_argument('--write',type=Path)
    a=p.parse_args()
    w=a.work.resolve()
    sep=a.separate.resolve() if a.separate else None
    if a.only in ('core','both'):
        gather(w,a.toolchain.resolve(),a.formal.resolve(),list(MODULES)[:2])
    if a.only in ('isolated','both'):
        ensure(sep is not None,'--separate is required')
        gather(sep,a.toolchain.resolve(),a.formal.resolve(),list(MODULES)[2:],True)
    d=report(w,sep)
    print({k:v['names'] for k,v in d['groups'].items()})
    print({k:[len(v['only_in_full_abc']),len(v['only_in_this_proof'])] for k,v in d['differences'].items()})
    if a.write:
        ensure(sep is not None,'use both builds for the saved report')
        put(a.write,(json.dumps(d,ensure_ascii=False,indent=2)+'\n').encode())

if __name__=='__main__':
    main()
