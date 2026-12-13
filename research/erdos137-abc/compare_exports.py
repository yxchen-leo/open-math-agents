#!/usr/bin/env python3
"""Compare an original declaration and a proved declaration as exported terms.

This is a deliberately narrow check for the two pinned 4.33.1 exports. It is
independent of the elaborator's definitional equality check. The exports have a
byte-identical prefix including all declarations used to form the statement.
Beyond that prefix we compare the two type expressions by de Bruijn syntax.
The original proof is a placeholder and plays no part in the positive replay.
"""
import argparse
import hashlib
import json
from pathlib import Path

TARGET='Erdos137.erdos_137.variants.multiple_powerful_factors'
ANSWER='OMA.solution'
FORMAL='9097e2f90e66d2f6244209cb1c07f7120d17ec53'
FC_FILE='aec701ac8a19a3959478c27efc22b135b5ba4d073f7cde4000973f1bb3d0576c'
EXP33='15f6055e299ad5b89345e533cc2192f4cc00f659'
LEAN='819816b2e0a3bf405af45ae5c7af2491d8f5bee6'
COMMON=9770115
COMMON_HASH='6a3bdfca2a4882473f1ea220d5e81ed0e59c253d3bc80087c7efbad1465dfea4'
PERMITTED=['propext','Classical.choice','Quot.sound']

def ensure(condition, message):
    if not condition:
        raise ValueError(message)

def sha(data):
    return hashlib.sha256(data).hexdigest()

def tree(file, name, is_reference, prefix):
    # The export is a dependency-ordered sequence. Entries for names, levels
    # and expressions have three independent sets of integer indices.
    names={0:()}
    common_expressions=set()
    levels={0}
    extra={}
    found=[]
    axes=[]
    digest=hashlib.sha256()
    def decoded(n):
        return '.'.join(map(str,names[n]))
    with file.open('rb') as source:
        shared=source.read(COMMON)
        ensure(shared==prefix and sha(shared)==COMMON_HASH, 'different base declarations')
        digest.update(shared)
        for row in shared.splitlines():
            t=json.loads(row)
            if 'meta' in t:
                ensure(t['meta']['lean']['githash']==LEAN, 'wrong compiler')
            elif 'in' in t:
                v=t.get('str',t.get('num'))
                names[t['in']]=names[v['pre']]+(v.get('str',v.get('i')),)
            elif 'il' in t:
                levels.add(t['il'])
            elif 'ie' in t:
                common_expressions.add(t['ie'])
            elif 'axiom' in t:
                axes.append(decoded(t['axiom']['name']))
        common_names=set(names)
        ensure(sorted(axes)==sorted(PERMITTED), 'unexpected common axioms')
        # Only the first few additional expression rows can be part of the
        # target in these exports. Stop recording expression entries at the
        # first new definition or theorem. Continue scanning *all* headers.
        collecting=True
        for row in source:
            digest.update(row)
            if not collecting and not row.startswith((b'{"in":', b'{"thm":', b'{"axiom":')):
                continue
            t=json.loads(row)
            if 'in' in t:
                ensure(t['in'] not in names,'duplicate name index')
                v=t.get('str',t.get('num'))
                names[t['in']]=names[v['pre']]+(v.get('str',v.get('i')),)
            elif 'ie' in t:
                index=t.pop('ie')
                ensure(index not in common_expressions and index not in extra,
                       'duplicate expression index')
                extra[index]=t
            elif 'axiom' in t:
                axes.append(decoded(t['axiom']['name']))
            elif 'def' in t or 'thm' in t:
                collecting=False
                entry=t.get('thm')
                if entry and names[entry['name']]==tuple(name.split('.')):
                    ensure('value' in entry and not entry['levelParams'],'missing proof or wrong universes')
                    found.append(entry)
            else:
                raise ValueError('unanticipated item while reading type')
    ensure(len(found)==1, 'missing or duplicate root for '+name)
    allowed=PERMITTED+(['sorryAx'] if is_reference else [])
    ensure(sorted(axes)==sorted(allowed),'unexpected axiom list for '+name)
    binders=[]
    reachable=set()
    def expand(idx):
        if idx in common_expressions:
            return ('common',idx)
        reachable.add(idx)
        obj=extra[idx]
        ensure(len(obj)==1,'unsupported node')
        op,payload=next(iter(obj.items()))
        if op=='app':
            ensure(set(payload)=={'fn','arg'},op)
            return (op,expand(payload['fn']),expand(payload['arg']))
        if op=='const':
            ensure(set(payload)=={'name','us'} and payload['name'] in common_names and
                   all(x in levels for x in payload['us']), 'non-common symbol')
            return (op,payload['name'],tuple(payload['us']))
        if op in ('lam','forallE'):
            ensure(set(payload)=={'name','type','body','binderInfo'},op)
            binders.append(decoded(payload['name']))
            return (op,payload['binderInfo'],expand(payload['type']),expand(payload['body']))
        raise ValueError('unhandled expression '+op)
    syntax=expand(found[0]['type'])
    info=dict(root=name,sha256=digest.hexdigest(),type_index=found[0]['type'],
              proof_index=found[0]['value'],new_type_nodes=len(reachable),
              binder_labels=binders,axioms=axes)
    return syntax,info

def compare(reference, proof):
    with reference.open('rb') as f:
        prefix=f.read(COMMON)
    src,ref=tree(reference,TARGET,True,prefix)
    dst,ans=tree(proof,ANSWER,False,prefix)
    ensure(src==dst,'type mismatch after ignoring bound variable labels')
    return dict(formal_conjectures=FORMAL,formal_source_sha256=FC_FILE,lean4export=EXP33,
                shared_bytes=COMMON,shared_sha256=sha(prefix),
                reference_with_placeholder=ref,proved=ans,
                equal_de_bruijn_types=True)

def export_reference(base, formal, tool, exporter):
    import subprocess as sp
    import os
    import build_abc
    import other
    import port433
    out=base/'proof433'
    ml=formal/'.lake/packages/mathlib'
    ensure(other.rev(formal)==FORMAL and other.rev(ml)==port433.OLDMATHLIB and
           other.rev(exporter)==EXP33,'unexpected checkout')
    ext='.exe' if os.name=='nt' else ''
    src=out/'FormalConjectures/ErdosProblems/137.lean'
    ensure(sha(src.read_bytes())==FC_FILE, 'wrong upstream file')
    env=build_abc.get_env(ml,tool,out,formal/'.lake/build/lib/lean')
    env.update(LEAN_SYSROOT=str(tool),LEAN_NUM_THREADS='2')
    program=exporter/'.lake/build/bin'/('lean4export'+ext)
    with (out/'Reference433.ndjson').open('wb') as f:
        sp.run([str(program),'FormalConjectures.ErdosProblems.«137»','--',TARGET],
               cwd=out,env=env,stdout=f,check=True)

if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('work',type=Path,help='4.33.1 build directory')
    p.add_argument('--formal',type=Path)
    p.add_argument('--toolchain',type=Path)
    p.add_argument('--lean4export',type=Path)
    p.add_argument('--existing',action='store_true')
    a=p.parse_args()
    base=a.work.resolve()
    if not a.existing:
        if not (a.formal and a.toolchain and a.lean4export):
            p.error('supply --formal, --toolchain and --lean4export or use --existing')
        export_reference(base,a.formal.resolve(),a.toolchain.resolve(),a.lean4export.resolve())
    out=base/'proof433'
    info=compare(out/'Reference433.ndjson',out/'Compact433.ndjson')
    audit=json.loads((out/'IndependentCompact433.json').read_bytes())
    ensure(info['proved']['sha256']==audit['sha256'] and audit['exit_code']==0 and
           audit['lean4export']==EXP33, 'wrong proof export')
    (out/'TypeComparison.json').write_bytes((json.dumps(info,indent=2)+'\n').encode())
    print('Exported types equal up to binder labels. Compared',COMMON,'shared bytes.')
    print('Reference labels',info['reference_with_placeholder']['binder_labels'])
    print('Proof labels',info['proved']['binder_labels'])
