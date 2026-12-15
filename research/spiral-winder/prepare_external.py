"""Reproduce the source tree for our 5,984 external Lean modules.

Copy only verified text inputs into a new, empty directory. By default
use the upstream sources unchanged. --adjust applies the listed diffs.
--build optionally compiles the resulting tree under a Mathlib environment.
"""
from pathlib import Path
import argparse
import hashlib
import os
import re
import sys
import json
import subprocess
from graphlib import TopologicalSorter
from shutil import which

HERE=Path(__file__).resolve().parent/'external'


def expect(ok,msg):
    if not ok: raise ValueError(msg)


def blob(raw):
    return hashlib.sha1(b'blob '+str(len(raw)).encode()+b'\0'+raw).hexdigest()


def apply(name,record,raw):
    path=HERE/(name+'.diff')
    expect(record['patch']==path.name,name)
    patch=path.read_bytes()
    expect(hashlib.sha256(patch).hexdigest()==record['patchSha256'],name)
    lines=raw.splitlines(keepends=True)
    delta=patch.splitlines(keepends=True)
    file=('lean/'+name.replace('.','/')+'.lean\n').encode('utf8')
    expect(delta[:2]==[b'--- a/'+file,b'+++ b/'+file],name)
    index=2
    old=0
    result=[]
    while index<len(delta):
        h=re.fullmatch(rb'@@ -(\d+)(?:,(\d+))? \+(\d+)(?:,(\d+))? @@\n',delta[index])
        expect(h is not None,(name,index))
        start,n,at,m=map(lambda x: 1 if x is None else int(x),h.groups())
        index+=1
        begin=start-int(n>0)
        expect(old<=begin<=len(lines),name)
        result.extend(lines[old:begin])
        old=begin
        prev=len(result)
        expect(prev==at-int(m>0),name)
        while index<len(delta) and not delta[index].startswith(b'@@'):
            op,data=delta[index][:1],delta[index][1:]
            index+=1
            expect(op in [b' ',b'+',b'-'],name)
            if op!=b'+':
                expect(old<len(lines) and lines[old]==data,(name,index,old))
                old+=1
            if op!=b'-':
                result.append(data)
        expect(old==begin+n and len(result)==prev+m,name)
    result.extend(lines[old:])
    out=b''.join(result)
    expect(blob(out)==record['localBlob'],name)
    return out


def order(info):
    # Row i lists direct OAI imports as indices into sorted(module names).
    rows=json.loads((HERE/'imports-index.json').read_bytes())
    names=sorted(info['modules'])
    expect(len(rows)==len(names),'import table length')
    deps={n:[names[j] for j in row] for n,row in zip(names,rows)}
    expect(set(deps)==set(info['modules']),'dependency table')
    seq=list(TopologicalSorter(deps).static_order())
    expect(len(seq)==len(deps) and seq[-1]==info['target'],'nonlocal imports')
    return seq


def rel(name):
    expect(re.fullmatch(r"OAI(?:\.[\w']+)+",name),name)
    return Path(*name.split('.'))


def prepare(source,dest,info,seq,adjust):
    if (source/'lean/OAI').is_dir():source=source/'lean'
    expect((source/'OAI').is_dir(),'provide OpenAI math repository root or lean directory')
    dest.mkdir(exist_ok=True,parents=True)
    expect(not any(dest.iterdir()),'need empty output folder')
    for name in seq:
        f=rel(name).with_suffix('.lean')
        raw=(source/f).read_bytes().replace(b'\r\n',b'\n')
        expect(blob(raw)==info['modules'][name],name)
        if adjust and name in info['changes']:
            raw=apply(name,info['changes'][name],raw)
        path=dest/'src'/f
        path.parent.mkdir(parents=True,exist_ok=True)
        with path.open('xb') as fp:fp.write(raw)
    print(f"Prepared {len(seq)} verified files with {len(info['changes']) if adjust else 0} adjustments.",flush=True)


def compile_all(dest,info,seq,adjust):
    tool=which('lean')
    expect(tool,'set PATH and LEAN_PATH for the correct Lean and Mathlib')
    ver=subprocess.check_output([tool,'--version']).decode().strip()
    expect('4.34.1' in ver,ver)
    print(ver)
    src=dest/'src'
    obj=dest/'obj'
    obj.mkdir(parents=True,exist_ok=True)
    env=os.environ.copy()
    env['LEAN_PATH']=os.pathsep.join(filter(bool,[str(obj),env.get('LEAN_PATH')]))
    for i,name in enumerate(seq,1):
        f=rel(name)
        path=src/f.with_suffix('.lean')
        target=obj/f.with_suffix('.olean')
        target.parent.mkdir(parents=True,exist_ok=True)
        expected=info['modules'][name]
        if adjust and name in info['changes']:
            expected=info['changes'][name]['localBlob']
        expect(blob(path.read_bytes())==expected,name)
        print(f'{i}/{len(seq)} {name}',flush=True)
        cmd=[tool,'-j1','-DElab.async=false','-DmaxHeartbeats=3200000',
             '-DautoImplicit=false','-R',src,'-o',target,path]
        subprocess.run(cmd,check=True,env=env)
    print(f'Built {len(seq)} modules. Prepend {obj} to LEAN_PATH.')


def run():
    cli=argparse.ArgumentParser(description=__doc__)
    cli.add_argument('source',type=Path)
    cli.add_argument('out',type=Path)
    cli.add_argument('--adjust',action='store_true')
    cli.add_argument('--build',action='store_true',help='compile, sequential, can take many hours')
    args=cli.parse_args()
    info=json.loads((HERE/'inputs.json').read_bytes())
    seq=order(info)
    dest=args.out.resolve()
    prepare(args.source.resolve(),dest,info,seq,args.adjust)
    if args.build:compile_all(dest,info,seq,args.adjust)


if __name__=='__main__':run()
