"""Extract exactly the OAI Lean dependency graph of the integer abc theorem.

Python 3.10+, Git 2.4x+. The source bytes are checked against the blob
identifiers in a pinned tree.  This tool does not execute downloaded code.
"""
from pathlib import Path
import argparse
import hashlib
import json
import os
import re
import subprocess

REV = '0a7d702ba75db81ba09de7600adeefcd637588c1'
ROOT = 'OAI.NumberTheory.ABC.Main'
URL = 'https://github.com/openai/math.git'
IMPORT = re.compile(r'^(?:(?:public|meta|private|all)\s+)*import\s+(?:all\s+)?([^\s]+)', re.M)
NAME = re.compile(r'OAI(?:\.[\w\']+)+')

def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('path', type=Path)
    parser.add_argument('--offline', action='store_true')
    args = parser.parse_args()
    base = args.path.resolve()
    repo = base / 'math'
    dest = base / 'src'
    repo.mkdir(parents=True, exist_ok=True)
    dest.mkdir(parents=True, exist_ok=True)
    env = {**os.environ, 'GIT_NO_LAZY_FETCH':'1', 'GIT_TERMINAL_PROMPT':'0'}
    def git(*argv, data=None, check=True):
        p = subprocess.run(['git','-C',str(repo),'-c','http.version=HTTP/1.1',*argv],
                           input=data,stdout=subprocess.PIPE,check=check,env=env)
        return p.stdout
    if not (repo / '.git').exists():
        if args.offline:
            raise RuntimeError('missing Git tree')
        git('init','-q')
        git('config','core.autocrlf','false')
        git('config','core.longpaths','true')
        git('remote','add','origin',URL)
        git('config','remote.origin.promisor','true')
        git('config','remote.origin.partialclonefilter','blob:none')
    if git('remote','get-url','origin').decode().strip()!=URL:
        raise RuntimeError('not the intended repository')
    if git('rev-parse','--verify',REV+'^{commit}',check=False).decode().strip()!=REV:
        if args.offline:
            raise RuntimeError('missing commit')
        git('fetch','-q','--depth=1','--no-tags','--filter=blob:none','origin',REV)
    raw = git('ls-tree','-r',REV,'lean/OAI')
    table = {}
    for line in raw.decode().splitlines():
        info, rel = line.split('\t',1)
        if info.startswith('100644 blob ') and rel.endswith('.lean'):
            key=rel[5:-5].replace('/','.')
            table[key]=info.split()[-1]
    def batch(keys):
        return ''.join(table[k]+'\n' for k in keys).encode('ascii')
    def fetch(keys):
        rows=git('cat-file','--batch-check',data=batch(keys)).decode().splitlines()
        assert len(rows)==len(keys)
        missing=[key for key,row in zip(keys,rows) if row.endswith(' missing')]
        if missing:
            if args.offline:
                raise RuntimeError(f'missing {len(missing)} blobs')
            print(f'fetching {len(missing)} Lean modules', flush=True)
            git('fetch','-q','--no-tags','--no-write-fetch-head','--recurse-submodules=no',
                '--no-auto-maintenance','--filter=blob:none','--stdin','origin',data=batch(missing))
    # Prefetch only subdirectories actually used, never the entire mathematics repo.
    seen=set()
    pending={ROOT}
    mods={}
    mathlib=set()
    while pending:
        keys=sorted(pending)
        pending=set()
        for key in keys:
            if not NAME.fullmatch(key) or key not in table:
                raise ValueError(key)
        fetch(keys)
        raw=git('cat-file','--batch',data=batch(keys))
        pos=0
        for key in keys:
            eol=raw.index(b'\n',pos)
            oid,kind,length=raw[pos:eol].decode().split()
            assert oid==table[key] and kind=='blob'
            data=raw[eol+1:eol+1+int(length)]
            pos=eol+2+int(length)
            assert hashlib.sha1(b'blob '+length.encode()+b'\0'+data).hexdigest()==oid
            p=dest / (key.replace('.','/')+'.lean')
            p.parent.mkdir(parents=True, exist_ok=True)
            if not p.is_file() or p.read_bytes()!=data:
                p.write_bytes(data)
            deps=[]
            for name in IMPORT.findall(data.decode('utf-8')):
                if name.startswith('OAI.'):
                    deps.append(name)
                elif name.startswith('Mathlib.'):
                    mathlib.add(name)
                elif name not in ('Mathlib','Lean','Std','Init') and not name.startswith(('Lean.','Std.','Init.')):
                    raise ValueError((key,name))
            mods[key]=dict(sha=oid,size=len(data),imports=deps)
            pending.update(deps)
            seen.add(key)
        pending-=seen
        print(f'have {len(seen)} modules, next {len(pending)}',flush=True)
    order=[]
    def visit(key):
        if key in order:
            return
        for dep in mods[key]['imports']:
            visit(dep)
        order.append(key)
    visit(ROOT)
    assert set(order)==set(mods)
    payload=dict(rev=REV,modules=mods,order=order,mathlib=sorted(mathlib))
    (base/'closure.json').write_text(json.dumps(payload,indent=2,ensure_ascii=False)+'\n',encoding='utf-8')
    print('pinned closure',len(mods),'modules',sum(v['size'] for v in mods.values()),'bytes',
          len(mathlib),'direct Mathlib imports')
if __name__=='__main__':
    main()
