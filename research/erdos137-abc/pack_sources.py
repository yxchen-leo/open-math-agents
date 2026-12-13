#!/usr/bin/env python3
"""Create the optional offline source archive from already downloaded files."""
from pathlib import Path
from zipfile import ZipFile, ZipInfo, ZIP_DEFLATED
import argparse
import json
import hashlib
from verify import HERE, OTHER, sources, build

def main():
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument('work',type=Path,help='contains closure.json and src/OAI')
    ap.add_argument('--lts',type=Path,help='contains pinned-factors.*.lean')
    ap.add_argument('--out',type=Path,default=HERE/'upstream.zip')
    a=ap.parse_args()
    base=a.work.resolve()
    lts=a.lts or base/'lts'
    graph=json.loads((base/'closure.json').read_bytes())
    if build.graph_hash(graph)!=build.GRAPH_HASH:
        raise ValueError('unexpected source manifest')
    entries={'closure.json': (json.dumps(graph,ensure_ascii=False,sort_keys=True,indent=2)+'\n').encode(),
             'LICENSE':(HERE/'LICENSE').read_bytes()}
    for mod in graph['modules']:
        path='src/'+mod.replace('.','/')+'.lean'
        data=(base/path).read_bytes()
        if hashlib.sha1(b'blob '+str(len(data)).encode()+b'\0'+data).hexdigest()!=graph['modules'][mod]['sha']:
            raise ValueError('wrong original source '+path)
        entries[path]=data
    for label,digest in {**OTHER,**{x[0]:x[2] for x in sources.ITEMS}}.items():
        name='pinned-factors.'+label+'.lean'
        data=(lts/name).read_bytes()
        if hashlib.sha256(data).hexdigest()!=digest:
            raise ValueError('wrong original source '+name)
        entries['lts/'+name]=data
    with ZipFile(a.out,'w') as archive:
        for name,data in sorted(entries.items()):
            info=ZipInfo(name,(2026,12,12,18,0,0))
            info.create_system=3
            info.external_attr=0o100644<<16
            archive.writestr(info,data,compress_type=ZIP_DEFLATED,compresslevel=9)
    with ZipFile(a.out,'r') as z:
        if z.testzip() is not None:
            raise ValueError('archive error')
    print('entries',len(entries),'bytes',a.out.stat().st_size,'sha256',hashlib.sha256(a.out.read_bytes()).hexdigest())

if __name__=='__main__':
    main()
