#!/usr/bin/env python3
"""Pack the pinned 4.33.1 exports for offline nanoda verification."""
import argparse
import hashlib
import io
import json
import lzma
from pathlib import Path
from zipfile import ZipFile, ZipInfo, ZIP_STORED, ZIP_DEFLATED
import capsule
from compare_exports import TARGET, FC_FILE, sha, compare, ensure

HERE=Path(__file__).resolve().parent
PREFIX='Erdos137-kernel/'
FILE='proofs/'+TARGET+'.lean'
OBJECTS={'Compact433.ndjson':(922726921,capsule.OBJ),
         'Reference433.ndjson':(9776846,capsule.REF)}

def digest(stream,size):
    h=hashlib.sha256()
    total=0
    while chunk:=stream.read(1<<20):
        total+=len(chunk)
        ensure(total<=size,'oversized object')
        h.update(chunk)
    ensure(total==size,'wrong object size')
    return h.hexdigest()

def compress(source,cache):
    size,expected=OBJECTS[source.name]
    with source.open('rb') as f:
        ensure(digest(f,size)==expected,'different export '+source.name)
    print('Verified',source.name,expected,flush=True)
    if cache is None:
        data=io.BytesIO()
        with lzma.LZMAFile(data,'w',format=lzma.FORMAT_XZ,preset=6) as stream, source.open('rb') as f:
            for b in iter(lambda:f.read(1<<20),b''):
                stream.write(b)
        binary=data.getvalue()
    else:
        binary=(cache/(source.name+'.xz')).read_bytes()
    with lzma.LZMAFile(io.BytesIO(binary),'r') as f:
        ensure(digest(f,size)==expected,'compressed export mismatch')
    return binary

def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('work',type=Path,help='4.33.1 work directory used by verify.py and compare_exports.py')
    parser.add_argument('output',type=Path,help='a new .zip file')
    parser.add_argument('--xz-cache',type=Path,help='reuse the two .xz files, checking their decompressed contents')
    args=parser.parse_args()
    output=args.output.resolve()
    if output.suffix.lower()!='.zip' or output.exists():
        parser.error('choose a new .zip file')
    src=args.work.resolve()/'proof433'
    files={n:(HERE/n).read_bytes() for n in ['capsule.py','compare_exports.py','trace_compact.py','NOTICE','LICENSE',FILE]}
    files['README.md']=(HERE/'README.kernel.md').read_bytes()
    files['reference/137.lean.txt']=(src/'FormalConjectures/ErdosProblems/137.lean').read_bytes()
    ensure(sha(files[FILE])==capsule.SRC and (src/'Compact433.lean').read_bytes()==files[FILE],
           'different application')
    ensure(sha(files['reference/137.lean.txt'])==FC_FILE,'different reference')
    for key in ['IndependentCompact433.json','ReadbackCompact433.txt','TypeComparison.json']:
        value=(src/key).read_bytes().replace(b'\r\n',b'\n')
        # These are saved outputs. Never include unverified text in the archive.
        record=HERE/'evidence'/'433'/key
        published=record.read_bytes()
        if key=='IndependentCompact433.json':
            x,y=json.loads(value),json.loads(published)
            x['config']['num_threads']=y['config']['num_threads']
            ensure(x==y,'different proof object report')
        else:
            ensure(value==published,'different recorded output '+key)
        files[key]=published
    files['TermTrace.json']=(HERE/'evidence/433/TermTrace.json').read_bytes()
    ensure(sha(files['TermTrace.json'])=='c7f99206fc2f450f0f137c63857470096486df792e5ae9caed29d4bef4f70d8b','different term trace')
    report=json.loads(files['IndependentCompact433.json'])
    ensure(report['sha256']==capsule.OBJ and report['exit_code']==0 and
           report['summary']=='Checked 101717 declarations with no errors','different Rust result')
    ensure(compare(src/'Reference433.ndjson',src/'Compact433.ndjson')==
           json.loads(files['TypeComparison.json']),'type comparison mismatch')
    for name in OBJECTS:
        files[name+'.xz']=compress(src/name,args.xz_cache)
    files['CHECKSUMS.sha256']=''.join(sha(b)+'  '+k+'\n' for k,b in sorted(files.items())).encode()
    output.parent.mkdir(parents=True,exist_ok=True)
    with ZipFile(output,'x') as z:
        for name,b in sorted(files.items()):
            info=ZipInfo(PREFIX+name,(2026,12,13,7,0,0))
            info.create_system=3
            info.external_attr=0o100644<<16
            kind=ZIP_STORED if name.endswith('.xz') else ZIP_DEFLATED
            z.writestr(info,b,compress_type=kind,compresslevel=9)
    with ZipFile(output) as z:
        ensure(z.testzip() is None and set(z.namelist())=={PREFIX+k for k in files},'archive error')
        for k,b in files.items():
            ensure(z.read(PREFIX+k)==b,k)
    print('Verified',len(files),'entries,',output.stat().st_size,'bytes')
    with output.open('rb') as f:
        print('SHA-256',digest(f,output.stat().st_size))

if __name__=='__main__':
    main()
