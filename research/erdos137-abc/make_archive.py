#!/usr/bin/env python3
"""Create and re-open a portable release from verified source and evidence files."""
from pathlib import Path
import argparse
import json
import re
from zipfile import ZipFile, ZipInfo, ZIP_DEFLATED, ZIP_STORED
from verify import HERE, MODS, MOVING, CONSEQUENCES, EFFECTIVE, EXACT, sha
import compact, evidence, origin_records, check_steps
from compare_exports import ensure

DOCS=['review.md','RELATED.md','README.md','README.zh.md','README.kernel.md','PROOF.zh.md','PROOF.en.md','EFFECTIVE.zh.md','EFFECTIVE.en.md','FIVE.zh.md','FIVE.en.md','SQUARES.zh.md','SQUARES.en.md','CUBIC.zh.md','CUBIC.en.md','GAPS.zh.md','GAPS.en.md','NOTICE','LICENSE',
      '.gitattributes','upstream.zip','effective.zip','PR276861.lean.txt','PR277120.zip','oma_guard.lean.txt','threshold_examples.json']
SCRIPTS=['build_abc','capsule','check_children','check_proposal','check_steps','compact','compare_exports','controls','evidence',
         'effective_inputs','extract_abc','independent','other','pack_sources','port433','sources','statement_check','verify',
         'threshold_examples','prime_weights','origin_records','one_scale','check_scale','cubic_app','pair_app','compare_closures','trace_compact','make_capsule','audit_table','make_archive']
MORE=['Compare433','Effective433','EffectiveSet433','ExplicitThreshold433','SixRatio137','Five137','Five433','Platform433','Audit433','AuditPlus433','Verbatim433','Replay433','Replay137',
      'ReplayOther','Routes','ExplicitRoutes','SquareList137','SquareTarget137','SquareTarget433','Origins137','OneScale433','OneScale137','ScaleEnd137',
      'CubicLow137','CubicHigh137','CubicList137','Cubic433','Cubic137',
      'PairGap137','PairCount137','PairBound137','PairLow137','PairHigh137','PairList137','Pair433','Pair137']
ROOT='Erdos137-verification/'
PDF_HASH='dcce03b8f8356f2adf0df0b1516fb0f734c854f05abf66b65854d4e7a9c70f4a'
APP='proofs/'+compact.PID+'.lean'

def names():
    files=DOCS+[k+'.py' for k in SCRIPTS]+[k+'.lean' for k in MODS+MOVING+CONSEQUENCES+EFFECTIVE+EXACT+MORE]+[APP]+check_steps.FILES
    ensure(len(set(files))==len(files),'repeat in file list')
    return files

def receipt_paths():
    keys=['evidence/compact-lint.json','evidence/checks.md','evidence/433/NameSets.json','evidence/steps/LocalChecks.json',
          'evidence/steps/Submission.json']
    for formal in [True,False]:
        base='evidence/'+('433/' if formal else '434/')
        paths=['ABC-build.json','AbcAudit.log','receipt.json','threshold.json','consequences.json','effective.json','exact.json','five.json','FiveRoutes.log','EffectiveAudit.log','Axioms.json','Routes.log','ExplicitRoutes.log','Summary.json']
        if formal:
            paths+=['TermTrace.json','controls.json','TypeComparison.json','PellBridge433.json','LocalTypeCheck.json',
                    'LinkR1.json','LinkR2.json','LinkR3.json']
        for name in evidence.selected(formal):
            paths+=['Replay'+name+'.log','Other'+name+'.log','Nanoda'+name+'.log',
                    'Readback'+name+'.txt','Independent'+name+'.json']
        paths+=origin_records.report_names(formal)+['Origins.json']
        keys+=[base+p for p in paths]
    keys+=['evidence/steps/'+n for n in check_steps.log_names()+['Summary.json']]
    keys+=['evidence/steps/'+prefix+k+ext for k in check_steps.LABEL.values()
           for prefix,ext in [('Other','.log'),('Independent','.json'),('Nanoda','.log'),('Readback','.txt')]]
    return keys

def submission(files, lint):
    data=json.loads(files['evidence/steps/Submission.json'])
    r=data['reduction']
    a=data['arithmetic']
    local=a['local']
    red, arith, bound=check_steps.SUB
    ensure(r['file']==red and a['path']==local['file']==arith and local['prerequisite']==red,
           'submission paths')
    ensure(sha(files[red])==r['sha256'] and sha(files[arith])==a['sha256'],'submitted bytes')
    ensure(r['url'].endswith('/pull/280161') and r['mergedAt'] and
           a['url'].endswith('/pull/293620') and a['check']['head']==a['tip'] and
           not a['draft'] and a['number']==293620, 'submission identifiers')
    ensure(all(v['check']['conclusion']=='success' for v in (a,r)) and
           local['ok'] and local['verdict']=='accepted' and not local['errors'],
           'unexpected submission record')
    ensure([t['file'] for t in data['localLint']]==[bound,APP] and
           all(not t['ok'] and t['errors']==lint['errors'] and sha(files[t['file']])==t['sha256']
               for t in data['localLint']), 'unexpected lint record')

def relative_links(files):
    for name,b in files.items():
        if not name.endswith('.md'):
            continue
        for url in re.findall(r'\]\(([^ )]+)\)',b.decode()):
            if url.startswith('https://'):
                continue
            key=(Path(name).parent/url.partition('#')[0]).as_posix()
            ensure(key in files,name+' has a dangling link to '+key)

def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('output',type=Path)
    parser.add_argument('--pdf',type=Path,default=HERE/'Erdos137.pdf')
    a=parser.parse_args()
    target=a.output.resolve()
    if target.suffix.lower()!='.zip' or target==HERE/'upstream.zip':
        parser.error('choose a separate .zip file')
    graph=evidence.verify_inputs()
    import audit_table
    evidence.cross_checks(HERE/'evidence',required=True)
    evidence.step_records(HERE/'evidence')
    ensure((HERE/'evidence/checks.md').read_bytes()==audit_table.render(HERE/'evidence'),'inconsistent index')
    for version in ['433','434']:
        dest=HERE/'evidence'/version
        report=evidence.record_checks(dest,version=='433',graph)
        square=origin_records.check_squares(dest,version=='433',graph)
        ensure(square==json.loads((dest/'square'/'Summary.json').read_bytes()),'square family receipts')
        origins=origin_records.origin_report(dest,version=='433',graph,True)
        ensure(origins==json.loads((dest/'Origins.json').read_bytes()),'different origin counts')
        ensure(report==json.loads((dest/'Summary.json').read_bytes()),version+' summary mismatch')
    files={key:(HERE/key).read_bytes() for key in names()+receipt_paths()}
    files['Erdos137.pdf']=a.pdf.read_bytes()
    ensure(sha(files['Erdos137.pdf'])==PDF_HASH,'unexpected document')
    lint=json.loads(files['evidence/compact-lint.json'])
    ensure(lint['file']==APP and not lint['ok'] and lint['errors']==[
        "only Mathlib imports may follow the first import: 'import OAI.NumberTheory.ABC.Main'"],
        'different site status')
    submission(files,lint)
    for name,b in files.items():
        if name.endswith(('.pdf','.zip')):
            continue
        ensure(evidence.portable(b)==b,'unexpected text encoding '+name)
        ensure(not re.search(rb'(?i)(?:\.oma-tools[\\/]|[?&]lease=|token\s*=\s*[\w-]{22,})',b),
               'unexpected local data in '+name)
        if name.endswith('.py'):
            compile(b,name,'exec')
    relative_links(files)
    files['CHECKSUMS.sha256']=''.join(sha(b)+'  '+key+'\n' for key,b in sorted(files.items())).encode()
    target.parent.mkdir(parents=True,exist_ok=True)
    with ZipFile(target,'w') as z:
        for name,b in sorted(files.items()):
            entry=ZipInfo(ROOT+name,(2026,12,13,8,0,0))
            entry.create_system=3
            entry.external_attr=0o100644<<16
            compression=ZIP_STORED if name.endswith(('.zip','.pdf')) else ZIP_DEFLATED
            z.writestr(entry,b,compress_type=compression,compresslevel=9)
    with ZipFile(target) as z:
        ensure(z.testzip() is None,'zip error')
        ensure(set(z.namelist())==set(ROOT+n for n in files),'unexpected archive contents')
        for k,b in files.items():
            ensure(z.read(ROOT+k)==b,k)
    print('Verified',len(files),'entries,',target.stat().st_size,'bytes')
    print('SHA-256',evidence.file_sha(target))

if __name__=='__main__':
    main()
