#!/usr/bin/env python3
"""Collect or inspect the verification records. Inspection does not replay proofs."""
import argparse
import hashlib
import json
from pathlib import Path
import re
import zipfile
import verify, compact, build_abc, port433, sources, other, independent
import compare_exports as exported
import trace_compact, origin_records
import check_proposal as proposal
import check_children as children
import effective_inputs as eff
import statement_check
from verify import HERE,sha,put
from compare_exports import ensure

SMALL=['E137Proof.Elementary.many','E137Proof.Elementary.many_high']
OFFICIAL={'FormalConjectures.ErdosProblems.137':exported.FC_FILE,
          'FormalConjectures.Wikipedia.ABC':'e05d9ee80f0e05233958028176323b94341eececc0defd9449b8ddeb11dbca88'}
ABC_ROOTS=['OAI.NumberTheory.ABC.abc.variants.lt_constant_mul','OAI.NumberTheory.ABC.abc']
SOURCES={'OMAReductions.'+compact.R2.split('.',1)[1]:'R2',
         'OMAReductions.'+compact.R2.split('.',1)[1]+'_H2_R1':'R2.H2.R1',
         'FormalR2H1':'R2.H1','FormalR1':'R1','FormalR3':'R3'}
ABC_HASH='ee568d6d7b57256edf5a1a71d490d121472bffcb2700de80886f07a2ae2c8c82'
PROOF_HASH='084a03259e51231ed207e432d01e59c4482d406ca629962c8f0113913e15ab66'

def json_data(obj):
    return (json.dumps(obj,indent=2,ensure_ascii=False)+'\n').encode()

def file_sha(path):
    with path.open('rb') as f:
        h=hashlib.sha256()
        for chunk in iter(lambda:f.read(262144),b''):
            h.update(chunk)
        return h.hexdigest()

def portable(b):
    text=b.decode('utf-8').replace('\r\n','\n')
    ensure(not re.search(r'(?i)(?:[A-Z]:[\\/]Users[\\/]|(?<![\w.])/home/\w+/|[?&]lease=|github_pat_[A-Za-z0-9_]{16}|gh[pousr]_[A-Za-z0-9]{20})',
                         text),'unexpected local metadata')
    return text.encode()

def selected(formal):
    return (['Compact433','AuditPlus433','Verbatim433','Suite137'] if formal else
            ['CompactNative','Suite137'])+['Threshold137','Consequences137','EffectiveSet433' if formal else 'ExplicitFrontier137',
                'ExplicitThreshold433' if formal else 'ExplicitRam137','Five433' if formal else 'Five137']

def compact_info(formal):
    return ('Compact433','OMA.solution') if formal else ('CompactNative',compact.PID)

def root_names(name,formal):
    if formal:
        import check_steps
        if name in check_steps.ROOTS:return [check_steps.ROOTS[name]]
    if name.startswith('Compact'):
        return [compact_info(formal)[1],*SMALL]
    return verify.audit_names((HERE/(name+'.lean')).read_text(encoding='utf-8'))

def expected_files(formal):
    names=verify.MODS+verify.MOVING+verify.CONSEQUENCES+verify.EFFECTIVE+verify.EXACT+verify.FIVE
    if formal:
        names+=['Compare433','Platform433','Audit433','AuditPlus433','Verbatim433','Effective433','EffectiveSet433','ExplicitThreshold433','Five433']
    out={n:(HERE/(n+'.lean')).read_bytes() for n in names}
    name,root=compact_info(formal)
    out[name]=compact.make(not formal).encode()
    data=['import '+name]+['#print axioms '+n for n in [root,*SMALL]]
    out['Audit'+name]=('\n'.join(data)+'\n').encode()
    if formal:
        with zipfile.ZipFile(HERE/'upstream.zip') as z:
            for mod,ref in SOURCES.items():
                out[mod]=z.read('lts/pinned-factors.'+ref+'.lean')
    return out

def verify_inputs():
    ensure(file_sha(HERE/'upstream.zip')==ABC_HASH,'upstream archive changed')
    ensure((HERE/'proofs'/(compact.PID+'.lean')).read_bytes()==compact.make().encode(),'compact source')
    ensure(sha(compact.make().encode())==PROOF_HASH,'wrong compact source digest')
    import one_scale,cubic_app,pair_app
    for flag,name in [(True,'OneScale433'),(False,'OneScale137')]:
        ensure(one_scale.make(flag).encode()==(HERE/(name+'.lean')).read_bytes(),'one-scale generation')
        extra='Cubic433' if flag else 'Cubic137'
        ensure(cubic_app.make(flag).encode()==(HERE/(extra+'.lean')).read_bytes(),'cubic generation')
        extra='Pair433' if flag else 'Pair137'
        ensure(pair_app.make(flag).encode()==(HERE/(extra+'.lean')).read_bytes(),'gap generation')
    graph={}
    with zipfile.ZipFile(HERE/'upstream.zip') as z:
        ensure(z.testzip() is None,'upstream archive error')
        g=json.loads(z.read('closure.json'))
        ensure(build_abc.graph_hash(g)==build_abc.GRAPH_HASH and len(g['modules'])==507,'source graph')
        for n,row in g['modules'].items():
            b=z.read('src/'+n.replace('.','/')+'.lean')
            h=hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()
            ensure(h==row['sha'] and len(b)==row['size'],n)
            out=port433.convert(n,b.decode('utf-8')).encode('utf-8')
            graph[n]=(h,sha(out))
        for label,folder,digest,local in sources.ITEMS:
            raw=z.read('lts/pinned-factors.'+label+'.lean')
            ensure(sha(raw)==digest and (HERE/(local+'.lean')).read_bytes()==sources.render(label,raw).encode(),label)
        for label,digest in verify.OTHER.items():
            ensure(sha(z.read('lts/pinned-factors.'+label+'.lean'))==digest,label)
    ensure(len(children.unpack())==6,'verify PR 277120')
    ensure(sha((HERE/'PR276861.lean.txt').read_bytes())==proposal.DIGEST,'proposal changed')
    ensure(file_sha(HERE/'oma_guard.lean.txt')==statement_check.GUARD_SHA,'different local statement check')
    effective,common,extra=eff.supplement(g)
    for n,b in extra.items():
        out=port433.convert(n,b.decode('utf-8')).encode('utf-8')
        graph[n]=(effective['modules'][n]['sha'],sha(out))
    ensure(len(graph)==585 and len(common)==491 and len(extra)==78,'union of graphs')
    print('Source integrity OK for both versions,',len(graph),'distinct ABC modules')
    return graph

def gather(base,formal,dest):
    src=base/('proof433' if formal else 'proof434')
    abc=base/('port433' if formal else 'oleans')
    dest.mkdir(parents=True,exist_ok=True)
    for filename in ('receipt.json','threshold.json','consequences.json','effective.json','exact.json','five.json','Routes.log','ExplicitRoutes.log','FiveRoutes.log'):
        put(dest/filename,portable((src/filename).read_bytes()))
    for mod in origin_records.module_names(formal)[:2]:
        file='Origins'+mod+'.log'
        put(dest/file,portable((src/file).read_bytes()))
    put(dest/'AbcAudit.log',portable((abc/'AbcAudit.log').read_bytes()))
    put(dest/'EffectiveAudit.log',portable((abc/'EffectiveAudit.log').read_bytes()))
    events={}
    for journal,total in [('events.jsonl',507),('effective-events.jsonl',78)]:
        group={}
        for line in (abc/journal).read_text(encoding='utf-8').splitlines():
            e=json.loads(line)
            group[e['name']]={k:e[k] for k in ['sha','rc','elapsed']}
        ensure(len(group)==total and not set(events)&set(group),'different module groups')
        events.update(group)
    put(dest/'ABC-build.json',json_data(dict(sorted(events.items()))))
    reports={}
    for entry in (json.loads((src/'receipt.json').read_bytes())['modules']+
                  json.loads((src/'threshold.json').read_bytes())['modules']+
                  json.loads((src/'consequences.json').read_bytes())['modules']+
                  json.loads((src/'effective.json').read_bytes())['modules']+
                  json.loads((src/'exact.json').read_bytes())['modules']+
                  json.loads((src/'five.json').read_bytes())['modules']):
        mod=entry['module']
        file=src/(mod.replace('.','/')+'.lean')
        ensure(file_sha(file)==entry['sha256'],'compiled source no longer matches record '+mod)
        if not entry.get('axioms_checked'):
            continue
        log=(src/(mod+'.log')).read_text(encoding='utf-8')
        verify.check_axioms(entry['axioms_checked'],log)
        reports[mod]=[line for line in log.splitlines() if ' depends on axioms: ' in line]
    put(dest/'Axioms.json',portable(json_data(reports)))
    for n in selected(formal):
        for label,ext in [('Replay','.log'),('Other','.log'),('Nanoda','.log'),('Readback','.txt'),('Independent','.json')]:
            f=label+n+ext
            put(dest/f,portable((src/f).read_bytes()))
        obj=json.loads((src/('Independent'+n+'.json')).read_bytes())
        ensure(file_sha(src/(n+'.ndjson'))==obj['sha256'],'changed object '+n)
    if formal:
        trace=trace_compact.trace(src/'Compact433.ndjson')
        put(dest/'TermTrace.json',json_data(trace))
        for f in ['controls.json','TypeComparison.json','PellBridge433.json','LocalTypeCheck.json',
                  'LinkR1.json','LinkR2.json','LinkR3.json']:
            put(dest/f,portable((src/f).read_bytes()))
        ensure(file_sha(src/'Reference433.ndjson')==json.loads((src/'TypeComparison.json').read_bytes())
               ['reference_with_placeholder']['sha256'],'changed original export')
    print('Copied records for',src.name)

def checker_rows(dest,formal,registered,labels=None):
    def log(filename):
        return (dest/filename).read_text(encoding='utf-8').strip()
    def data(filename):
        return json.loads((dest/filename).read_bytes())
    tool=port433.OLDLEAN if formal else build_abc.COMPILER
    summary=[]
    for n in registered:
        roots=root_names(n,formal)
        ensure(roots and len(roots)==len(set(roots)),'empty or duplicate roots')
        k=labels[n] if labels else n
        replay=log('Replay'+k+'.log')
        alt=log('Other'+k+'.log')
        counts=[]
        for report in (replay,alt):
            ensure('fresh closure replay OK' in report and re.findall(
                r'^replayed (.+)$',report,re.M)==roots,'replay '+n)
            ensure(sorted(re.findall(r'^axiom (.+)$',report,re.M))==sorted(independent.ALLOWED),
                   'axioms '+n)
            counts.append(int(re.search(r'(\d+) declarations in the proof closure',report)[1]))
        ensure(counts[0]==counts[1],'different closures')
        additions=int(re.search(r'Lean4Lean checked (\d+) declarations',alt)[1])
        nr=data('Independent'+k+'.json')
        config=nr['config']
        ok=log('Nanoda'+k+'.log')
        ensure(nr['meta']['lean']['githash']==tool and nr['nanoda']==independent.NANO and
               nr['lean4export']==(independent.EXP33 if formal else independent.EXP34) and
               nr['exit_code']==0 and ok==nr['summary'] and
               config['permitted_axioms']==independent.ALLOWED and
               config['unpermitted_axiom_hard_error'] and config['pp_declars']==roots and
               set(nr['proofs'])==set(roots) and sorted(nr['axioms'])==sorted(independent.ALLOWED),
               'independent checker settings '+n)
        cnt=int(re.fullmatch(r'Checked ([1-9]\d*) declarations with no errors',ok)[1])
        readback=log('Readback'+k+'.txt')
        for axiom in independent.ALLOWED:
            ensure('axiom '+axiom in readback,'missing '+axiom)
        for decl in roots:
            ensure('theorem '+decl in readback and set(nr['proofs'][decl])=={'type','value'},
                   'missing readback or proof body '+decl)
        summary.append(dict(module=n,roots=len(roots),lean_closure=counts[0],
                            lean4lean_additions=additions,nanoda=cnt,export_sha256=nr['sha256']))
    return summary

def step_records(dest,work=None):
    """Reconcile the root of each step across the three local checkers."""
    import check_steps
    path=dest/'steps'
    steps=check_steps.inspect(path)['results']
    if work:
        build=work.resolve()/'proof433'
        for mod,s in check_steps.sources().items():
            src=build/(mod.replace('.','/')+'.lean')
            ensure(src.read_bytes()==s and src.with_suffix('.olean').is_file(),'step source '+mod)
        for mod,key in check_steps.LABEL.items():
            for prefix,ext in [('Other','.log'),('Independent','.json'),('Nanoda','.log'),('Readback','.txt')]:
                put(path/(prefix+key+ext),portable((build/(prefix+mod+ext)).read_bytes()))
            data=json.loads((path/('Independent'+key+'.json')).read_bytes())
            ensure(data['sha256']==file_sha(build/(mod+'.ndjson')),'step export '+mod)
    rows=checker_rows(path,True,list(check_steps.ROOTS),check_steps.LABEL)
    for row in rows:
        key=check_steps.LABEL[row['module']]
        ensure(row['lean_closure']==steps[key]['reachable'] and row['roots']==1,'step closure '+key)
    file=path/'Summary.json'
    if work:put(file,json_data(rows))
    ensure(rows==json.loads(file.read_bytes()),'different step summary')
    return rows

def record_checks(dest,formal,graph):
    def log(filename):
        return (dest/filename).read_text(encoding='utf-8').strip()
    def data(filename):
        return json.loads((dest/filename).read_bytes())
    rec=data('receipt.json')
    tool=port433.OLDLEAN if formal else build_abc.COMPILER
    ml=port433.OLDMATHLIB if formal else build_abc.MATHLIB
    ensure(tool in rec['lean'] and rec['mathlib']==ml and rec['formal']==(verify.FORMAL if formal else None)
           and rec['source_graph']==build_abc.GRAPH_HASH and rec['abc']==build_abc.REV
           and rec['expected_axioms']==verify.AX and rec['replay'], 'unexpected build info')
    name,root=compact_info(formal)
    inputs=expected_files(formal)
    more=data('threshold.json')
    ensure(more['core_sha256']==file_sha(dest/'receipt.json') and more['replay'] and
           [x['module'] for x in more['modules']]==verify.MOVING,'threshold verification')
    cons=data('consequences.json')
    ensure(cons['core_sha256']==file_sha(dest/'receipt.json') and cons['replay'] and
           [x['module'] for x in cons['modules']]==verify.CONSEQUENCES,'consequences verification')
    extra=data('effective.json')
    ensure(extra['core_sha256']==file_sha(dest/'receipt.json') and extra['replay'] and
           [x['module'] for x in extra['modules']]==verify.EFFECTIVE+(['Effective433','EffectiveSet433'] if formal else []),
           'effective verification')
    exact=data('exact.json')
    ensure(exact['core_sha256']==file_sha(dest/'receipt.json') and exact['replay'] and
           exact['effective_sha256']==file_sha(dest/'effective.json') and
           exact['threshold_sha256']==file_sha(dest/'threshold.json') and
           [x['module'] for x in exact['modules']]==verify.EXACT+(['ExplicitThreshold433'] if formal else []),
           'explicit minimum verification')
    five=data('five.json')
    ensure(five['core_sha256']==file_sha(dest/'receipt.json') and five['replay'] and
           [x['module'] for x in five['modules']]==verify.FIVE+(['Five433'] if formal else []),
           'quartic verification')
    modules=rec['modules']+more['modules']+cons['modules']+extra['modules']+exact['modules']+five['modules']
    rows={r['module']:r for r in modules}
    ensure(len(rows)==len(modules) and set(rows)==set(inputs).union(OFFICIAL if formal else []),
           'module list')
    ensure(rec['short_file_sha256']==sha(inputs[name]),'compact digest')
    if formal:
        for k,d in OFFICIAL.items():
            ensure(rows[k]['sha256']==d and rows[k]['types_only'],k)
    ax=data('Axioms.json')
    for mod,b in inputs.items():
        ensure(sha(b)==rows[mod]['sha256'],mod)
        expected=verify.audit_names(b.decode('utf-8'))
        ensure(expected==rows[mod]['axioms_checked'],'wrong selection '+mod)
        if expected:
            verify.check_axioms(expected,'\n'.join(ax[mod]))
    events=data('ABC-build.json')
    ensure(set(events)==set(graph),'incomplete ABC build')
    for k,entry in events.items():
        ensure(entry['rc']==0 and entry['sha']==graph[k][int(formal)],k)
    verify.check_axioms(ABC_ROOTS,log('AbcAudit.log'))
    verify.check_axioms(eff.THEOREMS,log('EffectiveAudit.log'))
    routes=log('Routes.log')
    ensure(routes.count('root ')==5 and routes.count('uses OAI.NumberTheory.ABC.abc')==4
           and routes.count('excludes sorryAx')==5 and routes.endswith('route audit OK'),
           'route audit')
    short=log('FiveRoutes.log')
    ensure(short.count('root ')==1 and 'uses OAI.NumberTheory.ABC.abc' in short
           and 'uses E137Proof.Quartic.identity' in short and 'uses E137Proof.Quartic.gcd_bound' in short
           and 'excludes sorryAx' in short and 'excludes E137Proof.Elementary.Sextic.lower' in short
           and 'excludes H1Finish.polynomial' in short and 'uses E137Proof.Quartic.primorial_six' in short
           and 'excludes E137Proof.Elementary.low' in short and short.endswith('quartic route audit OK'),
           'quartic dependency audit')
    detail=log('ExplicitRoutes.log')
    ensure(detail.count('root ')==6 and detail.count('uses OAI.NumberTheory.ABC.Effective.log_radical_bound')==5
           and detail.count('excludes sorryAx')==6 and detail.count('excludes OAI.NumberTheory.ABC.abc')==6
           and detail.endswith('explicit route audit OK'),'explicit dependency audit')
    origin_records.origin_report(dest,formal,graph,False)
    summary=checker_rows(dest,formal,selected(formal))
    if formal:
        trace=data('TermTrace.json')
        ensure(file_sha(dest/'TermTrace.json')=='c7f99206fc2f450f0f137c63857470096486df792e5ae9caed29d4bef4f70d8b' and
               trace['object_sha256']==trace_compact.OBJ and
               {k:r['term'] for k,r in trace['applications'].items()}==trace_compact.PLAN and
               trace['abc_theorem']['kind']=='thm' and len(trace['selected_paths'])==8,
               'compact proof terms')
        ref=data('TypeComparison.json')
        obj=data('IndependentCompact433.json')
        ensure(ref['proved']['sha256']==obj['sha256'] and ref['proved']['root']=='OMA.solution'
               and ref['reference_with_placeholder']['root']==compact.PID and ref['equal_de_bruijn_types']
               and ref['shared_sha256']==exported.COMMON_HASH and ref['formal_source_sha256']==exported.FC_FILE,
               'reference comparison')
        ctl=data('controls.json')
        for k in ('upstream_lean','upstream_lean4lean'):
            ensure(ctl[k]['exit_code']!=0 and 'unexpected axiom sorryAx' in ctl[k]['diagnostic'],k)
        rust=ctl['nanoda_without_propext']
        ensure(rust['exit_code']!=0 and rust['export_sha256']==obj['sha256']
               and 'unpermitted axiom "propext"' in rust['diagnostic'],'axiom control')
        guard=data('LocalTypeCheck.json')
        ensure(guard['kind']=='local type comparison only' and guard['target']==compact.PID
               and guard['application_sha256']==PROOF_HASH and guard['guard_sha256']==statement_check.GUARD_SHA
               and guard['negative']['exit_code']!=0 and guard['positive']['exit_code']==0
               and guard['positive']['diagnostic']=='OMA guard: ok'
               and guard['positive']['theorem']=='OMA.solution','local statement checks')
        link=data('PellBridge433.json')
        ensure(link['normalized_sha256']==proposal.DIGEST and link['proposition']==proposal.NAME
               and link['type_checked_by_rfl'] and link['bridge']==proposal.BRIDGE
               and link['expected_axioms']==verify.AX,'proposal check')
        for label,proof in children.ROUTES:
            idx=label[:2]
            ref=data('Link'+idx+'.json')
            expected=children.bridge(label,proof)
            digest=(sources.ITEMS[0][2] if idx=='R2' else verify.OTHER[idx])
            ensure(ref['commit']==children.REV and ref['archive_sha256']==children.ARCHIVE and
                   ref['parent_sha256']==digest and all(ref[k]==v for k,v in expected.items()),
                   'proposed H2 '+idx)
            verify.check_axioms(verify.audit_names(expected['source']),'\n'.join(ref['axiom_report']))
    return summary

def cross_checks(dest,required=False):
    """Compare saved name inventories and local checker fields against the checked sources."""
    import compare_closures as cmp,check_steps as st
    ns=dest/'433/NameSets.json'
    if required or ns.is_file():
        report=json.loads(ns.read_bytes())
        ensure(report['lean']==port433.OLDLEAN and report['abc']==build_abc.REV and
               report['query_sha256']==sha(cmp.inspector()),'name inspector inputs')
        groups=report['groups']
        diff=report['differences']
        full=groups['full_abc']
        reduced=groups['square_list']
        ensure(full['names']==12846 and full['contributing_modules']==477 and
               full['names_sha256']=='c051e7f25b278489887cb277d5cfc1f738590f5c611ff761d29c973b9403ef6a',
               'general ABC inventory')
        ensure(reduced['names']==12833 and reduced['contributing_modules']==474 and
               reduced['names_sha256']=='a0e7b54726760db21c6652eabcfa2690f6b13cb2d994ff0587d9c66810c0f832',
               'restricted inventory')
        ensure(groups['compact_application']==full and not any(diff['compact_application'].values()),
               'general ABC comparison')
        for k in ['small_list','square_application','square_list','linked_application',
                  'one_scale_application','cubic_application','pair_application']:
            ensure(groups[k]==reduced and diff[k]==diff['square_list'],'list inventory '+k)
            d=diff[k]
            ensure(not d['only_in_this_proof'] and len(d['only_in_full_abc'])==13
                   and cmp.ABC in [e['name'] for e in d['only_in_full_abc']]
                   and [v['name'] for v in d['same_name_different_module']]==
                       ['OAI.NumberTheory.ABC.Witt.Jet.congr_simp'],'name comparison '+k)
    local=dest/'steps/LocalChecks.json'
    if required or local.is_file():
        d=json.loads(local.read_bytes())
        ensure(d['tool_git_blobs']['lint.py']=='eb668c302dfb3e2f68fd1913f303c6e759f6bbd5','unexpected lint')
        for index,(tag,f) in enumerate(zip(['Reduction','Arithmetic','Pilot','Root'],
                                            [*st.SUB,'proofs/'+compact.PID+'.lean'])):
            v=d['results'][tag]
            ok=index<2
            ensure(v['file']==f and v['sha256']==file_sha(HERE/f) and v['ok']==ok
                   and v['guard_ok']==ok and v['verdict']==('accepted' if ok else 'rejected'),
                   'local status '+tag)
            if ok:
                ensure(v['axioms']==["'"+[st.NS+'.main','OMA.solution'][index]+
                                     "' depends on axioms: "+verify.AX] and not v['errors'],'local audit '+tag)
            else:
                ensure(v['errors']==["only Mathlib imports may follow the first import: 'import OAI.NumberTheory.ABC.Main'"],
                       'different local rejection '+tag)

def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--build433',type=Path,help='collect results from a completed 4.33.1 audit')
    p.add_argument('--build434',type=Path,help='collect results from a completed 4.34.1 audit')
    p.add_argument('--isolated433',type=Path,help='separate directory with the 504-module 4.33.1 build')
    p.add_argument('--isolated434',type=Path,help='separate directory with the 504-module 4.34.1 build')
    p.add_argument('--steps433',type=Path,help='4.33.1 build with all four step kernel checks')
    p.add_argument('--dest',type=Path,default=HERE/'evidence')
    p.add_argument('--inputs-only',action='store_true')
    p.add_argument('--version',choices=['433','434','both'],default='both')
    a=p.parse_args()
    graph=verify_inputs()
    if a.inputs_only:
        return
    cross_checks(a.dest,required=a.dest.resolve()==(HERE/'evidence').resolve())
    for ver,base in [('433',a.build433),('434',a.build434)]:
        if a.version not in (ver,'both'):
            continue
        formal=ver=='433'
        dest=a.dest/ver
        if base:
            gather(base.resolve(),formal,dest)
        summary=record_checks(dest,formal,graph)
        if base:
            put(dest/'Summary.json',json_data(summary))
        else:
            ensure(json.loads((dest/'Summary.json').read_bytes())==summary,'summary mismatch')
        isolated=a.isolated433 if formal else a.isolated434
        if isolated:
            origin_records.collect_squares(isolated.resolve(),dest,formal)
        if isolated or (dest/'square').is_dir():
            sr=origin_records.check_squares(dest,formal,graph)
            origins=origin_records.origin_report(dest,formal,graph,True)
            if isolated:
                put(dest/'square'/'Summary.json',json_data(sr))
                put(dest/'Origins.json',json_data(origins))
            else:
                ensure(json.loads((dest/'square'/'Summary.json').read_bytes())==sr and
                       json.loads((dest/'Origins.json').read_bytes())==origins,'separate record mismatch')
            summary.extend(sr)
        for row in summary:
            print(ver,row['module'],row['roots'],'roots,',row['lean_closure'],'Lean declarations,',
                  row['lean4lean_additions'],'Lean4Lean additions,',row['nanoda'],'nanoda declarations')
    if (a.dest/'steps/steps.json').is_file() and a.version in ('433','both'):
        import check_steps
        keys=check_steps.inspect(a.dest/'steps')['results']
        print('4.33.1 step replays verified against source and inspector',list(keys))
        if a.steps433 or (a.dest/'steps'/'Summary.json').is_file():
            for row in step_records(a.dest,a.steps433):
                print('433 step',check_steps.LABEL[row['module']],row['lean_closure'],
                      'in closure,',row['lean4lean_additions'],'Lean4Lean,',row['nanoda'],'nanoda')
    print('Stored evidence agrees with the inputs. This command did not rerun the provers.')

if __name__=='__main__':
    main()
