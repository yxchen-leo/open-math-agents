#!/usr/bin/env python3
"""Validate the origin maps and the separate build without the three final modules."""
import json
import re
from zipfile import ZipFile
import build_abc as build,port433,verify,compact,one_scale,cubic_app,pair_app
from verify import HERE,sha,put
from compare_exports import ensure

SQUARE_AUDIT=['OAI.NumberTheory.ABC.finite_obstruction','OAI.NumberTheory.ABC.Rational.assemble']

def json_data(x):
    return (json.dumps(x,indent=2,ensure_ascii=False)+'\n').encode()

def square_pin():
    with ZipFile(HERE/'upstream.zip') as archive:
        return build.square_graph(json.loads(archive.read('closure.json')))

def module_names(formal):
    return (['Compact433','ExplicitThreshold433','SquareTarget433','OneScale433','Cubic433','Pair433'] if formal else
            ['CompactNative','ExplicitRam137','SquareTarget137','OneScale137','Cubic137','Pair137'])

def report_names(formal):
    files=['receipt.json','Axioms.json','SquareAudit.log','ABC-build.json','Summary.json','scale.json','cubic.json','pair.json']
    for target in module_names(formal)[2:]:
        files+=['Replay'+target+'.log','Other'+target+'.log','Nanoda'+target+'.log',
                'Independent'+target+'.json','Readback'+target+'.txt']
    return ['Origins'+n+'.log' for n in module_names(formal)]+['square/'+s for s in files]

def origin_report(dest,formal,graph,with_square):
    rows=[]
    abc='OAI.NumberTheory.ABC.'
    complete=set(graph)
    isolated=set(square_pin()['modules'])
    with ZipFile(HERE/'upstream.zip') as archive:
        original=set(json.loads(archive.read('closure.json'))['modules'])
    for i,n in enumerate(module_names(formal)):
        if i==2 and not with_square:break
        log=(dest/('Origins'+n+'.log')).read_text(encoding='utf-8').strip()
        ensure(log.endswith('dependency audit OK'),'dependency audit '+n)
        lines=log.splitlines()
        root=(('OMA.solution' if formal else compact.PID) if i==0 else
              ('OMA.solution' if formal else 'E137Proof.Explicit.short_solution') if i==1 else
              'E137Proof.Squares.solution' if i==2 else 'OMA.solution')
        ensure(lines[0]=='root '+root,'unexpected root '+n)
        sources={name:int(k) for name,k in re.findall(r'^source (\S+) (\d+)$',log,re.M)}
        ensure(set(sources)==[original,complete,isolated][min(i,2)] and len(sources)==log.count('\nsource '),
               'unexpected module list '+n)
        groups=[('reachable declarations',int(lines[1].split()[-1])),('OAI imports',len(sources)),
                ('OAI contributing modules',sum(k>0 for k in sources.values())),
                ('OAI reachable declarations',sum(sources.values()))]
        for j,(key,m) in enumerate(groups):
            ensure(lines[j+1]==key+' '+str(m) and m>0,'bad count '+n)
        group=min(i,2)
        expected=[['abc','abc.variants.lt_constant_mul','Rational.forbidden','Rational.reduction',
                   'Rational.assemble','finite_obstruction'],
                  ['Effective.log_radical_bound','Effective.one_target','Effective.Line.nonvanishing'],
                  ['Rational.assemble','finite_obstruction']][group]
        avoid=[['Effective.log_radical_bound'],
               ['abc','abc.variants.lt_constant_mul','Rational.forbidden','Rational.reduction',
                'Rational.assemble','finite_obstruction'],
               ['abc','abc.variants.lt_constant_mul','Rational.forbidden','Rational.reduction',
                'Effective.log_radical_bound','Conjecture','Rational.of_forbidden']][group]
        for k in expected: ensure('uses '+abc+k in lines,'missing expected dependence '+k)
        for k in avoid+['Effective.effective_abc']:ensure('excludes '+abc+k in lines,'missing exclusion '+k)
        ensure('excludes sorryAx' in lines and 'excludes ABC.abc' in lines,'placeholder checks')
        if i==2:
            ensure('uses E137Proof.Squares.square_list' in lines and
                   'excludes E137Proof.FiniteABC' in lines,'wrong square family')
        if i==3:
            ensure('uses E137Proof.OneScale.one_power' in lines and
                   'uses E137Proof.Explicit.sextic_at' in lines and
                   'uses E137Proof.Elementary.low' in lines and
                   'excludes E137Proof.FiniteABC' in lines and
                   'excludes H1Finish.polynomial' in lines,'unexpected one-scale dependencies')
        if i==4:
            for k in ['cubic_list','of_list','quotient_count','quotient_small','low','high',
                      'identity','product_four','many_of_input']:
                ensure('uses E137Proof.Cubic.'+k in lines,'missing cubic lemma '+k)
            ensure('uses E137Proof.Quartic.primorial_six' in lines and
                   'excludes E137Proof.FiniteABC' in lines and
                   'excludes E137Proof.Squares.square_list' in lines and
                   'excludes H1Finish.polynomial' in lines,'unexpected cubic dependencies')
        if i==5:
            for k in ['gap_drop','bounded','count','slack','low','high','three_product','many_of_input']:
                ensure('uses E137Proof.Pairs.'+k in lines,'missing gap lemma '+k)
            ensure('uses E137Proof.Quartic.primorial_six' in lines and
                   'uses E137Proof.Square64.square_list' in lines and
                   'uses E137Proof.Square64.of_list' in lines and
                   'excludes E137Proof.FiniteABC' in lines and
                   'excludes E137Proof.Cubic.cubic_list' in lines and
                   'excludes H1Finish.polynomial' in lines,'unexpected gap dependencies')
        rows.append(dict(module=n,root=root,**dict(groups)))
    return rows

def collect_squares(base,dest,formal):
    from evidence import portable,file_sha
    src=base/('proof433' if formal else 'proof434')
    abc=base/('port433' if formal else 'oleans')
    build.clean_square_tree(base,True)
    for target in module_names(formal)[2:]:
        put(dest/('Origins'+target+'.log'),portable((src/('Origins'+target+'.log')).read_bytes()))
    dst=dest/'square'
    dst.mkdir(parents=True,exist_ok=True)
    put(dst/'SquareAudit.log',portable((abc/'SquareAudit.log').read_bytes()))
    put(dst/'receipt.json',portable((src/'squares.json').read_bytes()))
    events={}
    for line in (abc/'events.jsonl').read_text(encoding='utf-8').splitlines():
        e=json.loads(line)
        events[e['name']]={k:e[k] for k in ['sha','rc','elapsed']}
    put(dst/'ABC-build.json',json_data(dict(sorted(events.items()))))
    receipt=json.loads((dst/'receipt.json').read_bytes())
    reports={}
    for row in receipt['modules']:
        mod=row['module']
        ensure(file_sha(src/(mod.replace('.','/')+'.lean'))==row['sha256'],'square source changed '+mod)
        if row.get('axioms_checked'):
            txt=(src/(mod+'.log')).read_text(encoding='utf8')
            verify.check_axioms(row['axioms_checked'],txt)
            reports[mod]=[s for s in txt.splitlines() if ' depends on axioms: ' in s]
    put(dst/'Axioms.json',portable(json_data(reports)))
    for extra in ['scale.json','cubic.json','pair.json']:
        put(dst/extra,portable((src/extra).read_bytes()))
    for target in module_names(formal)[2:]:
        ensure((src/(target+'.lean')).read_bytes()==(HERE/(target+'.lean')).read_bytes(),'target changed')
        for label,ext in [('Replay','.log'),('Other','.log'),('Nanoda','.log'),
                          ('Independent','.json'),('Readback','.txt')]:
            name=label+target+ext
            put(dst/name,portable((src/name).read_bytes()))
        proof=json.loads((src/('Independent'+target+'.json')).read_bytes())
        ensure(file_sha(src/(target+'.ndjson'))==proof['sha256'],'square export changed')

def check_squares(dest,formal,graph):
    from evidence import OFFICIAL,SOURCES,checker_rows
    dst=dest/'square'
    def data(n):
        return json.loads((dst/n).read_bytes())
    rec=data('receipt.json')
    expected=port433.OLDLEAN if formal else build.COMPILER
    ensure(rec['abc']==build.REV and expected in rec['lean'] and rec['replay']
           and rec['formal']==(verify.FORMAL if formal else None)
           and rec['mathlib']==(port433.OLDMATHLIB if formal else build.MATHLIB)
           and rec['sources']==504 and rec['excluded']==sorted(build.DROPPED),'different isolated toolchain or roots')
    events=data('ABC-build.json')
    ensure(set(events)==set(square_pin()['modules']),'wrong 504 modules')
    for key,e in events.items():
        ensure(e['rc']==0 and e['sha']==graph[key][int(formal)],'different module '+key)
    verify.check_axioms(SQUARE_AUDIT,(dst/'SquareAudit.log').read_text(encoding='utf8'))
    target=module_names(formal)[2]
    rows=rec['modules']
    expected_sources={}
    if formal:
        first=rows[0]
        name='FormalConjectures.ErdosProblems.137'
        ensure(first['module']==name and first['sha256']==OFFICIAL[name] and
               first['types_only'],'different upstream statement')
        rows=rows[1:]
        with ZipFile(HERE/'upstream.zip') as archive:
            for mod,ref in SOURCES.items():
                if ref.startswith('R2'):
                    expected_sources[mod]=archive.read('lts/pinned-factors.'+ref+'.lean')
    else:
        for mod in ['Statement137','Reduction137','Fixed137','Polynomial137']:
            expected_sources[mod]=(HERE/(mod+'.lean')).read_bytes()
    for mod in ['SquareList137',target]:
        expected_sources[mod]=(HERE/(mod+'.lean')).read_bytes()
    ensure(len(rows)==len(expected_sources) and {r['module'] for r in rows}==set(expected_sources),
           'different square-family modules')
    logs=data('Axioms.json')
    for row in rows:
        mod=row['module']
        b=expected_sources[mod]
        names=verify.audit_names(b.decode())
        ensure(row['sha256']==sha(b) and names==row['axioms_checked'],'different source '+mod)
        if names:verify.check_axioms(names,'\n'.join(logs[mod]))
    scale=data('scale.json')
    app=module_names(formal)[3]
    b=one_scale.make(formal).encode()
    ensure(scale['module']==app and (HERE/(app+'.lean')).read_bytes()==b and sha(b)==scale['sha256']
           and sha((dst/'receipt.json').read_bytes())==scale['square_sha256'] and scale['replay'],
           'one-scale source')
    names=verify.audit_names(b.decode())
    ensure(names==scale['axioms_checked'] and len(names)==6 and names[-1]=='OMA.solution','one-scale roots')
    verify.check_axioms(names,'\n'.join(scale['axiom_report']))
    cubic=data('cubic.json')
    cb=module_names(formal)[4]
    b=cubic_app.make(formal).encode()
    ensure(cubic['module']==cb and (HERE/(cb+'.lean')).read_bytes()==b and sha(b)==cubic['sha256']
           and sha((dst/'receipt.json').read_bytes())==cubic['square_sha256'] and cubic['replay'],
           'cubic source')
    names=verify.audit_names(b.decode())
    ensure(names==cubic['axioms_checked']==cubic_app.ROOTS,'cubic roots')
    verify.check_axioms(names,'\n'.join(cubic['axiom_report']))
    pair=data('pair.json')
    pg=module_names(formal)[5]
    b=pair_app.make(formal).encode()
    ensure(pair['module']==pg and (HERE/(pg+'.lean')).read_bytes()==b and sha(b)==pair['sha256']
           and sha((dst/'receipt.json').read_bytes())==pair['square_sha256'] and pair['replay'],
           'gap source')
    names=verify.audit_names(b.decode())
    ensure(names==pair['axioms_checked']==pair_app.ROOTS,'gap roots')
    verify.check_axioms(names,'\n'.join(pair['axiom_report']))
    return checker_rows(dst,formal,[target,app,cb,pg])
