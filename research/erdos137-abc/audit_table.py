#!/usr/bin/env python3
"""Build the bilingual evidence index from the checked JSON summaries."""
import argparse
import json
from pathlib import Path
import check_steps, other, independent, port433, build_abc, verify
from compare_exports import ensure

def read(path):
    return json.loads(path.read_bytes())

def render(dest):
    lines=[]
    add=lines.append
    add('# 三种核验器的结果 · Local verification records\n')
    add('每行对应一次选定根定理的核验。Lean 列是从空环境重放时追踪的声明总数。Lean4Lean 列是另一个内核实际检查的新增声明数。最后一列是 nanoda 对导出文件核验的声明数。计数规则不同，各行也会共享声明，不能把它们相加。表格中的数值可点开查看记录。\n')
    add('Each row refers to one set of roots. Counts cover the Lean dependency closure, the additions checked by Lean4Lean and the declarations checked by nanoda, respectively. They use different counting conventions. Each linked count opens its log. The root names and statements can be read from the first two columns. All successful proof checks here use only `propext`, `Classical.choice` and `Quot.sound`.\n')
    add('平台是否收录证明需要另行查看。[精简应用的导入检查](compact-lint.json)未通过。分步归约见 [PR 280161](https://github.com/lefttosolve2/open-math-agents/pull/280161)，外部依赖的核验请求见 [讨论 275415](https://github.com/lefttosolve2/open-math-agents/issues/275415#issuecomment-7664801587)。本页记录本地复核结果。\n')
    add('另见[本地官方检查器输出摘录 · Local submission checks](steps/LocalChecks.json)和[实际使用的声明名差集 · Declaration name differences](433/NameSets.json)。前者含以本地归约为前提的子证明预检，不代表上游已合并。\n')
    def table(groups):
        add('| 模块 · Module | 根定理 · Roots | Lean | Lean4Lean | nanoda |')
        add('| --- | ---: | ---: | ---: | ---: |')
        for base,steps in groups:
            rows=read(dest/base/'Summary.json')
            for r in rows:
                mod=r['module']
                name=check_steps.LABEL[mod] if steps else mod
                cells=[f'[`{name}`]({base}/Independent{name}.json)',f'[{r["roots"]}]({base}/Readback{name}.txt)']
                for prefix,field in [('Replay','lean_closure'),('Other','lean4lean_additions'),('Nanoda','nanoda')]:
                    cells.append(f'[{r[field]:,}]({base}/{prefix}{name}.log)')
                add('| '+' | '.join(cells)+' |')
        add('')
    def origins(items):
        add('| 证明 · Proof | 全部声明 · Closure | OAI 导入 · Imported | OAI 有贡献 · Used | OAI 声明 · Declarations |')
        add('| --- | ---: | ---: | ---: | ---: |')
        for base,n,counts in items:
            add(f'| [`{n}`]({base}/Origins{n}.log) | '+' | '.join(format(i,',') for i in counts)+' |')
        add('')
    for k,compiler,ml,l4,ex in [('433',port433.OLDLEAN,port433.OLDMATHLIB,other.L4OLD,independent.EXP33),
                                ('434',build_abc.COMPILER,build_abc.MATHLIB,other.L4,independent.EXP34)]:
        add('## Lean 4.'+k[1:]+'.1\n')
        add(f'Lean [`{compiler[:12]}`](https://github.com/leanprover/lean4/commit/{compiler}) · Mathlib [`{ml[:12]}`](https://github.com/leanprover-community/mathlib4/commit/{ml}) · Lean4Lean `{l4}` · lean4export `{ex}`\n')
        add(f'[常规复核 · Regular build]({k}/Summary.json) · [隔离复核 · 504 modules]({k}/square/Summary.json) · [依赖分析 · Dependency analysis]({k}/Origins.json)\n')
        table([(k,False),(k+'/square',False)])
        add('下表只从各证明的最终结论追踪依赖，和上方同时核验多个根定理的范围可以不同。\n')
        add('These counts start at a single conclusion. A checker run above can include additional theorems.\n')
        origins([(k,r['module'],[r[f] for f in ['reachable declarations','OAI imports','OAI contributing modules',
                                                'OAI reachable declarations']]) for r in read(dest/k/'Origins.json')])
    add('## R2.H2.R2 · 归约和子证明 · Lean 4.33.1\n')
    add('Reduction 是提交的归约，Arithmetic 是七项整数构造，Pilot 是使用整数 ABC 的第一个子命题。Complete 用较早的有限列表引理证明第一个子命题，再结合整数构造、已合并的 R2.H1 及两级归约，得到原题类型的定理。\n')
    add('The Pilot row is a separate proof of H1 using general ABC. The Complete row uses the restricted finite-list argument for H1, combines it with H2 and the reductions, and proves the original statement. [Proof names, exact inputs and hashes](steps/steps.json) · [Independent checks](steps/Summary.json)\n')
    table([('steps',True)])
    origins([('steps',n,[r[f] for f in ['reachable','oai_imports','oai_modules','oai_declarations']])
             for n,r in read(dest/'steps/steps.json')['results'].items()])
    add('## 边界测试与源文件 · Controls and provenance\n')
    add('[原题类型比较 · Type comparison](433/TypeComparison.json) · [本地 OMA 类型检查 · Local guard](433/LocalTypeCheck.json) · [故意设置的失败对照 · Negative controls](433/controls.json) · [精简应用的证明项 · Proof terms](433/TermTrace.json)\n')
    add(f'OpenAI [`{build_abc.REV[:12]}`](https://github.com/openai/math/tree/{build_abc.REV}/lean) · Formal Conjectures [`{verify.FORMAL[:12]}`](https://github.com/google-deepmind/formal-conjectures/tree/{verify.FORMAL}) · nanoda `{independent.NANO}`\n')
    add('Run `python -B -X utf8 evidence.py` from the package root to compare receipts with the sources and settings. This command reads the existing logs. Instructions for rebuilding and replaying the proofs are in the package README.')
    return ('\n'.join(lines)+'\n').encode()

def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--dir',type=Path,default=verify.HERE/'evidence')
    p.add_argument('--write',action='store_true')
    a=p.parse_args()
    index=render(a.dir)
    file=a.dir/'checks.md'
    if a.write:verify.put(file,index)
    ensure(file.read_bytes()==index,'the index differs from the counts')
    print('Index agrees with the JSON summaries.')

if __name__=='__main__':
    main()
