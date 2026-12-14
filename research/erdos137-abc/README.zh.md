# Erdős 137 多素因子变体核验说明

[三项窗口](GAPS.zh.md) · [四项窗口](CUBIC.zh.md) · [其他证明](RELATED.md) · [简短证明](FIVE.zh.md) · [证明需要完整 ABC 吗](SQUARES.zh.md) · [中文推导](PROOF.zh.md) · [显式界](EFFECTIVE.zh.md) · [英文证明](PROOF.en.md) · [英文显式界](EFFECTIVE.en.md) · [Lean 精简证明](proofs/Erdos137.erdos_137.variants.multiple_powerful_factors.lean) · [完整复现说明](README.md)

## 结论

任给自然数 $k$，只要 $n$ 充分大，对所有正整数 $m$，连续整数 $m+1,\ldots,m+n$ 的乘积中必有至少 $k$ 个不同的素数恰出现一次。该长度下限只依赖 $k$。从中取一个恰有 $k$ 个元素的子集就满足 [原始 Lean 声明](https://github.com/google-deepmind/formal-conjectures/blob/9097e2f90e66d2f6244209cb1c07f7120d17ec53/FormalConjectures/ErdosProblems/137.lean#L60)。自然语言题面把左端点也计入的版本同样已证明。

| 读者要核对的内容 | 对应材料 |
| --- | --- |
| 五平移短证明及其对原题的直接应用 | [初等素数估计](SixRatio137.lean)、[四次恒等式](Five137.lean) 和 [原题](Five433.lean) |
| 精简的单文件应用和定量结论 $n^{64k}\le2^n$ | [精简文件](proofs/Erdos137.erdos_137.variants.multiple_powerful_factors.lean) 与 [Rust 打印的三个定理类型](evidence/433/ReadbackCompact433.txt) |
| 三项法、七项法、有限组法各自用到的引理 | [依赖检查记录](evidence/433/Routes.log) |
| 定理和原始 Lean 题面是否相同 | [按定义相等的检查](Platform433.lean)、[独立导出后逐项比较](evidence/433/TypeComparison.json)、[平台题面核对程序的单独测试](evidence/433/LocalTypeCheck.json) |
| 拉马努金素数、最优门槛、允许不同位置 | [最终命题](Conclusions137.lean)、[可变下界](Extensions137.lean)、[不同位置](Positions137.lean) |
| 长度固定时至多两个例外及最优性 | [联合有限性](Joint137.lean)、[Pell 构造](Pell137.lean)、[具体例子](Example137.lean) |
| 新的 Pell 稀疏性推论 | [统一估计及原命题](FoldMain137.lean)、[与 PR 原始定义对照](evidence/433/PellBridge433.json) |
| 起点限制变化时的最优门槛、第一次变化及平均降幅 | [扩展定理](Threshold137.lean)、[门槛公式](Moving137.lean) 和 [下降幅度](Break137.lean) |
| 直接把渐近公式用于小指标的反例 | [第一百个拉马努金素数的证明](Hundred137.lean)、[独立数值核对](threshold_examples.py) |
| PR 277120 中另三条归约的第二个假设 | [三个推论](Consequences137.lean)、[更强的三项估计](Center137.lean) 及 [原始文件对照](check_children.py) |
| 有效 ABC 及有数值界的第一次证明 | [显式长区间](Effective137.lean)、[有限例外范围](ExplicitFrontier137.lean) |
| 周期 420 的权重及对数常数 | [取整式](Table420.lean)、[上下界](Theta420.lean)、[独立有理数复核](prime_weights.py) |
| 较短的充分长度和最佳门槛 | [二进制对数界](ExplicitRam137.lean)、[精确计数](ExplicitMinimum137.lean)、[首次变化](Edge420.lean) 及 [回到原题](ExplicitThreshold433.lean) |
| 各环境的核验范围及条目数 | [记录概览](evidence/checks.md)、[Lean 4.33.1](evidence/433/Summary.json) 和 [Lean 4.34.1](evidence/434/Summary.json) |
| 为什么还没有平台通过记录 | [实际导入检查结果](evidence/compact-lint.json) 及 [官方依赖讨论](https://github.com/lefttosolve2/open-math-agents/issues/275415) |

设 $U=2^{576000}$，$V=2^{U^{50}}$，$H=2^{V^3}$，$B=3^H$。当 $k\ge1$，只需 $n\ge\max(B,2k\lceil\log_2 k\rceil)$，还可允许 $m=0$ 并要求素数分属不同项。对所有 $n\ge B$，原题最坏情形的精确计数为 $\pi_R(n+1)$，其中 $\pi_R$ 计数拉马努金素数。若允许 $m=0$，精确计数为 $\pi_R(n)$。当 $R_k>B$ 时，最优长度分别是 $R_k-1$ 和 $R_k$。长度至少为 3 的 powerful 乘积右端点必小于 $B$。这个界太大，仍未判定第 137 题母问题是否存在短区间反例。

前四条路线使用了 [OpenAI 发布的整数 ABC 形式化证明](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/ABC/Main.lean#L55-L90)。[显式版本](EFFECTIVE.zh.md)直接使用同一项目的[对数根基定理](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/ABC/Effective/Main.lean#L21-L26)。另有[只使用特殊三元组族及有限列表引理的证明](SQUARES.zh.md)。它不调用完整 ABC 的最终声明。所用上游定理的依赖均在重放范围内。最终只允许 Lean 的三个标准公理 `propext`、`Classical.choice`、`Quot.sound`。文献方面，[Sunay Venkat 定理 1.1](https://hexagonmath.org/pdf/2611.00598v1) 已在假设 ABC 的前提下给出允许零偏移的精确最小值。[Prizmic 的相关结论](https://github.com/markprizmic1-source/oeis-conjecture-proofs/blob/aa97b7f0741e7c63aac4bc3fca1b8afebcb434cb/lean/openai_unconditional/MarkPort/Erdos137.lean)固定长度并考察起点。[MIT 网站上的核验资料](https://math.mit.edu/~drew/abc/)涉及上游 ABC 的形式化，下面另行核验本题的应用及其 4.33.1 移植。本文不主张首创或优先权。

## 三种复核方式

1. **检查源文件和核验记录是否一致**。在本目录运行 `python -B -X utf8 evidence.py`。此命令核对哈希、根定理列表和核验器输出，不重放证明。若只需要核对 585 个不同的 ABC 来源模块、两套版本的转换及相关源文件，可加 `--inputs-only`。
2. **直接复核精简证明对象**。使用另附的压缩对象包。公开分支只收录源码与核验记录，可按[复现步骤](review.md)重新导出证明对象。无需安装 Lean 或下载 Mathlib，需另备文档指定版本的 Rust 检查器 nanoda。解压后按其中的说明运行 `capsule.py --nanoda` 并提供可执行文件路径。该方式还核对了两个故意不能通过的对象。原题自带的占位证明被拒绝，删去允许的一个公理后，原先正确的导出也被拒绝。
3. **从源码重新编译并核验全部结论**。按 [复现说明](README.md) 选择固定的工具链和依赖版本。复现脚本使用 Python 标准库。原版用 Lean 4.34.1，平台兼容版用 4.33.1。分别运行 Lean 内核从空环境重放、Lean4Lean 重放和 Rust 复核。源码包不含预编译的 Lean 模块和可执行核验器。

有限例外版 ABC 需要 507 个模块，显式版需要 569 个模块，两版共用 491 个。完整重建在上述模块外，平台兼容版检查 97 个模块，原版检查 81 个模块。兼容版转换了核心版的 169 个源文件和增补版的 11 个源文件。两者都含 14 个可变偏移模块和 2 个推论模块。显式证明另有 21 个及 18 个模块，五平移证明另有 3 个及 2 个模块。核验记录与核心验证及前置步骤绑定。固定版本、工具指纹和各组根定理数可在[核验记录](evidence/checks.md)查看。

离线运行 `python -B -X utf8 prime_weights.py` 可独立复算四张系数表和常数界。运行 `python -B -X utf8 threshold_examples.py` 可从头核对[数值例子](threshold_examples.json)。其中 $k=100$ 的反例另有 Lean 证明。其余例子只对 $a\le m\le n$ 给出精确门槛，对所有 $m\ge a$ 给出下界。

## 无需载入完整 ABC 最终声明的版本

另取两个干净目录，运行 [复现命令](README.md#rebuild-the-separate-proofs-without-the-three-final-modules)。每个目录只编译 504 个上游模块。平方族、固定参数七项法、四项法、三项间距法和[新归约的整题推导](StepClose433.lean)用到的有限列表条件各不相同。前四种在两个 Lean 版本上核验。新归约使用 4.33.1 的正式题面。可按[实际声明名](evidence/433/NameSets.json)比较它们与一般 ABC 证明的重合范围。可对照 [4.33.1 依赖统计](evidence/433/Origins.json)、[4.34.1 依赖统计](evidence/434/Origins.json)和[新增子命题的记录](evidence/steps/steps.json)。

## 平台状态

[归约 #280161](https://github.com/lefttosolve2/open-math-agents/pull/280161) 通过了[平台检查](https://github.com/lefttosolve2/open-math-agents/actions/runs/49069448757/job/150939357211)，于 2026 年 12 月 14 日[合并到主分支](https://github.com/lefttosolve2/open-math-agents/commit/4fc90885df37d73f4af0a443fcf2508494bc82c0)。归约把 R2.H2 分成两步。

1. H1 估计互素三元组中较小加数受限时的根基。已有[固定参数的本地证明](StepList433.lean)，平台仍须核验外部依赖。
2. H2 用七项恒等式和最大公因数构造所需三元组。这一步不调用 ABC，已单独提交为 [PR #293620](https://github.com/lefttosolve2/open-math-agents/pull/293620)，已通过[官方检查](https://github.com/lefttosolve2/open-math-agents/actions/runs/49279805981/job/151619375270)。另见[提交记录](evidence/steps/Submission.json)和[合并前的本地预检](evidence/steps/LocalChecks.json)。

[整题的本地推导](StepClose433.lean)把两步与已有结果合起来。[依赖记录](evidence/steps/OriginsComplete.log)可核对它用到的声明。

精简证明文件有 40,648 字节，SHA-256 为 `084a03259e51231ed207e432d01e59c4482d406ca629962c8f0113913e15ab66`。它首行保留了原题模块，第二行导入已验证的 ABC 模块。Left to Solve 当前只允许在指定导入之后添加 Mathlib 导入，故该文件尚不能按常规流程提交。已在 [#275415](https://github.com/lefttosolve2/open-math-agents/issues/275415#issuecomment-7664801587) 请求维护者核验依赖并附上[首版证明](https://github.com/yxchen-leo/open-math-agents/tree/5414e6f167e009ba5f2a25da146c053a9bc0c185/research/erdos137-abc)。本地证明完整，普通提交流程仍受导入限制。
