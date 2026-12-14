# 三种核验器的结果 · Local verification records

每行对应一次选定根定理的核验。Lean 列是从空环境重放时追踪的声明总数。Lean4Lean 列是另一个内核实际检查的新增声明数。最后一列是 nanoda 对导出文件核验的声明数。计数规则不同，各行也会共享声明，不能把它们相加。表格中的数值可点开查看记录。

Each row refers to one set of roots. Counts cover the Lean dependency closure, the additions checked by Lean4Lean and the declarations checked by nanoda, respectively. They use different counting conventions. Each linked count opens its log. The root names and statements can be read from the first two columns. All successful proof checks here use only `propext`, `Classical.choice` and `Quot.sound`.

平台是否收录证明需要另行查看。[精简应用的导入检查](compact-lint.json)未通过。分步归约见 [PR 280161](https://github.com/lefttosolve2/open-math-agents/pull/280161)，外部依赖的核验请求见 [讨论 275415](https://github.com/lefttosolve2/open-math-agents/issues/275415#issuecomment-7664801587)。本页记录本地复核结果。

另见[本地官方检查器输出摘录 · Local submission checks](steps/LocalChecks.json)和[实际使用的声明名差集 · Declaration name differences](433/NameSets.json)。前者含以本地归约为前提的子证明预检，不代表上游已合并。

## Lean 4.33.1

Lean [`819816b2e0a3`](https://github.com/leanprover/lean4/commit/819816b2e0a3bf405af45ae5c7af2491d8f5bee6) · Mathlib [`0df444a360ea`](https://github.com/leanprover-community/mathlib4/commit/0df444a360eaa60ab8c11dca51a86af692955474) · Lean4Lean `61ff34ddcc852e9cec61a73f3e688b6b2011b78e` · lean4export `15f6055e299ad5b89345e533cc2192f4cc00f659`

[常规复核 · Regular build](433/Summary.json) · [隔离复核 · 504 modules](433/square/Summary.json) · [依赖分析 · Dependency analysis](433/Origins.json)

| 模块 · Module | 根定理 · Roots | Lean | Lean4Lean | nanoda |
| --- | ---: | ---: | ---: | ---: |
| [`Compact433`](433/IndependentCompact433.json) | [3](433/ReadbackCompact433.txt) | [100,554](433/ReplayCompact433.log) | [98,381](433/OtherCompact433.log) | [101,717](433/NanodaCompact433.log) |
| [`AuditPlus433`](433/IndependentAuditPlus433.json) | [30](433/ReadbackAuditPlus433.txt) | [107,325](433/ReplayAuditPlus433.log) | [105,102](433/OtherAuditPlus433.log) | [108,504](433/NanodaAuditPlus433.log) |
| [`Verbatim433`](433/IndependentVerbatim433.json) | [6](433/ReadbackVerbatim433.txt) | [106,634](433/ReplayVerbatim433.log) | [104,411](433/OtherVerbatim433.log) | [107,813](433/NanodaVerbatim433.log) |
| [`Suite137`](433/IndependentSuite137.json) | [52](433/ReadbackSuite137.txt) | [107,581](433/ReplaySuite137.log) | [105,358](433/OtherSuite137.log) | [108,760](433/NanodaSuite137.log) |
| [`Threshold137`](433/IndependentThreshold137.json) | [28](433/ReadbackThreshold137.txt) | [107,403](433/ReplayThreshold137.log) | [105,180](433/OtherThreshold137.log) | [108,582](433/NanodaThreshold137.log) |
| [`Consequences137`](433/IndependentConsequences137.json) | [6](433/ReadbackConsequences137.txt) | [100,658](433/ReplayConsequences137.log) | [98,472](433/OtherConsequences137.log) | [101,822](433/NanodaConsequences137.log) |
| [`EffectiveSet433`](433/IndependentEffectiveSet433.json) | [28](433/ReadbackEffectiveSet433.txt) | [102,324](433/ReplayEffectiveSet433.log) | [100,108](433/OtherEffectiveSet433.log) | [103,494](433/NanodaEffectiveSet433.log) |
| [`ExplicitThreshold433`](433/IndependentExplicitThreshold433.json) | [27](433/ReadbackExplicitThreshold433.txt) | [102,603](433/ReplayExplicitThreshold433.log) | [100,400](433/OtherExplicitThreshold433.log) | [103,772](433/NanodaExplicitThreshold433.log) |
| [`Five433`](433/IndependentFive433.json) | [7](433/ReadbackFive433.txt) | [100,694](433/ReplayFive433.log) | [98,521](433/OtherFive433.log) | [101,857](433/NanodaFive433.log) |
| [`SquareTarget433`](433/square/IndependentSquareTarget433.json) | [8](433/square/ReadbackSquareTarget433.txt) | [106,622](433/square/ReplaySquareTarget433.log) | [104,399](433/square/OtherSquareTarget433.log) | [107,801](433/square/NanodaSquareTarget433.log) |
| [`OneScale433`](433/square/IndependentOneScale433.json) | [6](433/square/ReadbackOneScale433.txt) | [100,545](433/square/ReplayOneScale433.log) | [98,372](433/square/OtherOneScale433.log) | [101,708](433/square/NanodaOneScale433.log) |
| [`Cubic433`](433/square/IndependentCubic433.json) | [12](433/square/ReadbackCubic433.txt) | [100,698](433/square/ReplayCubic433.log) | [98,525](433/square/OtherCubic433.log) | [101,861](433/square/NanodaCubic433.log) |
| [`Pair433`](433/square/IndependentPair433.json) | [14](433/square/ReadbackPair433.txt) | [100,719](433/square/ReplayPair433.log) | [98,546](433/square/OtherPair433.log) | [101,882](433/square/NanodaPair433.log) |

下表只从各证明的最终结论追踪依赖，和上方同时核验多个根定理的范围可以不同。

These counts start at a single conclusion. A checker run above can include additional theorems.

| 证明 · Proof | 全部声明 · Closure | OAI 导入 · Imported | OAI 有贡献 · Used | OAI 声明 · Declarations |
| --- | ---: | ---: | ---: | ---: |
| [`Compact433`](433/OriginsCompact433.log) | 100,553 | 507 | 477 | 12,846 |
| [`ExplicitThreshold433`](433/OriginsExplicitThreshold433.log) | 102,322 | 585 | 522 | 13,453 |
| [`SquareTarget433`](433/OriginsSquareTarget433.log) | 106,622 | 504 | 474 | 12,833 |
| [`OneScale433`](433/OriginsOneScale433.log) | 100,545 | 504 | 474 | 12,833 |
| [`Cubic433`](433/OriginsCubic433.log) | 100,698 | 504 | 474 | 12,833 |
| [`Pair433`](433/OriginsPair433.log) | 100,719 | 504 | 474 | 12,833 |

## Lean 4.34.1

Lean [`5045d0056413`](https://github.com/leanprover/lean4/commit/5045d0056413266e57c625dcd7c365b10e377c52) · Mathlib [`d13f23b723b8`](https://github.com/leanprover-community/mathlib4/commit/d13f23b723b8a846827a245b89c10fc7d3f11612) · Lean4Lean `0048ed71e784ecb5344de3c056cc415e8564f016` · lean4export `076e8e57707e813375e8f9da8bf989799ace9680`

[常规复核 · Regular build](434/Summary.json) · [隔离复核 · 504 modules](434/square/Summary.json) · [依赖分析 · Dependency analysis](434/Origins.json)

| 模块 · Module | 根定理 · Roots | Lean | Lean4Lean | nanoda |
| --- | ---: | ---: | ---: | ---: |
| [`CompactNative`](434/IndependentCompactNative.json) | [3](434/ReadbackCompactNative.txt) | [100,920](434/ReplayCompactNative.log) | [98,740](434/OtherCompactNative.log) | [102,082](434/NanodaCompactNative.log) |
| [`Suite137`](434/IndependentSuite137.json) | [52](434/ReadbackSuite137.txt) | [108,039](434/ReplaySuite137.log) | [105,808](434/OtherSuite137.log) | [109,218](434/NanodaSuite137.log) |
| [`Threshold137`](434/IndependentThreshold137.json) | [28](434/ReadbackThreshold137.txt) | [107,851](434/ReplayThreshold137.log) | [105,620](434/OtherThreshold137.log) | [109,030](434/NanodaThreshold137.log) |
| [`Consequences137`](434/IndependentConsequences137.json) | [6](434/ReadbackConsequences137.txt) | [101,025](434/ReplayConsequences137.log) | [98,832](434/OtherConsequences137.log) | [102,188](434/NanodaConsequences137.log) |
| [`ExplicitFrontier137`](434/IndependentExplicitFrontier137.json) | [27](434/ReadbackExplicitFrontier137.txt) | [102,669](434/ReplayExplicitFrontier137.log) | [100,446](434/OtherExplicitFrontier137.log) | [103,838](434/NanodaExplicitFrontier137.log) |
| [`ExplicitRam137`](434/IndependentExplicitRam137.json) | [26](434/ReadbackExplicitRam137.txt) | [102,948](434/ReplayExplicitRam137.log) | [100,738](434/OtherExplicitRam137.log) | [104,116](434/NanodaExplicitRam137.log) |
| [`Five137`](434/IndependentFive137.json) | [6](434/ReadbackFive137.txt) | [101,061](434/ReplayFive137.log) | [98,881](434/OtherFive137.log) | [102,223](434/NanodaFive137.log) |
| [`SquareTarget137`](434/square/IndependentSquareTarget137.json) | [8](434/square/ReadbackSquareTarget137.txt) | [107,073](434/square/ReplaySquareTarget137.log) | [104,842](434/square/OtherSquareTarget137.log) | [108,252](434/square/NanodaSquareTarget137.log) |
| [`OneScale137`](434/square/IndependentOneScale137.json) | [6](434/square/ReadbackOneScale137.txt) | [100,911](434/square/ReplayOneScale137.log) | [98,731](434/square/OtherOneScale137.log) | [102,073](434/square/NanodaOneScale137.log) |
| [`Cubic137`](434/square/IndependentCubic137.json) | [12](434/square/ReadbackCubic137.txt) | [101,064](434/square/ReplayCubic137.log) | [98,884](434/square/OtherCubic137.log) | [102,226](434/square/NanodaCubic137.log) |
| [`Pair137`](434/square/IndependentPair137.json) | [14](434/square/ReadbackPair137.txt) | [101,085](434/square/ReplayPair137.log) | [98,905](434/square/OtherPair137.log) | [102,247](434/square/NanodaPair137.log) |

下表只从各证明的最终结论追踪依赖，和上方同时核验多个根定理的范围可以不同。

These counts start at a single conclusion. A checker run above can include additional theorems.

| 证明 · Proof | 全部声明 · Closure | OAI 导入 · Imported | OAI 有贡献 · Used | OAI 声明 · Declarations |
| --- | ---: | ---: | ---: | ---: |
| [`CompactNative`](434/OriginsCompactNative.log) | 100,919 | 507 | 477 | 12,848 |
| [`ExplicitRam137`](434/OriginsExplicitRam137.log) | 102,667 | 585 | 522 | 13,455 |
| [`SquareTarget137`](434/OriginsSquareTarget137.log) | 107,073 | 504 | 474 | 12,835 |
| [`OneScale137`](434/OriginsOneScale137.log) | 100,911 | 504 | 474 | 12,835 |
| [`Cubic137`](434/OriginsCubic137.log) | 101,064 | 504 | 474 | 12,835 |
| [`Pair137`](434/OriginsPair137.log) | 101,085 | 504 | 474 | 12,835 |

## R2.H2.R2 · 归约和子证明 · Lean 4.33.1

Reduction 是提交的归约，Arithmetic 是七项整数构造，Pilot 是使用整数 ABC 的第一个子命题。Complete 用较早的有限列表引理证明第一个子命题，再结合整数构造、已合并的 R2.H1 及两级归约，得到原题类型的定理。

The Pilot row is a separate proof of H1 using general ABC. The Complete row uses the restricted finite-list argument for H1, combines it with H2 and the reductions, and proves the original statement. [Proof names, exact inputs and hashes](steps/steps.json) · [Independent checks](steps/Summary.json)

| 模块 · Module | 根定理 · Roots | Lean | Lean4Lean | nanoda |
| --- | ---: | ---: | ---: | ---: |
| [`Reduction`](steps/IndependentReduction.json) | [1](steps/ReadbackReduction.txt) | [8,031](steps/ReplayReduction.log) | [7,558](steps/OtherReduction.log) | [8,316](steps/NanodaReduction.log) |
| [`Arithmetic`](steps/IndependentArithmetic.json) | [1](steps/ReadbackArithmetic.txt) | [8,183](steps/ReplayArithmetic.log) | [7,716](steps/OtherArithmetic.log) | [8,464](steps/NanodaArithmetic.log) |
| [`Pilot`](steps/IndependentPilot.json) | [1](steps/ReadbackPilot.txt) | [100,113](steps/ReplayPilot.log) | [97,940](steps/OtherPilot.log) | [101,276](steps/NanodaPilot.log) |
| [`Complete`](steps/IndependentComplete.json) | [1](steps/ReadbackComplete.txt) | [106,645](steps/ReplayComplete.log) | [104,422](steps/OtherComplete.log) | [107,824](steps/NanodaComplete.log) |

| 证明 · Proof | 全部声明 · Closure | OAI 导入 · Imported | OAI 有贡献 · Used | OAI 声明 · Declarations |
| --- | ---: | ---: | ---: | ---: |
| [`Reduction`](steps/OriginsReduction.log) | 8,031 | 0 | 0 | 0 |
| [`Arithmetic`](steps/OriginsArithmetic.log) | 8,183 | 0 | 0 | 0 |
| [`Pilot`](steps/OriginsPilot.log) | 100,113 | 507 | 477 | 12,846 |
| [`Complete`](steps/OriginsComplete.log) | 106,645 | 504 | 474 | 12,833 |

## 边界测试与源文件 · Controls and provenance

[原题类型比较 · Type comparison](433/TypeComparison.json) · [本地 OMA 类型检查 · Local guard](433/LocalTypeCheck.json) · [故意设置的失败对照 · Negative controls](433/controls.json) · [精简应用的证明项 · Proof terms](433/TermTrace.json)

OpenAI [`0a7d702ba75d`](https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1/lean) · Formal Conjectures [`9097e2f90e66`](https://github.com/google-deepmind/formal-conjectures/tree/9097e2f90e66d2f6244209cb1c07f7120d17ec53) · nanoda `7aa17cf6d5aca6a298db935f5a317076db2d1e25`

Run `python -B -X utf8 evidence.py` from the package root to compare receipts with the sources and settings. This command reads the existing logs. Instructions for rebuilding and replaying the proofs are in the package README.
