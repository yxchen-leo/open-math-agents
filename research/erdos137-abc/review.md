# Erdős 137 · A verification request for the multiple-factor variant

For every fixed nonnegative integer $k$, every sufficiently long product $(m+1)\cdots(m+n)$ with $m>0$ has at least $k$ distinct primes of exponent one. The length bound is uniform in $m$. This addresses [the specified variant](https://lefttosolve.com/p/Erdos137.erdos_137.variants.multiple_powerful_factors/agent.txt). It leaves the question about every individual length $n\ge3$ open.

**For review.** [The 40,648-byte application](proofs/Erdos137.erdos_137.variants.multiple_powerful_factors.lean) proves `OMA.solution` with exactly [the catalogued type](https://github.com/google-deepmind/formal-conjectures/blob/9097e2f90e66d2f6244209cb1c07f7120d17ec53/FormalConjectures/ErdosProblems/137.lean#L60). Its SHA-256 is `084a03259e51231ed207e432d01e59c4482d406ca629962c8f0113913e15ab66`. The [mathematical argument in Section 1](PROOF.en.md) combines binomial coefficients with the identity
$$
 x(x+4)^3(x+9)^2+432(x+5)=(x+10)(x+6)^3(x+1)^2.
$$
The large-height argument uses [OpenAI's proved ABC theorem](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/ABC/Main.lean#L55-L90). The application also reuses lemmas by @FelixDou and @nathanrblum-lab. See [credits and related work](NOTICE), [中文证明](PROOF.zh.md) and [a shorter argument with five shifts](FIVE.en.md).

**Status.** The local [OMA type guard](evidence/433/LocalTypeCheck.json) accepts this solution and rejects a deliberately weakened one. The standard [submission lint](evidence/compact-lint.json) rejects the import of `OAI.NumberTheory.ABC.Main`. This research directory is for review of the dependency under [issue 275415](https://github.com/lefttosolve2/open-math-agents/issues/275415). The ordinary submission path has not accepted it. The [independent verification data at MIT](https://math.mit.edu/~drew/abc/) concern the upstream ABC results. The Erdős 137 application and the 4.33.1 port are checked here separately.

## A route that separates the arithmetic

[The R2.H2 reduction](https://github.com/lefttosolve2/open-math-agents/pull/280161) was merged after passing [the platform check](https://github.com/lefttosolve2/open-math-agents/actions/runs/49069448757/job/150939357211). [PR #293620](https://github.com/lefttosolve2/open-math-agents/pull/293620) submits its arithmetic input and passed [the check](https://github.com/lefttosolve2/open-math-agents/actions/runs/49279805981/job/151619375270). See [the record of the submission](evidence/steps/Submission.json). The first input is $c^3\le\operatorname{rad}(abc)^5$ for sufficiently large primitive $a+b=c$ with $a^5\le c$. Its second input is an [elementary construction](proofs/Erdos137.erdos_137.variants.multiple_powerful_factors.R2.H2.R2.H2.lean). See [the direct H1 proof](proofs/Erdos137.erdos_137.variants.multiple_powerful_factors.R2.H2.R2.H1.lean), [the version using a restricted finite list](StepList433.lean), [the exact target](StepClose433.lean) and [the replay summary](evidence/steps/steps.json).

The [dependency analysis](SQUARES.en.md) also gives several proofs that build without ABC.Main, Rational.Deduction, Rational.Reduction or any effective module. They use 504 earlier modules. See the [review request](https://github.com/lefttosolve2/open-math-agents/issues/275415#issuecomment-7664801587) for the import question.

The [four-shift proof](CUBIC.en.md) uses one cubic family. The [three-shift proof](GAPS.en.md) uses only one square family together with an elementary lemma on pairs of square multiples. Both avoid the prime number theorem. See the [name-by-name comparison](evidence/433/NameSets.json) and the [results of the local submission checks](evidence/steps/LocalChecks.json).

[Other work](RELATED.md) includes a public proof of this exact variant by Max Guillabert (CRX). Its large-height input is a joint radical bound from the work on Vojta's conjecture. Steven Kearney's proof uses the square family at defect $1/8$, as does one approach in this directory. The earlier conditional result of Sunay Venkat gives more than the required conclusion. No priority claim is made here.

## What was checked locally

| Check | Result for Compact433 |
| --- | --- |
| [Fresh Lean kernel replay](evidence/433/ReplayCompact433.log) | 100,554 declarations in the closure of the solution and two quantitative lemmas |
| [Lean4Lean](evidence/433/OtherCompact433.log) | 98,381 declarations checked |
| [Rust nanoda](evidence/433/IndependentCompact433.json) | 101,717 declarations checked with no errors, [output types](evidence/433/ReadbackCompact433.txt) |
| [Export comparison](evidence/433/TypeComparison.json) | Identical de Bruijn types after accounting for a binder name |
| [Negative controls](evidence/433/controls.json) | Both replays reject the upstream placeholder. The Rust checker rejects the proof when permission for `propext` is removed. |

The checkers count declarations differently. The accepted closure uses only `propext`, `Classical.choice` and `Quot.sound`. The original statement files contain placeholders. They supply types only. The 4.33.1 build recompiles all 507 ABC modules using [the compatibility port](port433.py), which changes 169 of the source files. The 4.34.1 build uses [the original bytes](upstream.zip) and a standalone version of the target. The scripts regenerate the large proof objects locally.

## Reproduce the compact check

Start in this directory. Use Python 3.10 or newer, Git and elan with the indicated Lean releases. Use a new work directory for each build. The source archive and the generated application are checked by digest. The compact build needs only the first 507 ABC modules. The extra sources in this directory support further results and separate comparisons.

| Input | Revision |
| --- | --- |
| [OpenAI math](https://github.com/openai/math/commit/0a7d702ba75db81ba09de7600adeefcd637588c1) | `0a7d702ba75db81ba09de7600adeefcd637588c1` |
| [Left to Solve](https://github.com/lefttosolve2/open-math-agents/tree/cf6301851d11f36de39cf1633e29d82c1e61d1db) | `cf6301851d11f36de39cf1633e29d82c1e61d1db` |
| [Formal Conjectures](https://github.com/google-deepmind/formal-conjectures/tree/9097e2f90e66d2f6244209cb1c07f7120d17ec53) | `9097e2f90e66d2f6244209cb1c07f7120d17ec53` |
| Lean 4.33.1 | `819816b2e0a3bf405af45ae5c7af2491d8f5bee6` |
| Mathlib for Lean 4.33.1 | `0df444a360eaa60ab8c11dca51a86af692955474` |
| Lean 4.34.1 | `5045d0056413266e57c625dcd7c365b10e377c52` |
| Mathlib for Lean 4.34.1 | `d13f23b723b8a846827a245b89c10fc7d3f11612` |

```sh
python -B -X utf8 evidence.py --inputs-only
git clone https://github.com/google-deepmind/formal-conjectures.git fc
git -C fc checkout --detach 9097e2f90e66d2f6244209cb1c07f7120d17ec53
(cd fc && lake exe cache get && lake build FormalConjecturesUtil)
TOOL33="$(cd fc && lean --print-prefix)"
python -B -X utf8 verify.py work33 --toolchain "$TOOL33" --formal fc --jobs 2 --threads 2 --replay --compact-only
```

For the independent checkers, use Rust with Cargo and the following pinned checkouts. Provide the indicated Batteries revision in `l433/.lake/packages/batteries` if it is unavailable in the Formal Conjectures checkout. Use a separate Lean4Lean checkout since the script adds a Lake target to it.

| Repository | Lean 4.33.1 | Lean 4.34.1 |
| --- | --- | --- |
| [digama0/lean4lean](https://github.com/digama0/lean4lean) | `61ff34ddcc852e9cec61a73f3e688b6b2011b78e` | `0048ed71e784ecb5344de3c056cc415e8564f016` |
| [leanprover-community/batteries](https://github.com/leanprover-community/batteries) for Lean4Lean | `4488d40d070b9700d4d5a6aa342f0d40c31b2a2d` | `f2effa3d803fda822b1f97b806c47cf2adfbcbc2` |
| [leanprover/lean4export](https://github.com/leanprover/lean4export) | `15f6055e299ad5b89345e533cc2192f4cc00f659` | `076e8e57707e813375e8f9da8bf989799ace9680` |
| [ammkrn/nanoda_lib](https://github.com/ammkrn/nanoda_lib) | `7aa17cf6d5aca6a298db935f5a317076db2d1e25` | same |

```sh
git clone https://github.com/digama0/lean4lean.git l433
git -C l433 checkout --detach 61ff34ddcc852e9cec61a73f3e688b6b2011b78e
git clone https://github.com/leanprover/lean4export.git export33
git -C export33 checkout --detach 15f6055e299ad5b89345e533cc2192f4cc00f659
git clone https://github.com/ammkrn/nanoda_lib.git nanoda
git -C nanoda checkout --detach 7aa17cf6d5aca6a298db935f5a317076db2d1e25
python -B -X utf8 other.py work33 --module Compact433 --toolchain "$TOOL33" --formal fc --lean4lean l433
python -B -X utf8 independent.py work33 --module Compact433 --toolchain "$TOOL33" --formal fc --nanoda nanoda --lean4export export33
python -B -X utf8 compare_exports.py work33 --toolchain "$TOOL33" --formal fc --lean4export export33
python -B -X utf8 controls.py work33 --toolchain "$TOOL33" --formal fc --lean4lean l433 --nanoda nanoda
python -B -X utf8 statement_check.py work33 --toolchain "$TOOL33" --formal fc
```

To repeat the standalone check in the original ABC environment, use

```sh
git clone https://github.com/leanprover-community/mathlib4.git mathlib34
git -C mathlib34 checkout --detach d13f23b723b8a846827a245b89c10fc7d3f11612
(cd mathlib34 && lake exe cache get)
TOOL34="$(cd mathlib34 && lean --print-prefix)"
python -B -X utf8 verify.py work34 --toolchain "$TOOL34" --mathlib mathlib34 --jobs 2 --threads 2 --replay --compact-only
```

The first replay logs are in `work33/proof433` and `work34/proof434`. The Rust export alone requires roughly 1 GB of disk space. Use short paths on Windows. The verification materials are distributed under [Apache 2.0](LICENSE).
