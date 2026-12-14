# Erdős 137 | Primes of exponent one

**Yes.** For each fixed $k$, every sufficiently long block of consecutive positive integers has $k$ distinct primes that occur exactly once in its product. The length bound is independent of the starting point. The formal target uses $(m,m+n]$ with $m>0$. The stronger result includes $m=0$ and permits the primes to be chosen on $k$ different terms.

[中文核验说明](README.zh.md) · [Start here](review.md) · [ABC dependencies](SQUARES.en.md) · [用到哪些 ABC 结果](SQUARES.zh.md) · [Short proof](FIVE.en.md) · [简短证明](FIVE.zh.md) · [中文证明](PROOF.zh.md) · [English proof](PROOF.en.md) · [显式界](EFFECTIVE.zh.md) · [Explicit bounds](EFFECTIVE.en.md) · [Compact proof](proofs/Erdos137.erdos_137.variants.multiple_powerful_factors.lean) · [Core theorems](Suite137.lean) · [Additional theorems](Threshold137.lean) · [Verification records](evidence/checks.md) · [Upstream statement](https://github.com/google-deepmind/formal-conjectures/blob/9097e2f90e66d2f6244209cb1c07f7120d17ec53/FormalConjectures/ErdosProblems/137.lean#L60)

[Three shifts](GAPS.en.md) · [三项窗口](GAPS.zh.md) · [Four shifts](CUBIC.en.md) · [四项窗口](CUBIC.zh.md) · [Related work and other proofs](RELATED.md)

This directory contains the source code and local verification records for [the specified Left to Solve task](https://lefttosolve.com/p/Erdos137.erdos_137.variants.multiple_powerful_factors/agent.txt). The first four arguments use a [proof of integer ABC](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/ABC/Main.lean#L55-L90) by OpenAI. There are also [proofs at a single parameter](SQUARES.en.md) using earlier lemmas of that project. They assume only `propext`, `Classical.choice` and `Quot.sound` in the final dependency closures. Some intermediate theorems explicitly take a finite-exception ABC premise for reuse.

**Explicit version.** Put $U=2^{576000}$, $V=2^{U^{50}}$, $H=2^{V^3}$ and $B=3^H$. For $k\ge1$ a sufficient length is $\max(B,2k\lceil\log_2 k\rceil)$. From $n=B$ onward the minima are exactly $\pi_R(n+1)$ and $\pi_R(n)$ for $m>0$ and $m\ge0$ respectively, where $\pi_R$ counts Ramanujan primes. For $R_k>B$ the least lengths are $R_k-1$ and $R_k$. These conclusions also hold for distinct terms. The [effective argument](EFFECTIVE.en.md) uses the [logarithmic radical bound](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/ABC/Effective/Main.lean#L21-L26) directly.

**Scope.** Any powerful block of length at least three must have right endpoint below $B$. This leaves open whether any such block exists. [Sunay Venkat's Theorem 1.1](https://hexagonmath.org/pdf/2611.00598v1) already gives the zero-offset minimum and its threshold under ABC. See [NOTICE](NOTICE) for source credits. We make no claim to priority.

**Which version uses ABC?** The [compact application](proofs/Erdos137.erdos_137.variants.multiple_powerful_factors.lean) invokes the general integer theorem. [StepClose433](StepClose433.lean) closes the same target using a bound for a small summand. [Pair433](Pair433.lean) uses a square family and an elementary estimate for gaps. Both restricted proofs still rely on substantial work in the ABC project. See the [dependencies of the linked proof](evidence/steps/OriginsComplete.log) and the [comparison by declaration name](evidence/433/NameSets.json).

## What to check first

| Claim | Entry point |
| --- | --- |
| Exact target in 40,648 bytes of application code | [The proof file](proofs/Erdos137.erdos_137.variants.multiple_powerful_factors.lean), `OMA.solution` in the Compact433 environment |
| The compact proof with the original OpenAI sources | `python compact.py work-inputs/CompactNative.lean --standalone`, then follow the 4.34.1 build below |
| $n^{64k}\le 2^n$ suffices for all large $n$ | [Quantitative137.lean](Quantitative137.lean), `E137Proof.Elementary.many` |
| Three-term proof with the merged R2, R2.H1 and R2.H2.R1 files kept intact | [Verbatim433.lean](Verbatim433.lean), `Verbatim137.solution` |
| Exact R1.H2, R2.H2 and R3.H2 in the selected pin | [Audit433.lean](Audit433.lean), `E137Audit.route_one`, `route_two`, `route_three` |
| First three proofs against the original statement | [Platform433.lean](Platform433.lean), [Audit433.lean](Audit433.lean), [AuditPlus433.lean](AuditPlus433.lean) |
| Fourth proof using a quartic identity and elementary prime estimates | [SixRatio137.lean](SixRatio137.lean), [Five137.lean](Five137.lean), [Five433.lean](Five433.lean) |
| Exact minimum and threshold for both offset conventions | [Conclusions137.lean](Conclusions137.lean), [Inclusive137.lean](Inclusive137.lean) |
| Uniform starting offset and distinct terms | [Extensions137.lean](Extensions137.lean), [Positions137.lean](Positions137.lean), [All137.lean](All137.lean) |
| Finite shift estimates and density of terms with simple primes greater than the width | [Cluster137.lean](Cluster137.lean), [Density137.lean](Density137.lean), [FoldMain137.lean](FoldMain137.lean) |
| Fixed width, any prescribed pair of exceptional positions, and joint finiteness iff $a\ge k+2$ for distinct terms | [Joint137.lean](Joint137.lean), [Pell137.lean](Pell137.lean), [Example137.lean](Example137.lean) |
| A uniform sparsity result and the precise H2 from [PR 276861](https://github.com/lefttosolve2/open-math-agents/pull/276861) | [FoldMain137.lean](FoldMain137.lean), `sparse_scales` and `proposed_step` |
| Moving threshold with the second interval of primes, its first jump and the average jump | [Threshold137.lean](Threshold137.lean), [Moving137.lean](Moving137.lean), [Break137.lean](Break137.lean) |
| Why the qualification on large indices is necessary | [Hundred137.lean](Hundred137.lean), [the separate numerical checks](threshold_examples.py) |
| The three new H2 propositions from [PR 277120](https://github.com/lefttosolve2/open-math-agents/pull/277120) | [Center137.lean](Center137.lean) and [Consequences137.lean](Consequences137.lean) |
| Explicit proof using the logarithmic radical bound, with a simpler first cutoff | [Effective137.lean](Effective137.lean), [Effective433.lean](Effective433.lean) |
| Explicit bounds for exceptional pairs at small widths | [ExplicitPair137.lean](ExplicitPair137.lean), [ExplicitFrontier137.lean](ExplicitFrontier137.lean) |
| Elementary prime estimates from weights of period 420 | [Table420.lean](Table420.lean), [Burn420.lean](Burn420.lean), [Theta420.lean](Theta420.lean) |
| Explicit minimum and the transition at the first prime with $3p\ge R_k$ | [ExplicitMinimum137.lean](ExplicitMinimum137.lean), [Edge420.lean](Edge420.lean) |
| Improved sufficient length and instantiation of the original problem | [ExplicitRam137.lean](ExplicitRam137.lean), [ExplicitThreshold433.lean](ExplicitThreshold433.lean) |

There are separate environments to keep identical declaration names apart. The compact file's `OMA.solution` is the seven-shift proof. In `AuditPlus433` that name is the three-term proof, `E137Audit.second_solution` is the seven-shift proof and `E137Audit.third_solution` is the finite-set proof. In `Verbatim433`, `OMA.solution` belongs to @Ciphore's R2.H1, and `Verbatim137.solution` is the final theorem. For 4.34.1 the standalone target under its original name is proved in [Solution137.lean](Solution137.lean). The two explicit applications in `Effective433` and `ExplicitThreshold433` each define their own `OMA.solution`. In `Five433`, `OMA.solution` is the five-shift proof. These environments are checked separately.

## Verification options

* To read results without running Lean, inspect [the output of the Rust checker](evidence/433/ReadbackCompact433.txt), [its proof-object manifest](evidence/433/IndependentCompact433.json), [the exported type comparison](evidence/433/TypeComparison.json) and [the negative controls](evidence/433/controls.json).
* To check the snapshot and source digests, run `python -B -X utf8 evidence.py` from this directory. This is an integrity check. It does not check the mathematical proof objects. In an unbuilt source tree, `--inputs-only` checks the source bundle alone.
* For the independent exact finite calculations, run `python -B -X utf8 threshold_examples.py`. This verifies [the data file](threshold_examples.json) with an integer sieve and factorial valuations. The finite table by itself gives only lower bounds at the indicated indices for unrestricted offsets.
* Run `python -B -X utf8 prime_weights.py` to check all four sets of periodic weights and logarithmic constants by integer and rational arithmetic. The formal arguments verify these inequalities separately.
* To recheck the compact proof without Lean, use [the portable checker instructions](README.kernel.md) with the separate archive containing the positive and negative objects. That archive has its own copy of the scripts and uses a separately built Rust checker. To recreate it, finish the 4.33.1 compact build, the independent Rust check and the export comparison in [the review instructions](review.md), then run `python -B -X utf8 make_capsule.py work33 Erdos137-kernel.zip`. This repacks the two specific exports whose SHA-256 digests are listed in the portable checker instructions. An export in a different order can still be checked separately with the independent checkers below.
* To rebuild from source, use the following instructions. All source-checking scripts here use Python 3.10+ and its standard library. Programs and external libraries must be installed separately. For the main verification you need Git, the official Lean release and a built Mathlib cache. The commands below assume an ordinary shell in this directory. Use short root directories, particularly on Windows. Each work directory should be new and separate from this source tree. These builds use substantial disk space and memory. On a smaller machine use `--jobs 1 --threads 1` and run the checkers sequentially.

### Pinned inputs

| Input | Revision |
| --- | --- |
| [OpenAI math](https://github.com/openai/math/commit/0a7d702ba75db81ba09de7600adeefcd637588c1) | `0a7d702ba75db81ba09de7600adeefcd637588c1` |
| [Left to Solve](https://github.com/lefttosolve2/open-math-agents/tree/cf6301851d11f36de39cf1633e29d82c1e61d1db) | `cf6301851d11f36de39cf1633e29d82c1e61d1db` |
| [Formal Conjectures](https://github.com/google-deepmind/formal-conjectures/tree/9097e2f90e66d2f6244209cb1c07f7120d17ec53) | `9097e2f90e66d2f6244209cb1c07f7120d17ec53` |
| Lean 4.33.1 | `819816b2e0a3bf405af45ae5c7af2491d8f5bee6` |
| Mathlib for Lean 4.33.1 | `0df444a360eaa60ab8c11dca51a86af692955474` |
| Lean 4.34.1 | `5045d0056413266e57c625dcd7c365b10e377c52` |
| Mathlib for Lean 4.34.1 | `d13f23b723b8a846827a245b89c10fc7d3f11612` |

[upstream.zip](upstream.zip) contains the original 507 Lean modules reachable via source imports from `OAI.NumberTheory.ABC.Main`, the dependency manifest, five original Left to Solve files, and a license. No prebuilt Lean objects are used for these 507 modules. Its SHA-256 is `ee568d6d7b57256edf5a1a71d490d121472bffcb2700de80886f07a2ae2c8c82`. To inspect it without Lean, use

```sh
python -B -X utf8 verify.py work-inputs --sources-only
python -B -X utf8 sources.py --cache work-inputs/lts --check
```

[effective.zip](effective.zip) provides 78 additional original modules with SHA-256 `93272c2ed0004931620b95e16b98b2adb8626722073ea99c87eb944d188f204b` for the archive. The effective closure shares 491 of its 569 modules with the first one. [effective_inputs.py](effective_inputs.py) checks both the overlap and source digests. The 585 distinct original modules are all covered by `--sources-only`.

[extract_abc.py](extract_abc.py) records how to re-extract the original files from Git. [build_abc.py](build_abc.py) checks their pinned Git blob IDs and the SHA-256 of the dependency graph. [port433.py](port433.py) gives the compatibility changes for the earlier Mathlib and compiler. It runs after original-source validation. [sources.py](sources.py) verifies the adapted R2 files against their pinned originals. The unmodified R1 and R3 files are also checked in 4.33.1. [PR 276861](PR276861.lean.txt) is included with normalized line endings and the [six related files from PR 277120](PR277120.zip) are included verbatim. All are for separate comparisons only.
## Rebuild with the platform's Lean 4.33.1

Use a clean Formal Conjectures checkout and the Mathlib version from its manifest. For example, with elan and the corresponding Lean release installed, run the following from the unpacked source directory.

```sh
git clone https://github.com/google-deepmind/formal-conjectures.git fc
git -C fc checkout --detach 9097e2f90e66d2f6244209cb1c07f7120d17ec53
(cd fc && lake exe cache get && lake build FormalConjecturesUtil)
TOOL33="$(cd fc && lean --print-prefix)"
python -B -X utf8 verify.py work33 --toolchain "$TOOL33" --formal fc --jobs 2 --threads 2 --replay
```

On PowerShell replace `$TOOL33` with the absolute directory reported by `lean --print-prefix` inside the pinned checkout. The variable must point at the installation containing `bin/lean`, not at elan's shims. On machines without the cache tool, build the pinned Mathlib and FormalConjecturesUtil locally. The verifier checks release commits, Git HEADs, direct Mathlib object availability, dependency hashes and proof axioms.

The formal build reads the original [Erdős statement](https://github.com/google-deepmind/formal-conjectures/blob/9097e2f90e66d2f6244209cb1c07f7120d17ec53/FormalConjectures/ErdosProblems/137.lean) and [ABC statement](https://github.com/google-deepmind/formal-conjectures/blob/9097e2f90e66d2f6244209cb1c07f7120d17ec53/FormalConjectures/Wikipedia/ABC.lean) directly from Git. Their original placeholder values remain in those two upstream modules. We refer to their **types** only. [Compare433.lean](Compare433.lean) and [Platform433.lean](Platform433.lean) check the relevant equalities by reflexivity. The independent exports and replays traverse the proofs to ensure that no placeholder is used.

## Rebuild with the original ABC sources on Lean 4.34.1

```sh
git clone https://github.com/leanprover-community/mathlib4.git mathlib34
git -C mathlib34 checkout --detach d13f23b723b8a846827a245b89c10fc7d3f11612
(cd mathlib34 && lake exe cache get)
TOOL34="$(cd mathlib34 && lean --print-prefix)"
python -B -X utf8 verify.py work34 --toolchain "$TOOL34" --mathlib mathlib34 --jobs 2 --threads 2 --replay
```

The original ABC modules are compiled with `-DautoImplicit=false`. The independent statement of this variant is [Statement137.lean](Statement137.lean), checked against the platform type in the 4.33.1 build. No Formal Conjectures placeholder is imported in the 4.34.1 proof.

In either mode, add `--compact-only` to stop after checking the compact application and the two quantitative lemmas. An interrupted local ABC build can be resumed with `--retry-abc` in the same trusted work directory with unchanged tools and libraries. The default compiles the ABC dependency graph from the beginning. Results appear in `work33/proof433` or `work34/proof434`. The two full builds check 97 and 81 modules respectively besides the ABC dependencies. Their core receipts cover 57 and 45 modules. Both add 14 modules on moving offsets and two modules on further consequences, followed by 7 and 5 modules for the first explicit version, then 14 and 13 for the sharper version, and finally 3 and 2 for the fourth proof. For a trusted completed core build, `--retry-abc --threshold-only` or `--retry-abc --consequences-only` rechecks one extension. Likewise `--retry-abc --effective-only` checks the first explicit proof and `--retry-abc --exact-only` the sharper version. The last option requires the moving-offset and first explicit proofs in that work directory. The five-shift argument can be checked separately after the core build with `--retry-abc --five-only`. See the dependency traces for [4.33.1](evidence/433/FiveRoutes.log) and [4.34.1](evidence/434/FiveRoutes.log). Use `--replay` on each run to generate replay records.

## Independent checking

The `--replay` switch above traverses the constants in the proof bodies and types. It rejects extra axioms and unsafe or partial dependencies, replays the closure into a fresh empty kernel environment, and compares the resulting theorem types. This first replay uses Lean's own kernel. [Routes.lean](Routes.lean) separately checks the characteristic lemmas used by each argument, and checks that the explicit Pell construction does not depend on ABC. The seven-shift and finite-set proofs share the binomial estimate for the low range. [ExplicitRoutes.lean](ExplicitRoutes.lean) inspects dependencies of the explicit version, including the logarithmic radical bound and the elementary prime estimates. The other two checkers use separate implementations.

Use these dedicated clean checkouts. In the table the version numbers refer to the proof compiler, which is also used to build the matching tools. Do not switch compilers based on a checker's default toolchain file.

| Repository | Lean 4.33.1 | Lean 4.34.1 |
| --- | --- | --- |
| [digama0/lean4lean](https://github.com/digama0/lean4lean) | `61ff34ddcc852e9cec61a73f3e688b6b2011b78e` | `0048ed71e784ecb5344de3c056cc415e8564f016` |
| [leanprover-community/batteries](https://github.com/leanprover-community/batteries) for Lean4Lean | `4488d40d070b9700d4d5a6aa342f0d40c31b2a2d` | `f2effa3d803fda822b1f97b806c47cf2adfbcbc2` |
| [leanprover/lean4export](https://github.com/leanprover/lean4export) | `15f6055e299ad5b89345e533cc2192f4cc00f659` | `076e8e57707e813375e8f9da8bf989799ace9680` |
| [ammkrn/nanoda_lib](https://github.com/ammkrn/nanoda_lib) | `7aa17cf6d5aca6a298db935f5a317076db2d1e25` | same |

For example, for the exact target at the 4.33.1 pin, run the following after the full verification. The Rust step uses Cargo and the repository lockfile.

```sh
git clone https://github.com/digama0/lean4lean.git l433
git -C l433 checkout --detach 61ff34ddcc852e9cec61a73f3e688b6b2011b78e
git clone https://github.com/leanprover/lean4export.git export33
git -C export33 checkout --detach 15f6055e299ad5b89345e533cc2192f4cc00f659
git clone https://github.com/ammkrn/nanoda_lib.git nanoda
git -C nanoda checkout --detach 7aa17cf6d5aca6a298db935f5a317076db2d1e25
python -B -X utf8 other.py work33 --toolchain "$TOOL33" --formal fc --lean4lean l433
python -B -X utf8 independent.py work33 --toolchain "$TOOL33" --formal fc --nanoda nanoda --lean4export export33
python -B -X utf8 compare_exports.py work33 --toolchain "$TOOL33" --formal fc --lean4export export33
python -B -X utf8 controls.py work33 --toolchain "$TOOL33" --formal fc --lean4lean l433 --nanoda nanoda
python -B -X utf8 check_proposal.py work33 --toolchain "$TOOL33" --formal fc
python -B -X utf8 check_children.py work33 --toolchain "$TOOL33" --formal fc
python -B -X utf8 statement_check.py work33 --toolchain "$TOOL33" --formal fc
```

[other.py](other.py) adds a dedicated Lake configuration and [ReplayOther.lean](ReplayOther.lean) to the supplied Lean4Lean tree. It reuses a local checkout of the pinned Batteries when available. Otherwise place that revision in `l433/.lake/packages/batteries` first. [independent.py](independent.py) uses lean4export and nanoda. It checks that the requested theorems have proof bodies and that the entire export contains just the three permitted axioms. It asks nanoda to check the declarations and print the root theorem types. Each exported object is about 1 GB. To repeat just the compact check use `--module Compact433` on both scripts. Use `--no-cargo` only with a locally built and trusted nanoda binary already in its release directory.

For the other release use dedicated `l434` and `export34` checkouts pinned as in the table. The same Rust checker can be reused.

```sh
git clone https://github.com/digama0/lean4lean.git l434
git -C l434 checkout --detach 0048ed71e784ecb5344de3c056cc415e8564f016
git clone https://github.com/leanprover/lean4export.git export34
git -C export34 checkout --detach 076e8e57707e813375e8f9da8bf989799ace9680
python -B -X utf8 other.py work34 --toolchain "$TOOL34" --mathlib mathlib34 --lean4lean l434
python -B -X utf8 independent.py work34 --toolchain "$TOOL34" --mathlib mathlib34 --nanoda nanoda --lean4export export34 --no-cargo
```

The 4.33.1-specific checks supplement proof replay.

* [compare_exports.py](compare_exports.py) separately exports the original declaration and compares its type with `OMA.solution`. For these pinned exports the initial 9,770,115 bytes are identical. The remaining type nodes agree as de Bruijn expressions, including binder annotations. The unused positivity hypothesis is labeled `hm` in one and `_hm` in the other. This comparison is intentionally sensitive to changes in the export format or ordering. The Lean type comparison is portable across formats.
* [controls.py](controls.py) runs two negative checks on the original placeholder and one with a permitted axiom removed from the positive Rust check. The companion object archive also tests the original placeholder directly with nanoda.
* [check_proposal.py](check_proposal.py) separately compiles R3 and the complete 197-line reduction proposed in [PR 276861](https://github.com/lefttosolve2/open-math-agents/pull/276861). It checks the H2 type by reflexivity and fills it with `E137Proof.Fold.proposed_step`. Neither the proposed reduction nor the reference comparison is needed by the original proof.
* [check_children.py](check_children.py) checks the Git blob IDs of the six original files from [PR 277120](https://github.com/lefttosolve2/open-math-agents/pull/277120), compiles the three pairs in separate environments and combines their H1 proofs with the H2 proofs here. The three outputs are [R1.H2](evidence/433/LinkR1.json), [R2.H2](evidence/433/LinkR2.json) and [R3.H2](evidence/433/LinkR3.json). Each of these environments has its own `OMA.solution`, a proof of H1 from that PR. Both PRs have proposals called R3.H2.R1. The proposals have different statements.
* [statement_check.py](statement_check.py) runs the [local OMA statement comparison](evidence/433/LocalTypeCheck.json) in isolation. It accepts the complete proof and rejects a separate negative control with $k$ fixed to zero. This has no effect on the import policy.

## Rebuild the separate proofs without the three final modules

[How much of ABC is needed?](SQUARES.en.md) gives the details. Use fresh directories to exclude ABC.Main, Rational.Reduction, Rational.Deduction and all effective modules. The extra proofs are outside the baseline totals above. A smaller job count may suit machines with limited memory.

```sh
python -B -X utf8 verify.py sep33 --squares-only --toolchain "$TOOL33" --formal fc --jobs 1 --threads 1 --replay
python -B -X utf8 check_scale.py sep33 --toolchain "$TOOL33" --formal fc
python -B -X utf8 check_scale.py sep33 --toolchain "$TOOL33" --formal fc --cubic
python -B -X utf8 check_scale.py sep33 --toolchain "$TOOL33" --formal fc --pair
python -B -X utf8 verify.py sep34 --squares-only --toolchain "$TOOL34" --mathlib mathlib34 --jobs 1 --threads 1 --replay
python -B -X utf8 check_scale.py sep34 --toolchain "$TOOL34" --mathlib mathlib34
python -B -X utf8 check_scale.py sep34 --toolchain "$TOOL34" --mathlib mathlib34 --cubic
python -B -X utf8 check_scale.py sep34 --toolchain "$TOOL34" --mathlib mathlib34 --pair
```

Run the two independent checks above again with sep33 and sep34 in place of work33 and work34. The scripts recognize the receipts and select SquareTarget, OneScale, Cubic and Pair. See the individual maps for [4.33.1](evidence/433/Origins.json) and [4.34.1](evidence/434/Origins.json).

For the [submitted reduction](https://github.com/lefttosolve2/open-math-agents/pull/280161) and its local proofs, run the following after the 4.33.1 builds. Only the pilot file imports the general ABC theorem. The linked proof uses the restricted list argument. The scripts also replay the two ordinary files with zero OAI imports.

```sh
python -B -X utf8 check_steps.py work33 --formal fc --toolchain "$TOOL33" --only all --dest my-evidence/steps
python -B -X utf8 check_steps.py sep33 --formal fc --toolchain "$TOOL33" --only ordinary --dest my-evidence/steps
python -B -X utf8 check_steps.py sep33 --formal fc --toolchain "$TOOL33" --only link --dest my-evidence/steps
```

Run the additional [four step checks](evidence/steps/Summary.json) on the files in work33. The general ABC theorem is present on disk there. The recorded dependency audits for the reduction, H2 and Complete also have independent builds in sep33. The latter checks the linked proof with the final three modules physically absent. Only the pilot H1 needs all 507.

```sh
for mod in OMAReductions.R_Erdos137_erdos_137_variants_multiple_powerful_factors_R2_H2_R2 StepRaw433 StepPilot433 StepClose433
do
  python -B -X utf8 other.py work33 --module "$mod" --formal fc --toolchain "$TOOL33" --lean4lean l433 --no-build
  python -B -X utf8 independent.py work33 --module "$mod" --formal fc --toolchain "$TOOL33" --nanoda nanoda --lean4export export33 --no-build
done
```

After all the checks, collect the receipts and regenerate the [bilingual tables](evidence/checks.md).

```sh
python -B -X utf8 evidence.py --build433 work33 --build434 work34 --isolated433 sep33 --isolated434 sep34 --steps433 work33 --dest my-evidence
python -B -X utf8 compare_closures.py work33 --separate sep33 --toolchain "$TOOL33" --formal fc --write my-evidence/433/NameSets.json
python -B -X utf8 -c "from shutil import copyfile; copyfile('evidence/steps/LocalChecks.json','my-evidence/steps/LocalChecks.json')"
python -B -X utf8 evidence.py --dest my-evidence
python -B -X utf8 audit_table.py --dir my-evidence --write
```

The counts reported by the kernel replay, Lean4Lean and nanoda use different conventions for groups of declarations and generated constants. They need not coincide. The records include the individual root names. Checksums concern the specific files from a run. Compiler diagnostics, orderings and elapsed times can vary.
## Left to Solve status

[PR #280161](https://github.com/lefttosolve2/open-math-agents/pull/280161) passed the [official check](https://github.com/lefttosolve2/open-math-agents/actions/runs/49069448757/job/150939357211) and [merged on 14 December 2026](https://github.com/lefttosolve2/open-math-agents/commit/4fc90885df37d73f4af0a443fcf2508494bc82c0). It splits R2.H2 into two inputs. [PR #293620](https://github.com/lefttosolve2/open-math-agents/pull/293620) submits the elementary construction alone. It passed the [official check](https://github.com/lefttosolve2/open-math-agents/actions/runs/49279805981/job/151619375270). See the [submission record](evidence/steps/Submission.json). The small-summand estimate and the compact proof of the original statement still require support for the external dependency.

See [the reduction and its computations](SQUARES.en.md) and the [linked proof](StepClose433.lean). The [earlier local checks](evidence/steps/LocalChecks.json) used the project checker with the reduction present locally. When regenerating the evidence directory, keep both historical JSON records separately.

The [compact application](proofs/Erdos137.erdos_137.variants.multiple_powerful_factors.lean) starts with the exact assigned import and has the exact conclusion

```lean
theorem OMA.solution : type_of% @Erdos137.erdos_137.variants.multiple_powerful_factors
```

It has one extra import, `OAI.NumberTheory.ABC.Main`. The [published import rule](https://github.com/lefttosolve2/open-math-agents/blob/9a8dc50af455ad13954c68bd71639fbe3a478ac5/tools/lint.py#L857-L897) allows only Mathlib after the assigned import. The [recorded local lint result](evidence/compact-lint.json) reports exactly that error. The unmodified ABC source dependencies alone occupy 4,127,582 bytes, well over the ordinary 512 KiB limit. Their original modular sources also use forms outside the one-file rules. A direct concatenation would not meet those requirements. The [request for review](https://github.com/lefttosolve2/open-math-agents/issues/275415#issuecomment-7664801587) links to [the first reproducible snapshot](https://github.com/yxchen-leo/open-math-agents/tree/5414e6f167e009ba5f2a25da146c053a9bc0c185/research/erdos137-abc).

The local checks do not establish acceptance, merger, attribution or novelty review by the site. No nonconforming proof PR was opened as part of this work.

## Scope of the files

* The proof files are the mathematical content. Replays, comparisons, reports and packaging tools are separate from the mathematical dependencies.
* The compact quantitative proof is available as one application file. Its SHA-256 is `084a03259e51231ed207e432d01e59c4482d406ca629962c8f0113913e15ab66`. Its only requirement beyond the usual problem environment is the separately compiled ABC proof.
* The 4.33.1 compatibility conversion changes 169 of the 507 original module texts and 11 of the 78 additional texts for the effective bound. The output includes exactly the same finite-exception ABC statement required by the proof. The 4.34.1 verification uses all 507 unmodified original modules.
* The full source archive contains no credentials, machine-specific caches or executables. The optional local replay archive is separate. For a checkout of this branch, regenerate the exports with the compact build and [independent checkers](README.md#independent-checking).
