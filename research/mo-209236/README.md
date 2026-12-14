# Maximizing the lower bound of a sum of plane waves

[Original question](https://mathoverflow.net/questions/209236) · [Left to Solve PR #292928](https://github.com/lefttosolve2/open-math-agents/pull/292928) · [Submitted single file](https://github.com/yxchen-leo/open-math-agents/blob/45a73ffcb725036278935c6184227a3aeadf02ef/proofs/mo-209236.lean) · [Earlier manuscript](./Proof.md)

For every $N\ge3$ the largest achievable infimum over the plane is $-\sqrt{3}/2$. Three frequencies at angles $0,\pi/3,2\pi/3$ with equal weights $1/\sqrt{3}$ and zero phases attain it. Additional frequencies have distinct directions and zero weights, as allowed in the question.

## Lean files

| File | Result | Main declarations |
|---|---|---|
| [MO209236.lean](./MO209236.lean) | The lower endpoint of the symmetric example and the upper bound for all admissible choices. | `OMA.S_mo_209236.main` |
| [Optimum.lean](./Optimum.lean) | An actual admissible maximizing configuration with exactly the prescribed number of directions. | `HexWave.Example.optimum` |

The formulation uses the infimum for a general trigonometric sum. The symmetric example has a minimum. The construction checks the angle and phase restrictions, injectivity, normalization, and optimality for each $N$ separately.

The linked PR contains the single file for the [upstream target](https://github.com/lefttosolve2/open-math-agents/blob/ad2f25a5117d1c18f7f9d754da91485febc286be/statements/mo-209236.lean). These Mathlib versions include the definitions used in that target and replace its proof placeholder with a proof. The additional results in the companion files are separate from the PR. The earlier manuscript and the formal proof can follow different arguments.

## Reproduction

Use Lean 4.33.1 and [Mathlib 0df444a360ea](https://github.com/leanprover-community/mathlib4/tree/0df444a360eaa60ab8c11dca51a86af692955474). From this directory, in a POSIX shell with Lean and the compiled dependencies already on the search path, run the commands below in order.

~~~sh
export LEAN_PATH=".:$LEAN_PATH"
lean -j 1 -o MO209236.olean MO209236.lean
leanchecker -v MO209236
lean -j 1 -o Optimum.olean Optimum.lean
leanchecker -v Optimum
~~~

For example, run the commands in a shell started with `lake env sh` inside the pinned Mathlib project. To inspect axioms, append `#print axioms` followed by a declaration name to a temporary copy of its file and compile it. The listed declarations were checked with the standard axioms `propext`, `Classical.choice` and `Quot.sound`. The local checks included kernel replay of each module.

Prepared by @yxchen-leo with OpenAI Codex. The Lean sources preserve the statement and proof credits. See the [repository license](../../LICENSE) and [notices](../../NOTICE).
