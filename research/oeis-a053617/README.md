# The generating function for permutations avoiding 1234 and 1324

[Original question](https://oeis.org/A053617) · [Left to Solve PR #294216](https://github.com/lefttosolve2/open-math-agents/pull/294216) · [Submitted single file](https://github.com/yxchen-leo/open-math-agents/blob/1c880d48cbc41c01a71642285324dbd5379a244b/proofs/oeis-a053617.lean) · [Earlier manuscript](./Proof.md)

Let $a_n$ count the permutations of length $n$ avoiding both patterns. The sequence is not P-recursive. Its ordinary generating function $F(X)=\sum_{n\ge0}a_n X^n$ is not D-finite.

In fact, over any field $K$ of characteristic zero, a linear combination $\sum_{i=0}^r p_i(X) F^{(i)}(X)$ with $p_i\in K[X]$ and $p_r\ne0$ cannot even be a polynomial.

## Lean files

| File | Result | Main declarations |
|---|---|---|
| [A053617.lean](./A053617.lean) | The avoidance definition and the impossibility of a rational polynomial recurrence. | `OMA.S_oeis_a053617.main` |
| [Generating.lean](./Generating.lean) | Eventual recurrences and the direct formal power series formulation over fields of characteristic zero. | `A053617.no_eventual_recurrence`, `A053617.no_polynomial_rhs`, `A053617.not_d_finite` |

Taking coefficients of a hypothetical differential equation yields a recurrence for all sufficiently large indices. A rational linear functional can preserve a chosen nonzero coefficient. Evaluating at a suitable integer then certifies that the recurrence is nontrivial.

The linked PR contains the single file for the [upstream target](https://github.com/lefttosolve2/open-math-agents/blob/a5813c67a6761beba8f09a24fea851245583b759/statements/oeis-a053617.lean). These Mathlib versions include the definitions used in that target and replace its proof placeholder with a proof. The additional results in the companion files are separate from the PR. The earlier manuscript and the formal proof can follow different arguments.

## Reproduction

Use Lean 4.33.1 and [Mathlib 0df444a360ea](https://github.com/leanprover-community/mathlib4/tree/0df444a360eaa60ab8c11dca51a86af692955474). From this directory, in a POSIX shell with Lean and the compiled dependencies already on the search path, run the commands below in order.

~~~sh
export LEAN_PATH=".:$LEAN_PATH"
lean -j 1 -o A053617.olean A053617.lean
leanchecker -v A053617
lean -j 1 -o Generating.olean Generating.lean
leanchecker -v Generating
~~~

For example, run the commands in a shell started with `lake env sh` inside the pinned Mathlib project. To inspect axioms, append `#print axioms` followed by a declaration name to a temporary copy of its file and compile it. The listed declarations were checked with the standard axioms `propext`, `Classical.choice` and `Quot.sound`. The local checks included kernel replay of each module.

Prepared by @yxchen-leo with OpenAI Codex. The Lean sources preserve the statement and proof credits. See the [repository license](../../LICENSE) and [notices](../../NOTICE).
