# The spectral norm of the finite skew Hilbert matrix

[Original question](https://oeis.org/A076823) · [Left to Solve PR #293679](https://github.com/lefttosolve2/open-math-agents/pull/293679) · [Submitted single file](https://github.com/yxchen-leo/open-math-agents/blob/53785218b04548b87dca1e6f45eeb51a63a82ee6/proofs/oeis-a076823.lean) · [Earlier manuscript](./Proof.md)

For the size-$R$ skew Hilbert matrix $T_R$ with zero diagonal and entries $1/(i-j)$ off the diagonal, the formal proof gives

$$
\lim_{R\to\infty}\frac{R(\pi-\lVert T_R\rVert)}{\log R}=\frac2\pi .
$$

This determines the constant in the asymptotic equivalence in the question.

## Lean files

| File | Result | Main declarations |
|---|---|---|
| [A076823.lean](./A076823.lean) | The submitted existence theorem, with an explicit witness for the constant. | `OMA.solution` |
| [LeadingConstant.lean](./LeadingConstant.lean) | The leading constant and asymptotic equivalent in the theorem statements. | `HilbertEdge.ratio_one`, `HilbertEdge.exact_equivalence`, `HilbertEdge.leading_constant` |

The argument uses a maximum modulus estimate for one inequality and a trial function with a logarithmic phase for the other. The higher-order claims involving Airy zeros in the earlier manuscript are outside the Lean claims.

The linked PR contains the single file for the [upstream target](https://github.com/lefttosolve2/open-math-agents/blob/ad2f25a5117d1c18f7f9d754da91485febc286be/statements/oeis-a076823.lean). These Mathlib versions include the definitions used in that target and replace its proof placeholder with a proof. The additional results in the companion files are separate from the PR. The earlier manuscript and the formal proof can follow different arguments.

## Reproduction

Use Lean 4.33.1 and [Mathlib 0df444a360ea](https://github.com/leanprover-community/mathlib4/tree/0df444a360eaa60ab8c11dca51a86af692955474). From this directory, in a POSIX shell with Lean and the compiled dependencies already on the search path, run the commands below in order.

~~~sh
export LEAN_PATH=".:$LEAN_PATH"
lean -j 1 -o A076823.olean A076823.lean
leanchecker -v A076823
lean -j 1 -o LeadingConstant.olean LeadingConstant.lean
leanchecker -v LeadingConstant
~~~

For example, run the commands in a shell started with `lake env sh` inside the pinned Mathlib project. To inspect axioms, append `#print axioms` followed by a declaration name to a temporary copy of its file and compile it. The listed declarations were checked with the standard axioms `propext`, `Classical.choice` and `Quot.sound`. The local checks included kernel replay of each module.

Prepared by @yxchen-leo with OpenAI Codex. The Lean sources preserve the statement and proof credits. See the [repository license](../../LICENSE) and [notices](../../NOTICE).
