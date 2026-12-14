# Entropy of a partial circulant matrix times a random bit vector

[Original question](https://mathoverflow.net/questions/176987) · [Left to Solve PR #294562](https://github.com/lefttosolve2/open-math-agents/pull/294562) · [Submitted single file](https://github.com/yxchen-leo/open-math-agents/blob/6eff89e9f38a32014abb8137d4c8989881aaa9a3/proofs/mo-176987.lean) · [Earlier manuscript](./Proof.md)

Let $Y$ be the output on the first $m=\lfloor 10n/\ln n\rfloor$ cyclic rows. With independent uniform input strings and the entropy measured in bits, the main result is $H(Y)\ge n/10$ for every $n\ge2$. The supplemental proof gives $H(Y\mid v)\ge n/10$ as well, where $v$ is the second input string.

For $n\ge2$ the requirement $m<n$ in the question is equivalent to $n\ge22027$. The proof treats smaller sizes too, where sampling more than a period can repeat rows.

## Lean files

| File | Result | Main declarations |
|---|---|---|
| [MO176987.lean](./MO176987.lean) | Unconditional entropy in the submitted statement. | `OMA.solution`, `entropy_all_n` |
| [ConditionalEntropy.lean](./ConditionalEntropy.lean) | Conditional entropy for every size and a reduced row count for large sizes. | `Circulant.Conditional.all_n`, `Circulant.Conditional.fewer_collisions`, `Circulant.Conditional.fewer_rows` |
| [PartialRows.lean](./PartialRows.lean) | The exact onset of the size condition in the source question. | `Circulant.Conditional.cutoff`, `Circulant.Conditional.source` |
| [RealProduct.lean](./RealProduct.lean) | The original real matrix-vector product and invariance of Shannon entropy under the injective cast from integers. | `Circulant.Conditional.real_agrees`, `Circulant.Conditional.real_bound` |

The large-size argument bounds the probability that two independent first inputs give equal outputs for the same second input. The supplementary file reduces the row coefficient from $10$ to $15/2$ when $\ln n>250$. The separate argument in the earlier manuscript with coefficient $2$ is outside the Lean claims.

The linked PR contains the single file for the [upstream target](https://github.com/lefttosolve2/open-math-agents/blob/6babe58d35322c27ea1f1f7f366c61476b2d1619/statements/mo-176987.lean). These Mathlib versions include the definitions used in that target and replace its proof placeholder with a proof. The additional results in the companion files are separate from the PR. The earlier manuscript and the formal proof can follow different arguments.

## Reproduction

Use Lean 4.33.1 and [Mathlib 0df444a360ea](https://github.com/leanprover-community/mathlib4/tree/0df444a360eaa60ab8c11dca51a86af692955474). From this directory, in a POSIX shell with Lean and the compiled dependencies already on the search path, run the commands below in order.

~~~sh
export LEAN_PATH=".:$LEAN_PATH"
lean -j 1 -o MO176987.olean MO176987.lean
leanchecker -v MO176987
lean -j 1 -o ConditionalEntropy.olean ConditionalEntropy.lean
leanchecker -v ConditionalEntropy
lean -j 1 -o PartialRows.olean PartialRows.lean
leanchecker -v PartialRows
lean -j 1 -o RealProduct.olean RealProduct.lean
leanchecker -v RealProduct
~~~

For example, run the commands in a shell started with `lake env sh` inside the pinned Mathlib project. To inspect axioms, append `#print axioms` followed by a declaration name to a temporary copy of its file and compile it. The listed declarations were checked with the standard axioms `propext`, `Classical.choice` and `Quot.sound`. The local checks included kernel replay of each module.

Prepared by @yxchen-leo with OpenAI Codex. The Lean sources preserve the statement and proof credits. See the [repository license](../../LICENSE) and [notices](../../NOTICE).
