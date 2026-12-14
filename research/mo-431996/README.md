# MathOverflow 431996

**Prior work.** The sharp inequality was already proved by Hao-Chung Cheng and Po-Chieh Liu in [*Sharp Tilting Inequalities*, Proposition 5, equation (13)](https://arxiv.org/pdf/2610.39598#page=4), [first posted 29 October 2026](https://arxiv.org/abs/2610.39598). Take their two matrices to be $X^{1+s},Y^{1+s}$ and $\alpha=1/(1+s)$, with $X=CAC,\ Y=CBC$. Since $X+Y=C^2$, their middle factor is $PBP$ on the support of $C$, with $P$ the support projection. As $PX=XP=X$, this compression leaves the trace unchanged. Their result therefore implies the original bound even for singular inputs. The arguments here were developed independently. No priority is claimed for the inequality.

[Question](https://mathoverflow.net/questions/431996/a-matrix-inequality) by gondolf, indexed by [Left to Solve](https://lefttosolve.com/p/mo-431996).

* [Lean proof](./MO431996.lean) of the original trace inequality for all finite complex positive semidefinite matrices, including singular cases, and its equality criterion.
* [Direct argument](./Proof.md) using a trace comparison between two resolvents.
* [Sharp factor](./Sharp.md) from Joseph Van Name's comment, with optimality and equality cases. [Four-page paper proof](./SharpTrace.pdf).

The standalone file was compiled and replayed using Lean 4.33.1 and Mathlib from the formal-conjectures project. In that environment run

~~~sh
lean -o MO431996.olean MO431996.lean
LEAN_PATH=.:$LEAN_PATH leanchecker -v MO431996
~~~

Both public theorems depend only on propext, Classical.choice and Quot.sound.
