# MathOverflow 431996

[Question](https://mathoverflow.net/questions/431996/a-matrix-inequality) by gondolf, indexed by [Left to Solve](https://lefttosolve.com/p/mo-431996).

* [Lean proof](./MO431996.lean) of the original trace inequality for all finite complex positive semidefinite matrices, including singular cases, and its equality criterion.
* [Direct argument](./Proof.md) using a trace comparison between two resolvents.
* [Sharp factor](./Sharp.md) from Joseph Van Name's comment, with optimality and equality cases. This additional argument is a paper proof.

The standalone file was compiled and replayed using Lean 4.33.1 and Mathlib from the formal-conjectures project. In that environment run

~~~sh
lean -o MO431996.olean MO431996.lean
LEAN_PATH=.:$LEAN_PATH leanchecker -v MO431996
~~~

Both public theorems depend only on propext, Classical.choice and Quot.sound.
