# The sharp area ratio for a triangle in a polynomial lobe

[Original question](https://mathoverflow.net/questions/441947) · [Left to Solve PR #294971](https://github.com/lefttosolve2/open-math-agents/pull/294971) · [Submitted single file](https://github.com/yxchen-leo/open-math-agents/blob/333a0655448c4424c344726694b6b501b7072088/proofs/mo-441947.lean) · [Earlier manuscript](./Proof.md)

The least upper bound is $\rho=W/J$. It satisfies

$$
0.895530951209085040898990814777983 < \rho
  < 0.895530951209085040898990814777984 .
$$

Here $J$ is the integral of $(1-x^2)e^{-Dx^2}$ on $[-1,1]$. The contact and moment equations in the proof determine $D$ and the half-width $W$. No actual polynomial and triangle attain $\rho$. For every admissible ratio and every sufficiently large parameter $A$, a triangle in the proposed family does better.

The submitted proof gives the exact expression, a coarser rational enclosure and the family limit. The supplementary modules prove the narrower enclosure and nonattainment, and relate the normalized statement to a filled triangle in arbitrary coordinates. The planar area module proves the area formulas from two-dimensional Lebesgue measure, using a filled triangle and the entire closed region between the graph and the axis.

For each fixed $A>1$ the maximum within the proposed family really exists. Some integer $1\le n\le 2000\lceil100000 A^4\rceil$ and a centered triangle attain it. This bound serves to establish existence. The exact maximum is strictly below $\rho$ for each fixed $A$ and tends to $\rho$ as $A$ increases without bound.

## Lean files

| File | Result | Main declarations |
|---|---|---|
| [MO441947.lean](./MO441947.lean) | The platform theorem and the exact expression for the supremum. | `OMA.solution`, `Lobe.Dual.sharp_value` |
| [Precision.lean](./Precision.lean) | Rational bounds at spacing $10^{-33}$. | `Lobe.Dual.Precision.precise` |
| [Nonattainment.lean](./Nonattainment.lean) | Strictness of the comparison for any single polynomial. | `Lobe.Dual.Strict.strict_upper`, `Lobe.Dual.Strict.not_attained`, `Lobe.Dual.Strict.eventually_improved` |
| [Geometry.lean](./Geometry.lean) | Both signs of the lobe and any position of the apex, including projection outside the base. | `Lobe.Dual.Geometry.cofinal`, `Lobe.Dual.Geometry.includes`, `Lobe.Dual.Geometry.same_supremum`, `Lobe.Dual.Geometry.strict`, `Lobe.Dual.Geometry.improved`, `Lobe.Dual.Geometry.answer` |
| [PlaneArea.lean](./PlaneArea.lean) | The exact supremum and nonattainment with planar Lebesgue areas and set containment. | `Lobe.Dual.Plane.area_lobe`, `Lobe.Dual.Plane.area_triangle`, `Lobe.Dual.Plane.to_coordinates`, `Lobe.Dual.Plane.from_coordinates`, `Lobe.Dual.Plane.same_ratios`, `Lobe.Dual.Plane.answer` |
| [FixedExponent.lean](./FixedExponent.lean) | An actual maximizing positive exponent and triangle for each fixed parameter, an explicit cutoff, and convergence of these attained maxima. | `Lobe.Fixed.contact_exists`, `Lobe.Fixed.Scaled.supports`, `Lobe.Fixed.Scaled.area`, `Lobe.Fixed.tail`, `Lobe.Fixed.best`, `Lobe.Fixed.posted_eq`, `Lobe.Fixed.same_family`, `Lobe.Fixed.plane_subset`, `Lobe.Fixed.maximum`, `Lobe.Fixed.site_maximum`, `Lobe.Fixed.answer` |

An equality in the integral comparison would make a nonzero polynomial equal a polynomial times a nonconstant Gaussian on an open interval. Differentiating and eliminating the Gaussian would make a polynomial of degree at most $m+n$ equal one of degree $m+n+1$, where $m,n$ are the two degrees. The sharpness proof uses actual triangles in the proposed family.

For existence at fixed $A$, center each horizontal section of the triangle. Write $b=1/(n+A^2)$ and use $y=x\sqrt{1+n/A^2}$. The curve in these coordinates is bounded above by $e^{-y^2}$. Starting at $n_0=\lceil 100000 A^4\rceil$, compressing the optimal Gaussian triangle by the horizontal factor $1-0.370 b$ gives an admissible triangle. The fourth and eighth Gaussian moments bound the normalized area of the lobe between $1-b$ and $1-0.373 b$ times the Gaussian area on the same interval. Thus the competitor at $n_0$ strictly beats every exponent above $2000 n_0$. The remaining optimization is over a finite union of compact sets.

The linked PR contains the single file for the [upstream target](https://github.com/lefttosolve2/open-math-agents/blob/06537fe7f765fbcb41d3d5cb7c632e0e80a3d6f1/statements/mo-441947.lean). These Mathlib versions include the definitions used in that target and replace its proof placeholder with a proof. The additional results in the companion files are separate from the PR. The earlier manuscript and the formal proof can follow different arguments.

## Reproduction

Use Lean 4.33.1 and [Mathlib 0df444a360ea](https://github.com/leanprover-community/mathlib4/tree/0df444a360eaa60ab8c11dca51a86af692955474). From this directory, in a POSIX shell with Lean and the compiled dependencies already on the search path, run the commands below in order.

~~~sh
export LEAN_PATH=".:$LEAN_PATH"
lean -j 1 -o MO441947.olean MO441947.lean
leanchecker -v MO441947
lean -j 1 -o Precision.olean Precision.lean
leanchecker -v Precision
lean -j 1 -o Nonattainment.olean Nonattainment.lean
leanchecker -v Nonattainment
lean -j 1 -o Geometry.olean Geometry.lean
leanchecker -v Geometry
lean -j 1 -o PlaneArea.olean PlaneArea.lean
leanchecker -v PlaneArea
lean -j 1 -o FixedExponent.olean FixedExponent.lean
leanchecker -v FixedExponent
~~~

For example, run the commands in a shell started with `lake env sh` inside the pinned Mathlib project. To inspect axioms, append `#print axioms` followed by a declaration name to a temporary copy of its file and compile it. The listed declarations were checked with the standard axioms `propext`, `Classical.choice` and `Quot.sound`. The local checks included kernel replay of each module.

Prepared by @yxchen-leo with OpenAI Codex. The Lean sources preserve the statement and proof credits. See the [repository license](../../LICENSE) and [notices](../../NOTICE).
