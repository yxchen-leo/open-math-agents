# A fixed Archimedean spiral and the winder both fail to double the cube

This directory supplies Lean proofs for external review by Left to Solve. The entry point is [PublicFinal.lean](PublicFinal.lean). It imports [OpenAI's proof of Schanuel's inequality](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Transcendence/Schanuel.lean#L11-L15) and uses the theorem directly in `Verified.sc`. All references to (SC) below denote that input. [Sources and prior contributions](Sources.md) include the provenance of the real-field descent argument and the existing quadratrix and continued-fraction proofs.

The local check uses Lean 4.34.1 and an external library. The ordinary OMA proof checker at the time of submission restricts imports to a statement module and Mathlib. This directory is a research artifact for independent verification. It has no official checker verdict. The work was prepared with OpenAI Codex (GPT-6).

## Statements submitted for review

In this table $E_0=1$, $E_{j+1}=\exp(E_j)$ and $f_0(a)=a$, $f_{j+1}(a)=2^{f_j(a)}$. Each entry is a theorem in namespace `Verified`. The first two prove the negations of the board targets.

| Board entry | Theorem | Conclusion |
|---|---|---|
| [mo-116925](https://lefttosolve.com/p/mo-116925) | [mo116925](PublicFinal.lean#L21) | $X^3-2$ has constructible coefficients and no constructible root for the fixed spiral. |
| [mo-506172](https://lefttosolve.com/p/mo-506172) | [mo506172](PublicFinal.lean#L23) | The winder misses algebraic numbers even with intersections of two involutes. |
| [mo-488066](https://lefttosolve.com/p/mo-488066) | [mo488066](PublicFinal.lean#L26) | No pair of quadratrix-constructible points has distance $\sqrt[3]{2}$. This instantiates Ethant35's R2. |
| [oeis-a225053](https://lefttosolve.com/p/oeis-a225053) | `a225053` | No $E_n$ with $n\ge1$ is an integer. |
| [oeis-a225064](https://lefttosolve.com/p/oeis-a225064) | `a225064` | The decimal digits of the fractional part of $E_4$ are not eventually periodic. |
| [mo-140261](https://lefttosolve.com/p/mo-140261) | `mo140261` | For each negative integer $a$ and positive $n$, $f_n(a)$ is not an integer. |
| [oeis-a073227](https://lefttosolve.com/p/oeis-a073227) | `a073227` | $E_3$ is transcendental. The Schanuel route was previously reported. |
| [oeis-a159825](https://lefttosolve.com/p/oeis-a159825) | `a159825` | The regular continued fraction of $E_3$ is infinite and not eventually periodic. |

The files contain further theorems for context, including the exact algebraic part of the two constructible fields, algebraic independence over a larger field, eight previously reported consequences and an implication for mo-393261. The [scope notes](Sources.md) distinguish those results from these eight review requests.

## Geometric proof

Write $U(t)=\exp(it)$. For the spiral the extra curve is $tU(t)$ with $t\ge0$. For the winder the curves are $a+B(1-it)U(t)$ with $B=b-a\ne0$ and $t$ real. The argument takes arbitrary allowed intersections. It makes no numerical choice among branches.

Extend a real coordinate field $K$ along the construction, starting from the rationals. Keep rationally linearly independent angles $s_1,\dots,s_r$ in $K$ with their cotangents (zero at a pole), $\operatorname{trdeg}_{\mathbb Q}K\le r$ and $\sqrt[3]{2}\notin K$. Both coordinates of every $U(2s_j)$ are in $K$. Apply (SC) to $2is_j$ to get equality in the transcendence-degree bound.

Three kinds of extension preserve exclusion of the real cube root.

1. For a transcendental $T$, the field $K$ is relatively algebraically closed in $K(T)$.
2. A real extension of degree at most two cannot acquire a root of the irreducible cubic $X^3-2$.
3. If $\cos(Nv)\in K$ for $N>0$, every conjugate of $\cos v$ over $K$ is real by the Chebyshev equation. A real cube root of two in $K(\cos v)$ would be fixed by every embedding over $K$ since the cubic has just one real root. Taking the normalized trace descends it to $K$. Adjoin $\sin v$ by a quadratic step. This handles angles in the rational span of the recorded angles after clearing denominators.

Suppose a construction uses at most $m$ unrestricted real adjunctions, alongside the algebraic steps above, and recovers $m$ new angles independent modulo the previous angles together with their phases. If only $k$ unrestricted steps are transcendental over their respective preceding fields, the final field $L$ satisfies

$$
r+m\le\operatorname{trdeg}_{\mathbb Q} L\le r+k\le r+m.
$$

Thus each unrestricted adjunction was transcendental. This forces the required descent at every step. The induction can extend any previous admissible history, so it can combine the histories of several points without assuming that the exclusion property survives arbitrary composita.

**One curve against a line or circle.** One coordinate of the intersection $z$ determines the other up to a quadratic equation, with the choice of coordinate adapted to vertical lines. For the spiral recover $t$ from $t^2=|z|^2$, then $U(t)=z/t$ unless $z=0$. For the winder recover $t$ from $t^2=|z-a|^2/|B|^2-1$, then $U(t)=(z-a)/(B(1-it))$. This costs at most one unrestricted real for one new angle. An old-span angle gives $z$ directly by angle division.

**Two winders with distinct centers.** At a common point let the parameters be $t,u$, centers $a,c$, and coefficients $B,D$. If either angle lies in the old span, use it directly. With two independent new angles take the two coordinates of $z$ and recover both parameters and phases as above. With one new angle take $t$, so $u$ is in $K(t)$. The squared radii are $|B|^2(1+t^2)$ and $|D|^2(1+u^2)$. Subtracting the circle equations gives a genuine line. Line-circle intersection and phase recovery now suffice.

**Two winders with a common center.** Put $v=t-u$, $b_0=|B|^2$ and $d_0=|D|^2$. If $v=0$ the two curves coincide, which the statement excludes. The two equations imply

$$
(b_0-d_0)t^2+2d_0vt+b_0-d_0(1+v^2)=0,\qquad
U(v)=\frac{D(1-iu)}{B(1-it)} .
$$

The first equation is linear when the squared norms agree and quadratic otherwise. Thus $v$ alone suffices to recover $t,u,U(v)$ up to a quadratic step. Apply the count to $v$ if it is new. Now $t$ is in the field. If its phase still requires a new angle, take $\cos t$ as the single unrestricted parameter and use a square root to obtain $\sin t$.

Finally the distance between any two constructed points requires at most a quadratic extension. Every complex cube root of two has modulus $\sqrt[3]{2}$. This gives both refutations. The main file for these steps is [PublicSpiralResults.lean](PublicSpiralResults.lean), especially the sections `AngleFields`, `WinderParameter`, `WinderIntersections` and `CurveResults`. [PublicCountResults.lean](PublicCountResults.lean) and [PublicSizeResults.lean](PublicSizeResults.lean) prove further consequences.

## Tower proof

For a quick proof over the rationals, apply (SC) at each step to $1,E_1,\ldots,E_{n-1}$. Algebraic independence at the preceding step gives linear independence of the inputs. The inputs and their exponentials lie in the field generated by $E_1,\ldots,E_n$. The lower bound $n$ proves algebraic independence of those $n$ numbers. Eventual decimal periodicity would force rationality. Termination of a regular continued fraction would do the same, and eventual periodicity would give algebraicity of degree at most two.

For $a=-k<0$, $f_1(a)=2^{-k}\in(0,1)$ and $f_2(a)=2^{1/2^k}\in(1,2)$. Write $L=\log 2$. The inputs $L,L f_2(a)$ are linearly independent over the rationals by irrationality of $f_2(a)$. Their exponentials are $2,f_3(a)$. Thus (SC) makes $L,f_3(a)$ algebraically independent. Adjoin $L f_3(a), L f_4(a),\dots$ successively to the input list. After division by $L$ the linear independence at each step follows from the previous algebraic independence over the algebraic numbers. This proves transcendence from height three onward.

[PublicTowerResults.lean](PublicTowerResults.lean) proves stronger simultaneous statements. It appends real inputs to the purely imaginary angle list. Taking real parts preserves the independence test, and the old coordinate field uses exactly the old transcendence degree. The formal proof also handles the precise digit and partial-denominator definitions.

## Reproduction

Use LF line endings, Python 3.10 or later, Lean **4.34.1** and [Mathlib at d13f23b](https://github.com/leanprover-community/mathlib4/tree/d13f23b723b8a846827a245b89c10fc7d3f11612). Set PATH for `lean` and `leanchecker` and LEAN_PATH for the compiled Mathlib and its dependencies. Run from this directory with fresh output directories. The scripts use only the Python standard library.

```sh
python -B review.py
python -B review.py --build check-statements --oma /path/to/oma --compare-only
```

The first command checks the archived sources and reports. The second rebuilds and replays the two modules containing the targets, compiles the original statement templates separately and compares all 17 types. Use [OMA 959c06c](https://github.com/lefttosolve2/open-math-agents/tree/959c06cc11e496b091032f1420cd308f3d1f7dc7) for `/path/to/oma`. The proof modules never import the templates. [Compare.lean](Compare.lean) and [CompareTowers.lean](CompareTowers.lean) read compiled declarations as data and check expression equality, including definitions and constructors, after limited normalization of closed proofs, binder names and a private helper. See the [comparison log](logs/ComparePublic.34.txt). This check concerns the formal statements. The correspondence to the original questions also calls for human review.

For the direct theorem, use [openai/math 0a7d702](https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1). The local build used 5,984 modules in the import closure. 5,969 used the original files and 15 used local proof changes for resource limits. [The input manifest](external/inputs.json) identifies the before/after Git objects, patch hashes and interface checks. All 15 diffs are in [external](external/inputs.json). The import table uses zero-based indices into the sorted module names. A clean sequential rebuild can take many hours and substantial memory.

```sh
python -B prepare_external.py /path/to/math build-oai --adjust --build
export LEAN_PATH="$PWD/build-oai/obj:$LEAN_PATH"
python -B review.py --build check-all --oma /path/to/oma
```

Use `;` as the search-path separator on Windows. Omit `--adjust` to try the original upstream inputs. If using prebuilt objects, prepend their directory to LEAN_PATH and run just the final command. The local results here concern the stated adjusted build.

The four supporting modules passed ordinary per-module `leanchecker` replay. [PublicFinal compiled](logs/PublicFinal.34.txt) and all 39 axiom lists contain only `propext`, `Classical.choice` and `Quot.sound`. [InterfaceReplay.lean](external/InterfaceReplay.lean) reads the full target module, rejects new axioms, incomplete proofs, unsafe and partial declarations, then replays [all 39 theorems](logs/PublicFinal.34.interface.txt) through Lean's kernel against imported public interfaces. The separate attempt at ordinary `leanchecker` on PublicFinal with private dependency data hit a local memory limit. Add `--private-replay` to request this additional pass. The per-module checks trust imported dependencies. A fresh kernel replay of the whole dependency tree is outside the checks claimed here.
