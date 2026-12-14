# How much of ABC is needed?

**One family at one fixed parameter suffices.** The first proof uses the final integer ABC theorem. Two other proofs use the finite-list argument inside the OpenAI project, and skip the final deduction of general ABC. They still depend on most of the deep work.

The [requested result](https://github.com/google-deepmind/formal-conjectures/blob/9097e2f90e66d2f6244209cb1c07f7120d17ec53/FormalConjectures/ErdosProblems/137.lean#L60) only asks that every fixed number of distinct primes of exponent one be available in every sufficiently long block, uniformly in its starting point. The stronger theorems have their own dependencies. In particular, see the [general shift argument](PROOF.en.md) and the [explicit cutoff](EFFECTIVE.en.md).

## 1. Four uses of the deep input

Write $r=\operatorname{rad}(abc)$. For the finite-exception formulation $c\le r^{1+\varepsilon}$ and the logarithmic bound $\log r>(1-\eta)\log c$, the exponents correspond via $1+\varepsilon=1/(1-\eta)$. Keep track of strictness at equality.

| Application | Deep input used | Evidence |
| --- | --- | --- |
| [40,648-byte candidate](proofs/Erdos137.erdos_137.variants.multiple_powerful_factors.lean) | Calls [ABC.abc](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/ABC/Main.lean#L55-L90), with only $\varepsilon=1/239$ needed for the sextic | [Proof terms](evidence/433/TermTrace.json) |
| [Square family](SquareList137.lean) | Exclude lists for $\eta=1/8$ consisting of triples $1+(u^2-1)=u^2$ | [Target](SquareTarget433.lean) and [dependencies](evidence/433/OriginsSquareTarget433.log) |
| [Seven shifts at one scale](OneScale433.lean) | Exclude lists at $\eta=1/9$, then use binomial coefficients | [Dependencies](evidence/433/OriginsOneScale433.log) |
| [Explicit cutoff](Effective137.lean) | Use [Effective.log_radical_bound](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/ABC/Effective/Main.lean#L21-L26) at $\eta=1/9$ | [Dependencies](evidence/433/OriginsExplicitThreshold433.log) |

In the first row, the theorem with a free exponent is passed into a conditional argument, which specializes it internally. Rows two and three start from [Rational.assemble](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/ABC/Rational/Assembly.lean#L132-L159), [finite_obstruction](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/ABC/FiniteObstruction.lean#L16-L17) and related results. The separate rebuild for these applications uses 504 OAI modules. The last row uses a different deep quantitative estimate, with a larger dependency set.

## 2. The square family suffices

Set $u=t+2$ and $T_t=(1,(t+1)(t+3),(t+2)^2)$. These are primitive positive triples. The following identities depend only on the sets of prime factors. They hold even when the two endpoints share the prime 2.

$$
 H(T_t)=2\log u,\qquad
 R(T_t)=\log\operatorname{rad}((u-1)u(u+1)).
$$

Fix $\eta=1/8$. The parameter selection lemma gives a length $\ell$, a height threshold $H_0=P.k^3$ and a separation factor $Q$. The only exclusion needed in [SquareList](SquareList137.lean) says that there is no list of $\ell$ such triples satisfying

$$
 H_i\ge H_0,\qquad R_i\le(1-\eta)H_i,\qquad
 H_j\ge QH_i\quad(i<j).
$$

Suppose arbitrarily large $u$ satisfy $\operatorname{rad}((u-1)u(u+1))^4\le u^7$. They all satisfy the second inequality. At each step choose another such $u$ with height above $H_0$ and above every previous $QH_i$. This is possible since $2\log u$ grows without bound. After $\ell$ choices we have a forbidden list. Thus for all sufficiently large $u$,

$$
 \operatorname{rad}((u-1)u(u+1))^4>u^7.
$$

Write $D(x)=\prod_{p^1\parallel x}p$. Comparing prime exponents gives $\operatorname{rad}(x)^2\le x D(x)$. If $D(x)^8\le t$ for all $x=t+1,t+2,t+3$ and $t\ge 2^{24}$, then
$$
 \operatorname{rad}((t+1)(t+2)(t+3))^{16}
 \le(2t)^{24}t^3\le t^{28},
$$
contradicting the preceding bound. Hence every sufficiently late three-term window contains an $x$ with $D(x)^8>t$. This proves [R2.H2](Reduction137.lean). Use [R2.H1](Polynomial137.lean) and R2 to conclude.

Indeed, when $m>n^{96(k+1)}$ one can pack $k$ disjoint segments, each containing $\lfloor n/(3(k+1))\rfloor$ disjoint three-term windows. If a segment has no prime above $n$ of exponent one, multiply the $D(x)$ from its chosen terms. Counting multiples of small primes gives an upper bound $n^{2n}$, while the windows give a strict lower bound $m^{\lfloor n/(3(k+1))\rfloor/8}$. This is impossible for large $n$. The primes found in different segments are distinct. The polynomial range is precisely where R2.H1 applies. See [Section 2 of the main proof](PROOF.en.md) for rounding and the transfer argument.

**Room in the exponent.** A paper generalization is immediate. Suppose the radical in the preceding display with exponent four is at least $Cu^\alpha$ for sufficiently large $u$, where $C>0$ and $\alpha>3/2$ are fixed. Choose a positive integer $e$ with $3+3/e<2\alpha$. If all three terms have $D(x)^e\le t$, the square of the radical is at most $(t+3)^3t^{3/e}$, contradicting $C^2(t+2)^{2\alpha}$ as a lower bound. Consequently, a bound $u^2\le K\operatorname{rad}((u-1)u(u+1))^{1+\delta}$ for just this family at any single $0<\delta<1/3$ works. This argument does not cover the endpoint $\delta=1/3$.

## 3. One fixed parameter without a prime number theorem

[OneScale433](OneScale433.lean) takes $\eta=1/9$ on all primitive triples at a single choice of parameters. The greedy argument gives a common height bound on triples with $R\le(8/9)H$. In particular there is $L$ such that $c\ge L$ implies $c^{64}\le r^{72}$.

Use the sextic in [Section 1](PROOF.en.md) and put
$Z(x)=\prod_{j\in\{0,1,4,5,6,9,10\}}\operatorname{rad}(x+j)$.
We have $x^6\le34560c$ and $r\le432Z(x)$. For $x\ge2^{2048}$ and $2x\ge L$ we have $c\ge2x\ge L$. Now $34560^{64}432^{72}\le2^{2048}$ gives $x^{383}\le Z(x)^{72}$. Multiply over the $n-10$ possible starting positions. Let $P$ be the product of the individual radicals and let $w$ count the terms with a prime above $n$ of exponent one. Each term occurs at most seven times. By the [upper bound](ExplicitHigh137.lean),
$$
 m^{383(n-10)}\le P^{504}
 \le(32768^n m^{3n+2w})^{126}
 \le m^{379n+252w}.
$$
This uses $n\ge61280,\ m\ge2^{2048},\ 2m\ge L,\ n^2<4(m+n)$. Comparing exponents gives $4n-3830\le252w$, hence $n\le64w$. The assumptions hold whenever $n$ is large enough and $m+n>n^2$. Use binomial coefficients for the remaining range. If $n^{64k}\le2^n$ and $n\ge2$, then $64k\le n$, so we can choose $k$ primes. This proof allows $k$ to grow with $n$.

## 4. The submitted fixed-window reduction

[Reduction PR #280161](https://github.com/lefttosolve2/open-math-agents/pull/280161) splits off an estimate on primitive triples and an arithmetic construction. Here H1 and H2 are the two new steps. The notation R2.H1 still refers to the earlier polynomial-height theorem.

* [H1](proofs/Erdos137.erdos_137.variants.multiple_powerful_factors.R2.H2.R2.H1.lean) asks for $c^3\le\operatorname{rad}(abc)^5$ for primitive $a+b=c$ with $a^5\le c$ and $c$ sufficiently large. One direct proof takes $\varepsilon=2/3$. The [list proof](StepList433.lean) uses only lists satisfying $a^5\le c$ at $\eta=2/5$, with the same greedy argument as above. If $a>b$, then $a\ge2$, so $c<2a\le a^5\le c$, impossible. This justifies the upstream ordering convention $a\le b$.
* [H2](proofs/Erdos137.erdos_137.variants.multiple_powerful_factors.R2.H2.R2.H2.lean) uses integer arithmetic. Put $x=t+1$ and divide the three terms of
  $$
  432(x+5)+x(x+4)^3(x+9)^2=(x+10)(x+6)^3(x+1)^2
  $$
  by the gcd $g$ of the summands to obtain $a,b,c$ in that order. Write $f(X)=X(X+4)^3(X+9)^2$. Since $f(-5)=80$, we get $g\mid432\cdot80=34560$. Hence $t^6\le x^6\le34560c$. For $x\ge34560\cdot864^5$ we have $a\le864x$, giving $a^5\le c$ and $t\le c$. Set $s=\{x,x+1,x+4,x+5,x+6,x+9,x+10\}$ and $Z=\prod_{y\in s}\operatorname{rad}(y)$. Since $\operatorname{rad}(432)=6$, we have $\operatorname{rad}(abc)\le6Z$.

[The reduction](reductions/Erdos137.erdos_137.variants.multiple_powerful_factors.R2.H2.R2.lean) gives $h=11$ and $e=48$. If $D(y)^{48}\le t$ throughout the window, then for $t\ge2^{336}$,
$$
 Z^{96}\le((2t)^{48}t)^7=2^{336}t^{343}\le t^{344},\qquad Z^{12}\le t^{43}.
$$
On the other hand, the two hypotheses give $t^{18}\le K Z^5$ with $K=34560^3\cdot6^5$. Taking twelfth powers yields $t^{216}\le K^{12}t^{215}$, contrary to $t>K^{12}$. This proves R2.H2. Apply R2.H1 and R2 to conclude.

[The linked proof](StepClose433.lean) uses the list version of H1. The three individual proof files follow the platform convention of naming their result `OMA.solution`. [The script](check_steps.py) checks them in separate environments and renames only the arithmetic result to `E137Proof.TripleStep.arithmetic` when linking it to R2.H1. [The replay records](evidence/steps/steps.json) distinguish the reduction, arithmetic, H1 via ABC and the complete linked result via lists. Both H1 proofs require external imports. The reduction and arithmetic step alone cannot close the original problem on the platform.

## 5. What the dependency counts mean

Starting from the single root `OMA.solution` on Lean 4.33.1, the [original candidate](evidence/433/OriginsCompact433.log) imports 507 OAI modules. Of these, 477 contribute 12,846 reachable declarations. The [square-family proof](evidence/433/OriginsSquareTarget433.log) imports 504, of which 474 contribute 12,833 declarations. The total number of declarations also depends on downstream mathematics. Reusing the polynomial-height theorem increases the overall count in the square-family proof.

These counts measure dependencies of specific proofs. They do not settle questions of logical equivalence. The final general ABC theorem can be avoided, but most of the underlying argument is still used. Removing the three modules does not make these applications admissible under the single-file rules.

The separate builds omit `OAI.NumberTheory.ABC.Main`, `Rational.Reduction`, `Rational.Deduction` and every module of the effective proof. The [dependency inspector](Origins137.lean) also checks proof bodies for `Rational.assemble` and `finite_obstruction` and excludes both general ABC conclusions, `sorryAx` and the upstream conjecture itself. See [4.33.1 counts](evidence/433/Origins.json), [4.34.1 counts](evidence/434/Origins.json) and [reproduction commands](README.md).

## 6. Two applications on individual families of triples

The [four-shift proof](CUBIC.en.md) takes $1+(2t+1)(t+2)^2=(t+1)^2(2t+5)$ at $\eta=1/30$. When $m^2<n^5$ the quotient $d$ in $p^2 d$ distinguishes the primes $p>n$ whose squares divide a term in the interval. Four shifts handle the rest.

The [three-shift proof](GAPS.en.md) uses $1+(u^2-1)=u^2$ at $\eta=1/64$. Fix $h>0$. For $p>n$ such that $p^2a,(p+h)^2b$ lie in the same interval of length $n$, the difference $a-b$ strictly decreases with $p$. This extends the elementary range to $m^4<n^{13}$. Both proofs dispense with the prime number theorem and R2.H1.

## 7. Comparing the names one by one

The [comparison program](compare_closures.py) imports each application separately and traces the types and bodies of constants reachable from the specified root. It retains the exact components of each Lean name supplied by an OAI module, distinguishing numeral components from strings, and its declaration kind. The reporting module is recorded separately.

The [4.33.1 results](evidence/433/NameSets.json) give the same 12,846 OAI names for the compact proof and the general ABC theorem. The square, seven-shift, four-shift, three-shift and linked applications using finite lists all reach the same subset of 12,833 names. The 13 omitted names include the general conclusion, the constant variant and the last steps leading to them. The closure of `finite_obstruction` alone contains 11,771 OAI names.

One name has a different reported source module. `OAI.NumberTheory.ABC.Witt.Jet.congr_simp` comes from `Witt.JetBasic` in the general environment and from `Decoder.Transfer` in the restricted builds. Matching names and kinds do not establish byte-for-byte identity of proof terms. Each proof is replayed separately.
