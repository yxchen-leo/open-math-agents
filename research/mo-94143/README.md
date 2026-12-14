# MO 94143 的最优对数下界

[Hedonist 在 MathOverflow 提出的问题](https://mathoverflow.net/questions/94143/useful-lower-bound-on-an-infinite-sum)收录于 [Left to Solve 的 mo-94143](https://lefttosolve.com/p/mo-94143)。取正整数 $s$，空积等于 1，记
$$
 S(s)=\sum_{k=0}^\infty\prod_{\ell=1}^k
 \left[1-(1-2^{-\ell})^s\right].
$$

The [standalone Lean proof](./MO94143.lean) proves convergence and the bound $\log_2 s+1/2$ for every positive integer $s$. The [elementary argument](./四项下界.md) gives the ten rational intervals. [DyadicProfile.lean](./DyadicProfile.lean) proves the exact extremum formula for the optimal constant, the strict $1/(10s)$ margin, and nonconvergence of the offset. See the [proof guide](./倍增公式与最优常数.md).

[ProfileDigits.lean](./ProfileDigits.lean) gives strict rational bounds for both limiting offsets to 20 decimal places. Its [interval estimates](./最优常数的20位小数.md) and finite comparisons are checked in the Lean kernel. An independent Python calculation uses Hermite interpolation.

**Correction.** The tail in the product identity in §1 begins with $1-e^{-s}$. It is $Q(s)$, so the first term of the error estimate in §2 has been corrected accordingly. The Lean proofs above are independent of this identity.

With Lean 4.33.1 and Mathlib revision `0df444a360eaa60ab8c11dca51a86af692955474`, run the following in a POSIX shell in this directory with the project dependencies available.

~~~sh
lake env lean -o MO94143.olean MO94143.lean
lake env sh -c 'LEAN_PATH=.:$LEAN_PATH leanchecker -v MO94143'
lake env sh -c 'LEAN_PATH=.:$LEAN_PATH lean -o DyadicProfile.olean DyadicProfile.lean'
lake env sh -c 'LEAN_PATH=.:$LEAN_PATH leanchecker -v DyadicProfile'
lake env sh -c 'LEAN_PATH=.:$LEAN_PATH lean -o ProfileDigits.olean ProfileDigits.lean'
lake env sh -c 'LEAN_PATH=.:$LEAN_PATH leanchecker -v ProfileDigits'
~~~

## 结论

对每个正整数 $s$，都有
$$
 \boxed{\displaystyle S(s)>\log_2 s+0.62949466975834344088+\frac1{10s}.}
$$
只考察形如 $\log_2 s+c$ 的下界时，**最大的可用常数** $c_*$ 满足
$$
 0.62949466975834344088<c_*<0.62949466975834344089 .
$$
常数 $c_*$ 也是 $S(s)-\log_2s$ 的下极限。上极限 $c^*$ 满足
$$
 0.62951249321033706246<c^*<0.62951249321033706247 .
$$
两者分别是一个连续函数在 $[1,2]$ 上的最小值和最大值。下文给出极值公式和一种独立核验小数界的方法。[Lean 证明导读](./最优常数的20位小数.md)说明形式化中采用的不同估计。

原帖中的 fedja 曾建议考虑 $\log_2 s$。[GitHub 讨论 #162214](https://github.com/lefttosolve2/open-math-agents/issues/162214) 中，sturdy4days 先前已报告另一对全参数估计及本地 Lean 验证，并指出[已合并的 Lean 题面](https://github.com/lefttosolve2/open-math-agents/blob/37f96a4f7249374ead37e516187574b024a998bd/statements/mo-94143.lean)只处理 $s=1$ 的例子。这里考察的是最优统一加法常数和随尺度变化的余项。

## 1. 把问题化为一个周期上的极值

对 $x>0$ 定义
$$
 Q(x)=\prod_{j=0}^\infty(1-e^{-2^j x}),\qquad
 H(x)=\sum_{k=0}^\infty Q(2^{-k}x)
        -\sum_{j=1}^\infty(1-Q(2^j x)),\qquad
 F(x)=H(x)-\log_2x.
$$
乘积收敛且为正。这些级数在正半轴的紧子集上一致收敛，因为
$Q(y)\le 1-e^{-y}\le y$ 且
$1-Q(y)\le\sum_{r\ge0}e^{-2^ry}$。
所以 $F$ 连续。移位一项即得
$$
  H(2x)=H(x)+1,\qquad F(2x)=F(x).
$$
比较有限乘积，设
$$
 P_k=\prod_{\ell=1}^k(1-e^{-s/2^\ell}),\qquad S_0=\sum_{k\ge0}P_k .
$$
每个原级数的非首项至多为 $s/2^k$，这是伯努利不等式的直接推论。因此原级数收敛。由 $1-u\le e^{-u}$ 可得 $S(s)\ge S_0$。又有
$$
 Q(s/2^k)=P_k Q(s),\qquad
 S_0-H(s)=(1-Q(s))S_0+\sum_{j\ge1}(1-Q(2^js))>0.
$$
因此 $S(s)>\log_2s+F(s)$。

## 2. 误差趋于零，并给出全参数余量

写 $y=s/2^\ell$，用 $0\le u=2^{-\ell}\le1/2$ 下的
$u^2/2\le-\log(1-u)-u\le u^2$，得
$$
 e^{-y}(1-e^{-y^2/(2s)})
 \le d_\ell:=e^{-y}-(1-u)^s
 \le e^{-y}y^2/s.
$$
逐个替换有限积中的因子。第 $\ell$ 个因子增大 $d_\ell$ 后，所有 $k\ge\ell$ 的贡献合计至多 $d_\ell(1+y)$。理由是前面各因子不超过 1，且到 $k=\ell+r$ 时，若 $r\ge1$，仅最后一项就不超过 $y/2^r$。故
$$
 0\le S(s)-S_0\le\frac1s\sum_{\ell\ge1}(y^2+y^3)e^{-y}
 \le\frac{8/3+48/7}{s}.
$$
最后一步使用
$y^p e^{-y}\le\frac{p}{1-2^{-p}}\int_{y/2}^y x^{p-1}e^{-x}\,dx$，
对 $p=2,3$ 分别在互不重叠的二进区间上求和。
同时 $S_0\le1+s$ 且 $2^j\ge2j$ 对 $j\ge1$ 成立，故
$$
 0<S_0-H(s)\le
 (1+s)\frac{e^{-s}}{1-e^{-s}}
 +\frac{e^{-2s}}{(1-e^{-2s})^2}.
$$
第一项应用 $1-Q(s)\le e^{-s}/(1-e^{-s})$。第二项用 $1-Q(2^js)\le e^{-2js}/(1-e^{-2s})$ 对 $j\ge1$ 求和。

还可由此看出这里的 $F$ 与 [DyadicProfile.lean](./DyadicProfile.lean) 中的定义一致。把 $S_0$ 记为 $B(s)$。上述乘积恒等式及 $B(s)-H(s)$ 的估计同样适用于正实数。固定 $x>0$，在 $s=2^n x$ 处应用它们，得 $B(2^n x)-n\to H(x)$。另一方面，用 $B(2x)=1+(1-e^{-x})B(x)$ 逐项相减，得到
$$
 B(2^n x)-n=B(x)-\sum_{j=0}^{n-1} e^{-2^jx}B(2^jx).
$$
令 $n\to\infty$ 后在两端减去 $\log_2 x$，正好得到 Lean 所用的级数。

综上，
$$
 S(s)=\log_2s+F(s)+O(1/s).
$$
取 $x_0\in[1,2]$ 为 $F$ 的最小点，对整数 $s_n=\lfloor 2^nx_0\rfloor$，
$F(s_n)=F(s_n/2^n)\to F(x_0)$。因此
$$
 \inf_{s\in\mathbb Z_{\ge1}}\bigl(S(s)-\log_2s\bigr)
 =\liminf_{s\to\infty}\bigl(S(s)-\log_2s\bigr)
 =\min_{1\le x\le2}F(x)=c_*.
$$
同理，极限上确界是 $\max_{[1,2]}F$。二者不同，所以余项没有单一极限。

还可保留显式的正余量。若 $s\ge2$，取 $m=\lfloor \log_2 s\rfloor$ 和 $y=s/2^m\in[1,2)$。只计算第 $m$ 个乘积中最后一个因子的增量，就有
$$
 S(s)-S_0\ge P_{m-1}d_m,\qquad
 P_{m-1}\ge 1-\sum_{j\ge1}e^{-2^jy}\ge 1-\frac1{e^2-1}>\frac56.
$$
由于 $y^2\le s$，且 $y^2e^{-y}$ 在 $[1,2]$ 上递增，利用 $1-e^{-a}\ge a/(1+a)$ 得
$$
 d_m\ge \frac{y^2e^{-y}}{2s+y^2}\ge\frac1{3es}.
$$
因 $5/(18e)>1/10$，结论成立。$s=1$ 时首项 1 已大于所述下界。

## 3. 怎样严格核验小数界

只需在 $[1,2]$ 上工作。定义
$$
 p_j(x)=\prod_{\ell=j}^{5}(1-e^{-2^\ell x}),\qquad
 G(x)=\sum_{j=-13}^{5} p_j(x)-5-\log_2 x .
$$
先给出与程序相互独立的两项解析误差界。

* **截断误差。** 设 $q_0=e^{-64}$。19 个保留乘积各自的误差至多 $q_0/(1-q_0)$。正指标 $j\ge6$ 的全部遗失项绝对值和至多 $q_0/(1-q_0)^2$。负指标 $j=-m\le-14$ 的遗失项至多 $2^{-m(m-1)/2}$，只要取乘积中的 $m$ 个负幂因子即可。由 $e>27/10$ 和等比级数求和可得
$$
 \|F-G\|_\infty\le
 19\frac{q_0}{1-q_0}+\frac{q_0}{(1-q_0)^2}+
 \frac{2^{-91}}{1-2^{-14}} <10^{-24}.
$$
* **插值误差。** 令 $S_r=\sum_{\ell=-13}^{5}2^{r\ell}e^{-2^\ell}$。负指标贡献至多 1，非负指标贡献至多 $\sum_{n\ge1}n^r2^{-n}$。因此 $S_1,S_2,S_3,S_4$ 分别至多 $3,7,27,151$。按四阶导数作用于不同因子的分配，得到
$$
 |p_j^{(4)}|\le S_4+4S_3 S_1+3 S_2^2+6S_2S_1^2+S_1^4\le1081 .
$$
对数项的四阶导数绝对值至多 $6/\log 2<12$，故 $|G^{(4)}|<21000$。
在宽度 $w=b-a$ 的区间上，三次 Hermite 插值的误差至多 $21000w^4/384<55w^4$。这是带重复节点 $a,a,b,b$ 的插值余项公式。插值多项式的四个 Bernstein 系数为
$$
 G(a),\quad G(a)+wG'(a)/3,\quad G(b)-wG'(b)/3,\quad G(b).
$$
Bernstein 基非负且和为 1，故取四个系数的最小下端点和最大上端点，再外扩上述两项误差，便覆盖整个区间。

[certify.py](./certify.py) 仅用整数运算和 Python 标准库。端点单位为 $2^{-160}$，每次乘除均向外取整。先用交错 Taylor 级数的相邻上下界计算 $e^{-x/8192}$，再连续平方。自然对数用 $2\operatorname{arctanh}((x-1)/(x+1))$ 的前 40 项，其中参数绝对值不超过 $1/3$，余项至多 $3^{-80}$。代码同时计算 $G$ 和 $G'$ 的区间，递归二分直至每个区间都通过全局上下界。另用两个有理点给出最小值的上界与最大值的下界。

在本目录运行

~~~text
python certify.py
~~~

输出应为

~~~text
PASS: 173 dyadic intervals, maximum depth 27
0.62949466975834344088 < min < 0.62949466975834344089
0.62951249321033706246 < max < 0.62951249321033706247
~~~

[Lean 证明](./ProfileDigits.lean)用倍增公式和三次多项式余项估计核验同一组小数界，覆盖 131 个子区间。本文的 Hermite 插值计算可作独立复核，Lean 证明不依赖 Python 输出。
