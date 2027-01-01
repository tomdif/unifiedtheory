# A gap test from two slices of one Wilson cube

30 December 2026 (New York) · Proof for review · [Finite records](WILSON_QUARTER_PAIR_RECORDS.md) · [Lean inequalities](UnifiedTheory/Audit/WilsonQuarterPairBounds.lean) · [Replay](scripts/check_wilson_quarter_pair.py) · [Progress](WILSON_MASS_GAP_PROGRESS.md)

## 1. The observable and the implication

Take the ordinary periodic four-dimensional $SU(2)$ Wilson law at one $b>0$, isotropic with all electric sectors included. On a cube of side $s$ divisible by 12, observe the two complete spatial fields at times $0$ and $s/4$. Write $W$ for their joint law and $\pi$ for their common marginal on this same cube. Define
$$
 t=\chi^2(W\Vert\pi\otimes\pi)
   =\int\left(\frac{dW}{d(\pi\otimes\pi)}-1\right)^2d(\pi\otimes\pi).
$$
The following is a sufficient test under the [fractional shift comparison](WILSON_FRACTIONAL_SHIFTS.md#2-the-trace-statement).
$$
 \boxed{\quad t\le .0915\quad\Longrightarrow\quad
    \gamma(c)\ge .09424558/s\quad\text{for all spatial triples }c_i\ge s .\quad}  \tag{1}
$$
Here $\gamma$ is the gap per time step above the Perron state at the **same** coefficient. The test requires no measurement of the Perron eigenvalue, pressure or partition function. It uses the law of two individual slices. The [earlier quarter-clock test](WILSON_QUARTER_CLOCK.md) uses a different joint law.

The statistical inequality below holds at a single finite cutoff. Section 5 gives the additional hypotheses for a selected continuum theory. **The smallness of $t$ on a suitable refining Wilson family is open.** A [bounded version](WILSON_QUARTER_PAIR_RECORDS.md) uses a rough earlier trace bound and tolerates errors in probability.

## 2. An inequality for a positive transfer

Let $Q$ be a real symmetric positive semidefinite transfer in Perron units. Suppose its kernels at positive integer times are nonnegative, its positive eigenvalues $q_i$ have $q_0=1$, and the positive integer powers are trace class. We use finite matrices or continuous kernels on a compact cut space with full-support reference measure and positive thermal diagonal. For the ordinary gauge-projected Wilson transfer use the [finite-box positivity and gluing inputs](WILSON_HALF_SHIFT_AMPLIFICATION.md#2-the-half-shifts-and-their-absolute-bounds). Omit null modes. For an integer $1\le l\le s/2$ let $t$ denote the same divergence for cuts $l$ ticks apart on the ring of length $s$. Put $U=\operatorname{Tr}Q^{2l}-1$. Then
$$
 \boxed{\quad t\le 1/9\quad\Longrightarrow\quad
     U\le\frac{t}{1-t}\quad\text{and, if }4l\ge s,\quad
     U\le\frac{t}{1-t/2} .\quad}                                      \tag{2}
$$
The divergence $t$ controls a trace at twice the **shorter separation** even when this is earlier than the period of the ensemble. The coefficient of $t$ at zero is sharp at $l=s/4$ by [the uniform example](WILSON_QUARTER_PAIR_RECORDS.md#4-what-rare-events-can-hide).

Let $\phi_i$ be real orthonormal eigenfunctions in the reference measure $\mu$. Write
$$
 x_i=q_i^l,\quad y_i=q_i^{s-l},\quad d_i^2=x_i y_i,\quad
 z_i=y_i/x_i,\quad Z=\sum_i d_i^2,\quad
 D(X)=Q^s(X,X),\quad d\pi=(D/Z)d\mu .
$$
In $L^2(\pi)$ use $f_i=\phi_i/\sqrt{D/Z}$. Then $\sum_i d_i^2 f_i(X)^2=Z$ almost everywhere, by the diagonal expansion. This also follows by composing two positive-time kernels and using Parseval. The density $C=dW/d(\pi\otimes\pi)$ is
$$
 C(X,Y)=\frac{Z Q^l(X,Y)Q^{s-l}(X,Y)}{D(X)D(Y)}
       =\sum_{i,j} g_{ij}(X)g_{ij}(Y),\qquad
 g_{ij}=\sqrt{x_i y_j/Z}\, f_i f_j.                                 \tag{3}
$$
For any finite set $I$ containing 0, restrict both indices to $I$ to obtain $C_I$. The partial kernels of the two factors converge in $L^2$, so the products converge in $L^1$. Testing against bounded functions on the two sides with the same function proves $0\preceq C_I\preceq C$ as quadratic forms, first on bounded functions and then by density for $C\in L^2$. In particular
$$
 \|C_I\|_2^2\le\langle C,C_I\rangle\le \|C\|_2\|C_I\|_2,
 \qquad \|C\|_2^2=1+t .                                             \tag{4}
$$
The first inequality follows by summing the quadratic forms on the finitely many $g_{ij}$. Partial kernels may have either sign pointwise.

## 3. Count the coincident products before applying Cauchy

Write $J=I\setminus\{0\}$, $u=\sum_{J} x_i^2$, $v=\sum_J x_i^4$. Use
$$
 R_{ij}=\|g_{ij}\|_2^2=\frac{x_i y_j}{Z}\int f_i^2 f_j^2\,d\pi,
 \qquad h=R_{00},\quad b_i=R_{i0},\quad R_{0i}=z_i b_i .
$$
For $i,j\in J$ set $T_{ii}=R_{ii}$, $T_{ij}=R_{ij}+R_{ji}$ if $i\ne j$. Throughout, $\sum_{i\le j}$ runs over $J$ and counts each unordered pair once.

Squaring the finite expansion gives a sum of squares of Gram entries. Products $g_{ij}$ and $g_{ji}$ are proportional. Their four entries for distinct indices give $(R_{ij}+R_{ji})^2$. In addition, the entries between $g_{00}$ and $g_{ii}$ in the two orders contribute $2z_i b_i^2$. These are disjoint contributions. Thus
$$
 G=h^2+\sum_{i\in J}(1+4z_i+z_i^2)b_i^2
                   +\sum_{i\le j}T_{ij}^2\le\|C_I\|_2^2.            \tag{5}
$$
For the full index set $\sum_j R_{ij}x_j=x_i$, by the thermal diagonal in §2. The sum omitted by truncation is nonnegative. Let
$$
 e=\sum_{i\in I} x_i\Big(x_i-\sum_{j\in I} R_{ij}x_j\Big).
$$
For $0\le\lambda\le1$, weight the zeroth row by 1 and the other rows by $\lambda x_i$. This gives
$$
 1+\lambda u-e\le M_\lambda
 =h+\sum_{i\in J} x_i(\lambda+z_i)b_i
                    +\lambda\sum_{i\le j} x_i x_j T_{ij}.            \tag{6}
$$
For the full countable system one can use (5) and (6) directly by monotone convergence with $e=0$. In fact all $u$ are bounded by the finite trace at $2l$, and along any exhaustion the finite $e$ tend to zero by the row identity.

## 4. Optimize the weighted sum

We prove the finite assertion with $G\le1+t$ and $a=t+2e\le1/9$, $t,e\ge0$. Equivalently one may take $e$ to be any common upper bound for the two losses in (6) at $\lambda=0,1$. Linearity gives the intermediate cases. The desired conclusion is
$$
 u\le \frac{a}{1-(1-d)a},\qquad
 d=0\ \text{always},\qquad d=1/2\ \text{allowed if } x_i^2\le z_i
      \text{ on }J .                                               \tag{7}
$$
The condition holds for $4l\ge s$. In this section $d$ is a scalar choice, distinct from the indexed $d_i$.

Suppose
$$
 (\lambda+z_i)^2\le(1+4z_i+z_i^2)\lambda^2(1-d x_i^2).
$$
Completing squares in (5) against (6), for every $c\ge0$,
$$
 2c(1+\lambda u-e)\le 1+t+
 c^2\left[1+\lambda^2\left(u+\frac{u^2+v}{2}-dv\right)\right].        \tag{8}
$$
Here $\sum_{i\le j}x_i^2x_j^2=(u^2+v)/2$. This count is where keeping the proportional products together matters.

First use $\lambda=1,d=0$, for which the coefficient inequality is immediate. Since $v\le u$, the bracket is at most $(1+u)(1+u/2)$. Take $c=1/(1+u/2)$. Then $(1-t)u/2\le t+2e$, so $u\le1/4$.

Now set $\lambda=1/(1+(1-d)u)$. For $d=0$ we have $\lambda\ge4/5$. For $0\le z\le1$,
$$
  1-\frac{(\lambda+z)^2}{(1+4z+z^2)\lambda^2}
 =\frac{z[4-2/\lambda+(1-1/\lambda^2)z]}{1+4z+z^2}.
$$
The bracket in the numerator is nonnegative. For $d=1/2$ we have $\lambda\ge8/9$, so the bracket is at least $9/8$. The whole expression is then at least $(9/8)z/(1+5z)$, which is at least $x_i^2/2$ when $z=z_i\ge x_i^2$ and $x_i^2\le u\le1/4$. This proves the needed coefficient inequality in both cases.

Use $c=1$ in (8). Since $v\le u^2$, the bracket is at most $1+\lambda^2(u+(1-d)u^2)=1+\lambda u$. It follows that $\lambda u\le a$, giving (7). For (2) use the full sums, or take limits in (8) before the scalar argument. This last order also covers equality at $t=1/9$.

## 5. Return to the Wilson problem

At $l=s/4$ the test gives
$$
 U_{s/2}(s,s,s)\le\frac{.0915}{1-.0915/2}
    =\frac{366}{3817}<.09590 .
$$
Use the last row of the [trace theorem](WILSON_FRACTIONAL_SHIFTS.md#2-the-trace-statement) with $s_0=s$, $a_0=s/2$, $a_1=4s/3$. This proves (1) subject to that comparison. It also supplies $U_j(c)\le e^{-.05089688 j/s}$ for $j\ge s$ and $s\le c_i\le3j/2$. In particular the [ordinary two-cube difference](WILSON_FRACTIONAL_INTERVALS.md#4-an-actual-two-cube-estimate-in-these-intervals) satisfies
$$
 0\le 16\log Z_{\rm cube}(n)-\log Z_{\rm cube}(2n)
         \le 56 e^{-.05089688 n/s}\qquad(n\ge s).
$$
Here $Z_{\rm cube}$ is the unnormalized Wilson partition function. At $n=120s$ the right hand side is less than $.19337$ since $120\cdot .05089688>6$ and $56e^{-6}<.19337$.

For the selected theory use precisely the [sampling, common-limit, projection and selection assumptions](WILSON_FRACTIONAL_SHIFTS.md#7-a-direct-implication-for-the-low-mass-problem), including their validity on the subsequences used and identity of the selected theory. If on infinitely many meshes with $k$ ticks per physical unit there is a successful multiple $s$ of 12 with $s\le Rk$, the resulting selected mass is at least $.09424558/R$. Indeed the same reflected-walk second difference at delay $j$ is bounded for large physical period $P$ by
$$
 e^{-(.09424558/R)j}
       +4 e^{-.05089688(P-2C_*-j-2)/R},
$$
where $C_* k$ bounds the strip width for the fixed walk. Take the mesh limit along the successful family first, then let $P$ increase at fixed $j$. The comparison applies to the auxiliary cubes at the actual bare coefficient of each mesh. This deduction neither constructs the continuum field nor proves the Wilson probability estimate.

## 6. Scope of verification

The [Lean file](UnifiedTheory/Audit/WilsonQuarterPairBounds.lean) checks 25 deductions with the matching [axiom list](scripts/CheckWilsonQuarterPairBounds.lean). Its theorem `finite_transfer` starts with finite normalized spectral data. Use $p(a)=\pi(a)/Z$ in the code, so its `kernel` is $ZC$ and its contracted square is $1+t$. The theorem uses the thermal diagonal and the normalization of each $f_i$. It derives the Gram estimate and the row sums, then proves both bounds in (2). Its ordered sums use weight 1 on the diagonal and $1/2$ elsewhere. The earlier scalar lemmas also apply to truncated sums with errors.

Identifying the spectral data of the Wilson integral, passing to countable sums, propagating the bound and taking continuum limits remain arguments for review. The [rational replay](scripts/check_wilson_quarter_pair.py) checks 576 combinations of finite transfer, period and lag, 2,160 Gram comparisons and the [fixed-coupling constants](WILSON_QUARTER_PAIR_RECORDS.md#6-an-upper-bound-in-the-fixed-coupling-intervals). See the [record](data/wilson_quarter_pair.json). The [comparison in both directions](WILSON_QUARTER_PAIR_RECORDS.md#7-equivalence-after-increasing-the-side-by-a-fixed-factor) uses the bounded variant of the test.

Run from the project root.

~~~sh
python3 -B -W error scripts/check_wilson_quarter_pair.py | diff -u data/wilson_quarter_pair.json -
python3 -B -W error scripts/check_wilson_quarter_pair.py --lean
~~~
