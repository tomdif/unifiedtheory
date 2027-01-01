# Recovering the Wilson trace by repeating the same modified step

31 December 2026 (New York) · Proof for review · [Progress](WILSON_MASS_GAP_PROGRESS.md) · [One-box comparison](WILSON_SEAM_CONTRAST.md) · [Endpoint estimates](WILSON_SEAM_ENDPOINTS.md) · [All couplings](WILSON_INTERIOR_RING_BOUND.md) · [Mean differences](WILSON_INTEGRATED_RING_RESPONSE.md) · [Fixed slices](WILSON_FIXED_SLICE_MARGINALS.md) · [Checks](scripts/check_wilson_repeated_steps.py) · [Record](data/wilson_repeated_steps.json) · [Lean](UnifiedTheory/Audit/WilsonRepeatedSteps.lean)

**Follow-up.** The [comparison throughout the interval](WILSON_INTERIOR_RING_BOUND.md) bounds $D_k(g)$ on every modified ring. The [absolute estimate](WILSON_INTEGRATED_RING_RESPONSE.md) takes the largest mean difference over the repeat counts inside the integral. [Prescribing the single-slice marginals](WILSON_FIXED_SLICE_MARGINALS.md) gives a second sufficient test at the inverse-volume scale under a short pressure bound. The four-repeat threshold below remains open.

The [new thresholds](WILSON_JOINT_SHIFT_MOMENTS.md#5-certified-propagation-and-thresholds) permit $.003071$ at four repeats with two varied directions. The [mixture comparison](WILSON_SLICE_MIXTURES.md) preserves the endpoint values up to the displayed lower-end error. For three varied directions see its [weak-step estimate](WILSON_SLICE_COVARIANCE.md).

## 1. Two means at the same coefficient

Take the periodic $SU(2)$ Wilson torus with all electric sectors. Fix an even $N$, $m=N/2$, spatial periods $2N$, $S=(2N)^3$ and bare half-trace coefficient $b>0$. The time period is $kN$, where $k$ is a positive integer. On **every** step starting at $0,m,2m,\ldots,(2k-1)m$ put coefficient $g$ on all three temporal plaquette orientations. Every other coefficient stays at $b$. Let $M_k(g)$ denote the expected half-trace of a temporal plaquette on any one of those steps. These means refer to a single lattice spacing and spatial size.

Write $Q=T/\lambda$ for the ordinary transfer normalized at its Perron root, $z(t)=\operatorname{Tr}Q^t$ and $Y(t)=\log z(t)$. Define
$$
      I_k(r,s)=N^3\int_r^s [M_1(g)-M_k(g)]\,dg .
$$
For every $k\ge2$ we have the exact formula
$$
 \boxed{\displaystyle
       48 I_k(0,b)=Y(N)-\frac{Y(kN)}{k},\qquad
       (1-1/k)Y(N)\le 48 I_k(0,b)\le Y(N).}                       \tag{1}
$$
Thus the finite-period error in estimating $Y(N)$ is at most a fraction $1/k$ of $Y(N)$, with no assumption on the gap. The earlier [three-mean calculation](WILSON_SEAM_CONTRAST.md#5-an-approximation-with-a-two-sided-error) kept only two altered steps on the long ring. Repetition permits a comparison of just two means, with the same $g$ everywhere it is varied.

For $b\asymp\log N$, either of the following choices gives
$$
  \boxed{\displaystyle
        48 I_k(r,s)=Y(N)-\frac{Y(kN)}{k}+o(1)
                                  \quad\text{uniformly in }k\ge2.} \tag{2}
$$

* Use $r=N^{-3/4}$ and $s=b$. This version needs only the finite transfer identities and the elementary spatial crossing and spin estimates used below. It requires no reference cube or opposite-slab hypothesis.
* Use $r=b\log(2b)N^{-3/4}$ and $s=b-w_N$, where $w_N=b^{\gamma/2}N^{1/80}/\sqrt S$. This uses the [corrected swap estimate](WILSON_SWAP_CORRECTION.md#1-a-gain-beyond-the-uncorrected-comparison) at the lower end and the [conditional fluctuation hypotheses](WILSON_SEAM_FLUCTUATIONS.md#1-part-of-the-signed-integral-can-be-evaluated) at the upper end, including S1, $128\mid N$ and bounded short pressure. Either change of endpoint can also be used separately with its own inputs.

In particular under bounded short pressure **any** $k=k_N\to\infty$ recovers $Y(N)$ to $o(1)$. At fixed $k=4$ the original numerical allowance still suffices. [Section 5](#5-the-original-two-varying-directions) gives the direct version for two varying directions at $.002903$. The following are four separate sufficient conditions on $\limsup_{\rm mesh} I_k(r,s)$, with the transfer and continuum qualifications in §4.

| $k$ | Allowance | Target for $z(N)-1$ | Selected mass bound |
|---|---|---|---|
| $2$ | $.0018376$ | $.097382$ | $.02726/P_*$ |
| $2$ | $.0018345$ | $.09720$ | $.08376/P_*$ |
| $4$ | $2903/1500000$ | $.097382$ | $.02726/P_*$ |
| $4$ | $2898/1500000$ | $.09720$ | $.08376/P_*$ |

**Open problem.** None of the four allowances has been proved for these Wilson means along refinement. The identities do not give a pointwise sign for $M_1-M_k$.

## 2. Exact cancellation of the extensive free energy

Let $T_g$ be the modified one-step transfer with the same ordinary spatial half weights as $T$, and let
$$
      A_g=T^{(m-1)/2}T_g T^{(m-1)/2},\qquad
      H_g=A_g/\|A_g\|_2 .
$$
Norms of operators in this note are Schatten norms, with $\|\cdot\|_\infty$ the operator norm. Use the [positive transfer and gluing identities](WILSON_WEAK_PURITY.md#1-which-quantity-approaches-one). The fractional powers join inside each trace to give integer ordinary lengths. In particular the ring partition $Z_k(g)=\operatorname{Tr} A_g^{2k}$ uses exactly $2k$ altered steps. Direct differentiation gives $\partial_g\log Z_k=6k S M_k(g)$ by the translations through $m$ ticks and spatial symmetries. No commutation between $T_g$ and $T$ was used.

Consider
$$
   D_k(g)=\log Z_1(g)-\frac{\log Z_k(g)}k
          =-2\log\|H_g\|_{2k}.
$$
If $p_i$ are the squared eigenvalues of $H_g$, they are nonnegative and sum to one. Thus $D_k=-(1/k)\log\sum_i p_i^k$. In particular $D_k\ge0$. We have
$$
               48 I_k(r,s)= D_k(s)-D_k(r)                         \tag{3}
$$
since $6S=48N^3$. At $g=0$, $T_0$ is a nonzero rank-one operator, so $D_k(0)=0$. At $g=b$, $A_b=T^m$, so the Perron factors cancel and $D_k(b)=Y(N)-Y(kN)/k$. The spectrum of $Q$ is in $[0,1]$ and includes one. This proves (1).

For fixed $N$ the limit of $48 I_k(0,b)$ as $k\to\infty$ is exactly $Y(N)$. Even without a pressure assumption one may take $k=N^4$ for absolute error $O(b/N)$ on the refining boxes. Indeed the kernel bound $T(X,Y)\le e^{3bS}a(X)a(Y)$ and the trial-vector bound $\lambda\ge e^{-3bS}\|a\|^2$ of the [one-box proof](WILSON_SEAM_CONTRAST.md#5-an-approximation-with-a-two-sided-error) give $\operatorname{Tr}Q^2\le e^{12bS}$ by the squared kernel integral. Hence $0\le Y(kN)/k\le12bS/k$. Under the short pressure input $Y(N)=O(1)$, the simple relative bound in (1) suffices.

## 3. Estimates independent of the number of repeats

For the elementary lower cutoff let $Z(g,h)$ be the two-step partition on the short ring, with all three orientations varied as in the [endpoint argument](WILSON_SEAM_ENDPOINTS.md#3-the-first-field-dependent-term-with-all-three-directions-varied). By gluing it is $\langle A_g,A_h\rangle_{\rm HS}$. Since $H_0$ is a rank-one orthogonal projection we have
$$
       \|H_r\|_{2k}\ge\|H_r\|_\infty\ge
                    \langle H_r,H_0\rangle_{\rm HS}>0 .
$$
Consequently
$$
 \begin{aligned}
    0\le D_k(r)&\le\log\frac{Z(0,0) Z(r,r)}{Z(0,r)^2}\\
       &=6S\int_0^r[\mu^{(3)}(g,r)-\mu^{(3)}(g,g)]\,dg
        \ \le\ C S(r^4/b+r^6).                                    \tag{4}
 \end{aligned}
$$
The differentiation is the same as in (3) with the second coefficient held at $r$ in the mixed term. For the last inequality use (6)–(8) of the endpoint argument. There the opposite coefficient appears only in the exterior probability measure, and the spatial crossing bound holds uniformly at $h=r$ and $h=g$. At $r=N^{-3/4}$ this is $O(1/b+N^{-3/2})$. This argument also works at any $r=o(b^{1/4}N^{-3/4})$.

For the larger lower cutoff put $P_r=\operatorname{Tr}H_r^4=\sum_i p_i^2$. Since $\max_i p_i\ge P_r$,
$$
        0\le D_k(r)\le-\log\max_i p_i\le-\log P_r .
$$
Apply [the corrected swap inequality (1)](WILSON_SWAP_CORRECTION.md#1-a-gain-beyond-the-uncorrected-comparison) with $L=N/2$, its $V=S$, $B=\sqrt b$ and $r=b\log(2b)N^{-3/4}$. This tends to zero as a coupling, so it fits the required interval $[0,.7453]$ for large $N$. The size condition is satisfied since $N$ exceeds any fixed power of $b$. For some fixed $\epsilon>0$ the resulting error is
$$
         D_k(r)\le C S r^4 B^{-8-\epsilon}
                       \le C' b^{-\epsilon/2}\log^4(2b)=o(1).       \tag{5}
$$
This use of the swap bound concerns rank concentration alone. No control on the direction of the top eigenvector is necessary.

At the upper end use only the short ring. Put
$$
       C(s,b)=\log\frac{Z(s,s) Z(b,b)}{Z(s,b)^2}
                 =-2\log\langle H_s,H_b\rangle_{\rm HS} .
$$
By [the signed upper estimate (11)](WILSON_SEAM_ENDPOINTS.md#5-joining-the-two-bounds-and-the-open-estimate), $0\le C(s,b)\le N^{-.001+o(1)}$ for $b-w_N\le s\le b$. For every $k$,
$$
 \begin{aligned}
   |\|H_s\|_{2k}-\|H_b\|_{2k}|
       &\le\|H_s-H_b\|_2\\
       &=\sqrt{2(1-e^{-C(s,b)/2})}\le\sqrt{C(s,b)} .
 \end{aligned}                                                     \tag{6}
$$
Since $D_k(b)\le Y(N)=O(1)$ at fixed reference, the norm at $b$ is bounded below uniformly in $k$, and so is the norm at $s$ for large $N$. The logarithm is Lipschitz on this range. Hence $|D_k(s)-D_k(b)|\le N^{-.0005+o(1)}$ uniformly. Only the original short ring has been used for the concentration input. Combining (3)–(6) proves (2).

## 4. Why four repeats preserve the allowance

Here is a threshold at any fixed $k\ge2$. For $0<u<1$ put
$$
           d_k(u)=\log(1+u)-\frac{\log(1+u^k)}k .
$$
We claim that
$$
      D_k(b)\le d_k(u)\quad\Longrightarrow\quad z(N)-1\le u .       \tag{7}
$$
Let $x=1/z(N)$ be the largest of the probabilities $p_i$ at $b$ and $y=1/(1+u)$. We have
$$
   y^k+(1-y)^k\le \sum_i p_i^k
       \le\min\{x^{k-1},\, x^k+(1-x)^k\}.
$$
The first upper bound uses $p_i\le x$ and the second merges all entries except one maximum. The left side is strictly greater than $2^{1-k}$ since $y>1/2$. Thus $x>1/2$ and monotonicity of $v^k+(1-v)^k$ there gives $x\ge y$. This proves (7) and extends the [two-repeat purity calculation](WILSON_FRACTIONAL_SHIFTS.md#6-from-two-cubes-to-the-trace-input). The spectral bound is sharp among probability lists by the two-entry case.

For each allowance $a$ in §1 the rational calculation gives
$$
             48a+3\cdot10^{-6}<d_k(u).
$$
Indeed a lower bound for $\log(1+u)$ is its alternating sum through degree six, and an upper bound for $\log(1+u^k)$ is the alternating sum in $u^k$ through degree three. For $u=.097382$ and $k=4$ the certified slack exceeds $8\cdot10^{-6}$. Thus $\limsup I_k(r,s)\le a$ would yield the strict finite comparison needed in (7) for all sufficiently fine meshes, since the errors in (2) tend to zero.

Use one physical length $N/D_{\rm mesh}\to P_*>0$ along the common coefficient sequence at every sufficiently large fixed reference, taking refinement first. The [sector comparison and reconstruction](WILSON_SHIFTED_SECTORS.md#5-what-this-changes-for-the-sign-test) then give the selected mass bounds in §1 under their stated hypotheses. The construction and selection of a continuum theory remain separate requirements.

The advantage over an upper bound based on a deleted boundary vector is that an arbitrarily long repetition recovers the trace without the unknown overlap penalty. At four repeats the open inequality compares only the rings of periods $N$ and $4N$. Even the sign of the difference at one prescribed interior coupling would not settle the required size of its integral.

## 5. The original two varying directions

There is also a direct version of (2) at the original allowance $.002903$. In each ring vary only directions two and three on each marked step, keeping direction one at $b$ everywhere. Denote the mean of one changed plaquette by $M_k^{(2)}(g)$, and write $I_k^{(2)}$ for the integral in §1 with these means. In particular $M_1^{(2)}(g)=\mu^{(2)}(g,g)$ in the original two-step notation. With $v_N=N^{-3/2}/b$ and $s=b$,
$$
 \boxed{\displaystyle
    32 I_k^{(2)}(v_N,s)
           =Y(N)-Y(kN)/k+O(1/b)\qquad (b\asymp\log N).}            \tag{8}
$$
This holds uniformly for $k\ge2$. The same result holds for $s=b-w_N$ under the extra upper endpoint assumptions. In particular, under the sector and reconstruction inputs, the following **open** estimate suffices for selected mass at least $.02726/P_*$,
$$
 \boxed{\displaystyle
      \limsup_{\rm mesh} N^3\int_{v_N}^{b}
           [M_1^{(2)}(g)-M_4^{(2)}(g)]\,dg\le .002903 .}            \tag{9}
$$
The smaller allowance $.002898$ gives $.08376/P_*$. This follows from the last two rows of §1 because $32(.002903)=48(2903/1500000)$ and likewise for $2898$.

**Proof.** Let $D_k^{(2)}$ use the new partition functions. Formula (3) now has factor $4S/N^3=32$. At $b$ the two experiments coincide. At zero the modified step can be compared pointwise with the step deleted in all three directions. By [the twisted cycle calculation (6)–(7)](WILSON_SEAM_CONTRAST.md#4-leaving-a-complete-direction-at-full-strength), their kernel ratio lies between $J_b^S(1-\delta)^M$ and $J_b^S(1+\delta)^M$, where $M=(2N)^2$, $\delta=9b^{3/2}\exp[-(2N-2)/(4000b)]$. For large $N$ we have $\delta<1$. Multiply these bounds on all $2k$ marked steps before integrating the other variables. After dividing the long log by $k$, the scalar powers cancel in the difference with the short log. Since $D_k(0)=0$,
$$
       0\le D_k^{(2)}(0)\le 2M\log\frac{1+\delta}{1-\delta} .
$$
The left inequality follows from the same positive transfer normalization. The right side tends to zero faster than any fixed inverse power of $N$, independently of $k$.

By the [four-matching proof](WILSON_SEAM_ENDPOINTS.md#2-four-matchings-when-one-direction-stays-at-full-strength) each of the two means is in $[0,Cbg]$ through $v_N$. That proof conditions on the adjacent spatial fields at a single step, so the number of other marked steps is immaterial. Hence $|D_k^{(2)}(v_N)-D_k^{(2)}(0)|\le CS b v_N^2=O(1/b)$. This proves (8) for $s=b$. For the optional upper cutoff apply (6) with the two-direction normalized transfer and [the original signed upper estimate](WILSON_SEAM_FLUCTUATIONS.md#1-part-of-the-signed-integral-can-be-evaluated). The error $N^{-.0005+o(1)}$ is $o(1/b)$.

One can identify what was lost in using a deleted step as the comparison vector. With $F(t)=\langle a,Q^{t-1}a\rangle$ from [the deleted-step identity (3)](WILSON_SEAM_CONTRAST.md#2-opposite-empty-records-give-a-one-sided-estimate), subtract the repeated test from the original one. Using the exact value $D_k^{(2)}(0)$ for the lower endpoint makes the error uniform in $k$. The short-ring mean enters the two tests with opposite signs. We get
$$
 32N^3\int_0^b
       [\mu^{(2)}(g,b)-2\mu^{(2)}(g,g)+M_k^{(2)}(g)]\,dg
       =2\log\frac{F(m)}{F(N)}+\frac{Y(kN)}k+o(1).                \tag{10}
$$
Both terms on the right before the error are nonnegative. Thus the new sufficient test removes a nonnegative contribution up to vanishing error. A proof of (9) need not give a bound on that contribution. The identity compares integrals only.

## 6. Verification

~~~sh
OPENBLAS_NUM_THREADS=1 VECLIB_MAXIMUM_THREADS=1 python3 -B -W error scripts/check_wilson_repeated_steps.py | diff -u data/wilson_repeated_steps.json -
OPENBLAS_NUM_THREADS=1 VECLIB_MAXIMUM_THREADS=1 python3 -B -W error scripts/check_wilson_repeated_steps.py --lean
~~~

The numerical record uses rational arithmetic for 270 cyclic derivative comparisons, including noncommuting transfers, 9,604 power-sum checks and the four log bounds. The matrices test the transfer algebra. They do not measure the Wilson means. The Lean audit covers thirteen finite deductions here. The analytic and limiting arguments require separate review.
