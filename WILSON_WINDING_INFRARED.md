# Infrared control of winding lines and all eight electric sectors

25 December 2026 AST · Proof for review · [Finite box criterion](WILSON_FINITE_ENTROPY.md) · [Weak seams](WILSON_WEAK_PURITY.md)

## 1. What the estimate says

Consider ordinary four-dimensional periodic $SU(2)$ Wilson theory at coefficient $b>0$ multiplying the real part of a unit quaternion. Normalize the time transfer by its Perron eigenvalue. In a spatial box $m\times N\times N$ let $\lambda_x$ be the largest normalized eigenvalue in the electric sector odd under center flip in the first direction and even in the other two. Take periods at least two. Put
$$
      u_s=\tfrac14[(1+4/b)^s-1],\qquad v_m=\tfrac14-\tfrac32 u_m.
$$
We obtain
$$
  \boxed{\displaystyle
          1-\lambda_x\le \frac{u_m}{2N^2 v_m}\quad(v_m>0).}           \tag{1}
$$
In particular if $m\le b/16$ this is at most $1/(4N^2)$. Thus at fixed such $m,b$ the full gap tends to zero as the other two spatial periods tend to infinity. All three spatial periods must be allowed to grow past a coupling-dependent minimum in any all-sector lattice result at weak coupling.

On a **spatial cube of side $N$**, let $\lambda_S$ denote the largest normalized eigenvalue for the nonempty set of odd directions $S\subseteq\{1,2,3\}$ and put $s=|S|$. Then
$$
 \boxed{\displaystyle
    1-\lambda_S\le
           \frac{u_{sN}}{2 N^2(4^{-s}-(3/2)s^2 u_N)}}                 \tag{2}
$$
whenever the denominator is positive. In particular if $N\le b/2048$ **every one of the seven** nontrivial sectors has a state within $1/(8N^2)$ of the Perron eigenvalue. Keeping $u_{sN}$ in (2) gives $O(1/(bN))$ there.

In the [one-box test](WILSON_FINITE_ENTROPY.md#1-statement) put $n=N/2$ with $N$ even. At these two size ranges we get
$$
 \begin{split}
   N\le b/16 &\ \Longrightarrow\
       \mathcal P_n\le [1+3(1-1/(8N))]^{-1},\\
   N\le b/2048 &\ \Longrightarrow\
       \mathcal P_n\le [1+7(1-1/(16N))]^{-1}.                         \tag{3}
 \end{split}
$$
Thus $\mathcal P_n\ge0.94$ requires $N>b/16$. This is a necessary size test, with no assertion that the target holds beyond it.

**Relation to prior work.** The principle that an infrared bound on the Polyakov loop gives high-temperature order in lattice gauge theory is classical. See [C. Borgs and E. Seiler, Communications in Mathematical Physics 91 (1983), 329](https://doi.org/10.1007/BF01208780). We give the derivation here using the Gaussian single-tick inequality, including the finite transverse torus, the long-time limit with just two transverse periods fixed, products of different windings, and the implications for our trace test. We make no priority claim about the infrared method.

## 2. One transverse momentum

Take a periodic time $T$ for now. At each point $(y,z,t)$ of the perpendicular lattice let $p(y,z,t)$ be the real part of the straight winding line around the $m$ circle, independent of its starting point along that circle. Its mean is zero by the electric center symmetry. Moreover
$$
                         \mathbb E p^2\ge1/4.                         \tag{4}
$$
Indeed $4p^2=1+\operatorname{Tr}\operatorname{Ad}(U_{\rm line})$. Transfer along the winding circle. The adjoint insertion replaces the site gauge projection by the Haar projection tensored with the adjoint action at the specified transverse point, meaning the projection onto invariants of the joint action. It commutes with the positive unprojected transfer tensored with identity. The marked trace is nonnegative, as in [the winding-line proof](WILSON_SPREAD_RECTANGLES.md#7-short-periods). This also holds with a nonnegative bounded gauge-invariant multiplier on one transverse slice, since the trace of the positive transfer power against positive multiplication is nonnegative.

Choose any one of the perpendicular axes as a clock of length $l$, and take the unit-normalized Fourier sum $q$ of $p$ in the two remaining coordinates,
$$
           q(t')=\frac1{\sqrt M}\sum_{x}\exp(i\theta\cdot x)p(x,t'),
$$
where $M$ is the number of terms and $t'$ indexes that clock. Then
$$
                       \mathbb E|q(1)-q(0)|^2\le u_m.                \tag{5}
$$
Fix the intervening links on that step to identity. The winding readings are gauge invariant and use disjoint slots for different transverse points. Apply [the one-step Gaussian inequality](WILSON_SPREAD_RECTANGLES.md#2-a-gaussian-inequality-including-higher-derivatives) to the real and imaginary parts. For one word the squared Hilbert–Schmidt norm of the $j$-th derivative is
$$
                m(m-1)\cdots(m-j+1)\,4^{j-1},\quad 1\le j\le m .
$$
Indeed for an ordered list of distinct links, choose $j-1$ coordinate units arbitrarily. The real part of the product as a linear form on the last quaternion slot has norm one by unit multiplication. Summing over that last coordinate costs one. Distinct words in the Fourier sum have orthogonal derivative arrays, so the normalization cancels their number. Summation with factors $1/(j!\,b^j)$ gives (5). This estimate has no area or time prefactor.

Let $a_i=\mathbb E\overline{q(0)}q(i)$, $0\le i\le l$. These are real, symmetric under $i\mapsto l-i$, with $a_l=a_0$. Indeed in a transfer eigenbasis they are nonnegative sums of products $\lambda_\alpha^{l-i}\lambda_\beta^i$ times squared absolute matrix elements of multiplication by $q$, divided by the partition function. Reversal also conjugates the covariance. For $1\le i\le l-1$,
$$
                 a_i-\tfrac12(a_{i-1}+a_{i+1})\le0
$$
by the arithmetic-geometric inequality term by term, including zero eigenvalues. These cyclic second differences sum to zero. The positive contribution at zero is $a_0-a_1\le u_m/2$. For the structure factor of the full three-dimensional lattice
$$
          S(\xi)=\frac{1}{N^2 T}\mathbb E\left|
                    \sum_{y,z,t}e^{i\xi\cdot(y,z,t)}p(y,z,t)\right|^2
$$
Fourier transformation of the second differences therefore gives
$$
          (1-\cos\xi_\mu) S(\xi)\le u_m
                             \qquad\text{for each axis }\mu.         \tag{6}
$$
The use of a complex transverse character causes no loss. Its two squared real derivative norms sum to the complex squared norm.

## 3. Sum the nonzero modes

First let $T=N$. Represent frequencies by signed integers of least absolute value. On shell $j>0$ of their maximum absolute value,
$$
   \max_\mu(1-\cos\xi_\mu)\ge 8 j^2/N^2,\qquad
               \#\text{shell}\le24j^2+2 .
$$
The bound uses $\sin(\pi x)\ge2x$ for $0\le x\le1/2$. Summing (6) on these shells and dividing by $N^3$ gives at most $(13/8)u_m$. Together with (4) this gives
$$
              \mathbb E\left(\mathop{\rm av}_{y,z,t}p\right)^2
                              \ge 1/4-(13/8)u_m .                   \tag{7}
$$
For instance in a periodic-limit state on the three infinite directions with the winding period fixed, the zero-momentum atom of the covariance is at least this lower bound. To see this, the finite positive spectral measures on the compact momentum torus have convergent Fourier coefficients along any local convergent subsequence. The upper limit of their masses on the closed singleton zero is bounded by its mass in the limit. This is long-range order of the winding observable at a short compact period.

For the time-transfer claim instead take $T\to\infty$ at fixed $m,N$. Put $\bar p(t)=\operatorname{av}_{y,z} p(y,z,t)$. Parseval gives
$$
   \mathbb E p^2-\mathbb E\bar p^2
       =\frac1{N^2T}\sum_{(\xi_y,\xi_z)\ne(0,0),\,\xi_t}S(\xi).
$$
This removes **all** frequencies in the line of zero spatial momentum. For a nonzero spatial shell $j$ put $a=j/N$. There are at most $8j$ spatial modes there. The time average of the reciprocal bound on the maximum cosine deficit in (6) has upper limit
$$
              \tfrac14\int_0^{1/2}\frac{du}{\max(a,u)^2}
                                      =1/(2a)-1/2
$$
by the Riemann sum for fixed $N$. Thus the total loss in the vacuum is at most
$$
        u_m N^{-2}\sum_{j=1}^{\lfloor N/2\rfloor}
                           8j(N/(2j)-1/2)\le(3/2)u_m .              \tag{8}
$$
Finite-volume expectations tend to the stationary Perron law for bounded multipliers and fixed times. Hence $\mathbb E_{\rm vac}\bar p^2\ge v_m$. Applied to the **average** in place of the normalized sum, (5) costs $u_m/N^2$. The Rayleigh principle for the stationary time transfer and parity of $\bar p$ now give (1).

## 4. Joint readings in different directions

Use the spatial cube. At a base point $o$ let $p_i(o)$ be its straight line around axis $i$. Use
$$
        f_S(o)=\prod_{i\in S} p_i(o),\qquad
        F_S=N^{-3}\sum_o f_S(o)
$$
on one time slice. For each base point,
$$
                         \mathbb E f_S(o)^2\ge4^{-s}.                \tag{9}
$$
Indeed transfer along any one axis in $S$. Every other factor in the square is a nonnegative function on the **same transverse slice** for this transfer, since the winding lines start at $o$. Apply (4) with their product as multiplier and repeat, removing one factor each time. No correlation inequality between different directions is required.

Products of numbers bounded by one satisfy a telescoping bound on their differences. By Cauchy, averaging the squared differences at two independent uniform base points and dividing by two gives
$$
     \mathbb E_{\rm vac} f_S(o)^2-\mathbb E_{\rm vac} F_S^2
          \le s\sum_{i\in S}(\mathbb E_{\rm vac}p_i^2
                                     -\mathbb E_{\rm vac}\bar p_i^2)
          \le(3/2)s^2 u_N.                                          \tag{10}
$$
This uses (8) after choosing each of the spatial axes for the winding. For derivatives on one tick, each $f_S(o)$ uses $sN$ distinct links. Its squared derivative norm has the same upper bound as a straight word of length $sN$, by the coordinate argument of §2 since the undifferentiated real factors have norm at most one. For each ordered derivative list its first slot selects a link used by a fraction at most $1/N^2$ of the base points. Cauchy on this subset before summing the squared coordinates saves that factor for the average. Therefore
$$
             \mathbb E_{\rm vac}|F_S(1)-F_S(0)|^2
                                      \le u_{sN}/N^2 .               \tag{11}
$$
Equations (9)–(11) and the Rayleigh principle prove (2). All these readings have precisely the indicated nontrivial parity. The vacuum is invariant by positivity and simplicity.

## 5. Constants and the remaining interpolation

If $m\le b/16$ then $u_m\le(e^{1/4}-1)/4<1/14$ and $v_m>1/7$. For $N\le b/2048$ use $e^x\le(1-x)^{-1}$ to get $u_N\le1/2044$, $u_{3N}\le3/2036$. The denominator before the factor $2N^2$ in (2) is at least $1/64-27/4088>1/128$. The stated bounds follow. For the first exponential inequality one can sum the first four terms through the cubic and majorize the tail by its first term times $20/19$.

For $n=N/2$, each selected eigenvalue at this power is bounded below using $(1-x)^n\ge1-nx$. The normalized trace $z(n)$ therefore exceeds the corresponding bracket in (3) with weak inequality. Since $\mathcal P_n=z(2n)/z(n)^2\le1/z(n)$, this proves (3).

In the geometry $N=4L$, $n=2L$, the true endpoint distance of [the seam experiment](WILSON_WEAK_PURITY.md#6-what-the-purity-estimate-removes-from-the-original-gap-test) is $\theta_b=\arccos(1/\sqrt{z(n)})$. The estimate there shows $\theta_{g_*}=o(1)$ at $g_*=0.7453$ for $N\to\infty$ with $N\le b/16$. Consequently the remaining path satisfies
$$
 \int_{g_*}^{b}\sqrt{\operatorname{Cov}_g(H_0,H_1)}\,dg
    \ \ge\
  \begin{cases}
        \arccos(1/\sqrt{8})-o(1),&N\le b/2048,\\
        \pi/3-o(1),&N\le b/16 .
  \end{cases}                                                       \tag{12}
$$
The seam energies here omit the coefficient. In both cases a bound by $0.175$ on the remainder is impossible. Independently of the seam estimates the trace obstruction (3) already applies. The high-temperature order with one short compact direction is compatible with a gap when all periods go to infinity at fixed bare coupling.

## 6. Finite checks

The [exact verifier](scripts/wilson_winding_infrared.py) and [record](data/wilson_winding_infrared.json) check the sector constants, 129 shell sizes, 282 cyclic Fourier examples, 33 examples of (4) in [the open-line proof](WILSON_OPEN_PATHS.md#3-two-transverse-averages-with-no-factor-two-loss) with noncommuting shifts, and connector loads by summing one-coordinate distributions. The [Lean module](UnifiedTheory/Audit/WilsonWindingInfrared.lean) checks 17 finite implications, including the cyclic Fourier summation, the two product costs, the shell estimates and several identities used in the averaged-color construction. The [axiom queries](scripts/CheckWilsonWindingInfrared.lean) return only the usual three axioms on Lean 4.28.0. The analytic transfer and probability arguments remain proofs for review.

    python3 -B scripts/wilson_winding_infrared.py --check
