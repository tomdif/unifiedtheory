# Comparing the Wilson plaquette means across all repeated periods

31 December 2026 (New York) · Proof for review · [Repeated steps](WILSON_REPEATED_STEPS.md) · [Interior transfer bound](WILSON_INTERIOR_RING_BOUND.md) · [Short boxes](WILSON_SHORT_BOX_GAUSSIAN.md) · [Holding slice marginals fixed](WILSON_FIXED_SLICE_MARGINALS.md) · [Checks](scripts/check_wilson_integrated_ring_response.py) · [Record](data/wilson_integrated_ring_response.json) · [Lean](UnifiedTheory/Audit/WilsonIntegratedRingResponse.lean)

## 1. An absolute estimate on the whole interval

Use the Wilson experiment of [the interior bound](WILSON_INTERIOR_RING_BOUND.md#1-uniformity-in-the-coupling-and-number-of-repeats). The spatial cube has side $n=2N$, $S=n^3$, time period $kN$ and all temporal plaquettes in $d=2$ or $3$ directions are changed to coefficient $g$ on every $N/2$-th step. Write $M_k(g)$ for the mean half-trace on one changed plaquette. Take the supremum over repeat counts **inside** the integral,
$$
     F(g)=\sup_{k\ge2}|M_k(g)-M_1(g)|,\qquad
     A=\frac{\sup_{k\ge2,\ 0\le g\le b}D_k(g)}{2dS} .
$$
The following estimates hold for every finite box in the experiment,
$$
 \boxed{\begin{aligned}
        \int_r^s F(g)^2\,dg &\le \frac{16 A}{1+r}
                                   &&(0\le r\le s\le b),\\
        \int_0^b F(g)\,dg &\le C\log(2+b)\sqrt{A}.
 \end{aligned}}                                                     \tag{1}
$$
There is also a comparison at every individual interior coupling,
$$
        M_1(g-h)-A/h\le M_k(g)\le M_1(g+h)+A/h,
                       \quad 0<h\le\min(g,b-g).                     \tag{2}
$$
In particular, for $b\asymp\log N$,
$$
 \begin{aligned}
    \int_0^b F^2 &\le C b^{-1/4}(\log b)^{5/4},&
    \int_0^b F &\le C b^{-1/8}(\log b)^{13/8}.
 \end{aligned}                                                       \tag{3}
$$
These statements use [the finite short-box proof](WILSON_SHORT_BOX_GAUSSIAN.md). With the additional ordinary pressure input [equation (9)](WILSON_INTERIOR_RING_BOUND.md#5-choosing-the-ordinary-time) the powers improve to
$$
 \boxed{\displaystyle
        \int_0^b F^2\le C N^{-3/4},\qquad
        \int_0^b F\le C N^{-3/8}\log(2+b).}                         \tag{4}
$$
Thus the underlying differences tend to zero even with their absolute values integrated over the growing bare interval. These estimates leave a substantial gap to the required $N^{-3}$ scale of the signed integral. Section 4 exhibits the issue on a transfer with two states. A [constrained variant](WILSON_FIXED_SLICE_MARGINALS.md) reaches the indicated power under bounded ordinary short pressure. Its constant remains open.

## 2. Estimating the largest difference

For each $k$ the function $M_k$ is increasing in the weak sense. Differentiation gives the variance of the sum of changed plaquette readings divided by $2kdS$, since every changed term has the same expectation. Also $M_k(0)=0$ by changing the signs of the temporal quaternions on one color of the varied spatial directions on a marked step. This preserves all remaining interactions, including those along the first direction when $d=2$, since $n$ is even. Thus $0\le M_k\le1$. By the same one-tick inequality as in [the proof of (3)](WILSON_INTERIOR_RING_BOUND.md#4-dependence-on-the-distance-from-full-strength), taking a spatial axis in the tested plaquette, $1-M_k(g)\le 4/(1+g)$. Spatial translation invariance is intact at all steps.

Here is a general lemma. Suppose $f$ and a countable family $u_i$ are continuous nondecreasing functions on $[r,s]$ with values in $[\alpha,\beta]$, and for every subinterval and every $i$,
$$
                \left|\int_x^z(u_i-f)\right|\le A
                                      \qquad (r\le x\le z\le s).
$$
Then
$$
       \boxed{\displaystyle
          \int_r^s \big(\sup_i|u_i-f|\big)^2
                              \le 4 A(\beta-\alpha).}               \tag{5}
$$
In particular the family can be arbitrarily large. To prove this put $U=\sup_i\max(u_i,f)$ and $L=\inf_i\min(u_i,f)$. Fix a height $y\in[\alpha,\beta]$. On the set where $f(x)<y<U(x)$ choose for that $x$ some $u_i(x)>y$. Take $z$ to be the right end of $\{w:f(w)<y\}$ in the interval. For $x\le w<z$ we have $u_i(w)\ge y> f(w)$. Consequently
$$
                   \int_x^z(y-f(w))\,dw\le A .
$$
If the crossing set is nonempty let $x$ tend to its infimum through the set. The integral of $y-f$ on the whole crossing set is therefore at most $A$. In the same way, for $L(x)<y<f(x)$ integrate $f-y$ from the left end of $\{w:f(w)>y\}$ to $x$, then let $x$ increase to the supremum of this crossing set. Its integral is at most $A$ too. Integrating these nonnegative bounds in $y$ gives
$$
       \tfrac12\int_r^s [(U-f)^2+(f-L)^2]\le2A(\beta-\alpha).
$$
This proves (5). The strict crossings avoid any assumption that an extremizing index exists.

By [identity (1)](WILSON_INTERIOR_RING_BOUND.md#1-uniformity-in-the-coupling-and-number-of-repeats), $D_k/(2dS)$ is a primitive of $M_1-M_k$ with values in $[0,A]$. Thus the lemma applies on every interval with $\beta-\alpha\le\min(1,4/(1+r))$. This proves the first estimate of (1). Partition $[0,b]$ by the points $2^j-1$ with a possibly shortened last interval. Each interval of left endpoint $r$ has length at most $1+r$. Cauchy–Schwarz gives cost at most $4\sqrt A$ on each interval, proving the second estimate. To obtain (2) compare $M_k(g)$ with its right and left interval averages. Replace the averages by those of $M_1$ at cost $A/h$ and use its monotonicity. Equations (3)–(4) follow by the two bounds on $D_k$.

## 3. Exceptional couplings and a signed comparison

A version measuring errors relative to the natural price scale $1/(1+g)$ is
$$
       \int_{\{g:\,(1+g)F(g)>\eta\}}\frac{dg}{1+g}
             \le \frac{C A}{\eta^2}\log(2+b)\qquad(\eta>0).         \tag{6}
$$
Indeed on each dyadic interval of §2 the integral of $(1+g)F(g)^2$ is at most $32A$. This controls the relative error outside one exceptional set common to all repeat counts. For example, under the input to (4), the fraction in logarithmic measure is $O(N^{-1/4})$ at tolerance $N^{-1/4}$.

The stronger signed bound on any interval is
$$
      \sup_{k\ge2}\left|\int_r^s(M_1-M_k)\,dg\right|\le A .
$$
It also holds with $A$ computed just on that interval. Under the additional hypotheses of [the refined comparison (8)–(10)](WILSON_INTERIOR_RING_BOUND.md#5-choosing-the-ordinary-time), on $[b-y,b]$ one may use $C S^{-1}(1+S y^2 b^{-\gamma})^{3/4}$ for $A$ at $0\le y\le c_0$. As the quantity inside parentheses grows, the sharper [fluctuation proof](WILSON_SEAM_FLUCTUATIONS.md) has a separate advantage on its smaller range.

## 4. Why an inverse-volume difference can still be too large

This is a counterexample to an implication based just on transfer positivity, bounded local readings, monotonicity and small differences. It uses two states and does not satisfy the Wilson gauge construction.

Put $H=dS$, $b=\log(8N)$ and $v=\cosh g$. Use on a marked step the symmetric matrix
$$
          T_g=v^{H-2}
             \begin{pmatrix}(v^2+1)/2&v\\ v&(v^2+1)/2\end{pmatrix}.
$$
Use $T_b$ at the ordinary steps. Every entry is an exponential moment of a sum of $H$ variables in $[-1,1]$. The first $H-2$ are independent fair signs. For a diagonal entry the last two are either two independent signs or two zeros, with equal probability. For an off-diagonal entry they are one fair sign and zero. Randomly permute all the slots so their means at a marked step agree. The usual variance formula for monotonicity remains valid.

The eigenvalues are $v^{H-2}(v\pm1)^2/2$. The matrix is positive semidefinite at every $g$, with strictly positive entries, and has rank one at zero. The first change of the ratio away from zero is of order $g^4$. Here
$$
 \begin{aligned}
   q_g&=\tanh^4(g/2),&
   q_b^N&=\left(\frac{8N-1}{8N+1}\right)^{4N}\longrightarrow e^{-1},\\
   s_N(g)&=q_b^{N-2}q_g^2,&
   D_k(g)&=\log(1+s_N(g))-\tfrac1k\log(1+s_N(g)^k).
 \end{aligned}                                                     \tag{7}
$$
Indeed the two transfers have the same eigenvectors and the normalized ratio of the two levels on one short ring is $s_N$. The ordinary short time input (9) of the interior bound holds trivially since $Y(t)\le\log 2$ at every positive time. Even the one-step norm ratio in that bound is one. The derivative of the last expression with respect to $s_N$ is
$$
           \frac{1-s_N^{k-1}}{(1+s_N)(1+s_N^k)}\in[0,1].
$$
Thus $0\le M_1-M_k\le 2/(dS)$ everywhere by the derivative of $\tanh^8(g/2)$ and (1) of the interior bound. In particular this example obeys stronger small-difference rates than (3) and (4).

Yet for $k=4$ a fixed interior interval already exceeds the budget. Let $r=\log 5$, $s=\log 49$, so that $\tanh(r/2)=2/3$ and $\tanh(s/2)=24/25$. Set $x=(24/25)^8/3$ and $y=(2/3)^8/2$. In the limit the argument $s_N(s)$ exceeds $x$ and $s_N(r)$ is below $y$ since $2<e<3$. By monotonicity and the elementary log bounds,
$$
  \lim_{N\to\infty}2dS\int_r^s(M_1-M_4)\,dg
       \ \ge\ x-\tfrac12 x^2-\tfrac14 x^4-y
       \ >\ .19\ >\ 32(.002903).                                  \tag{8}
$$
All remaining intervals have nonnegative contribution in this example. Both shrinking endpoint contributions vanish. This calculation isolates the missing issue even if the power of $N$ could be brought to the desired scale. The coefficient of a surviving low level can still exceed the numerical allowance. The model says nothing against the Yang–Mills mass gap.

## 5. Verification

~~~sh
OPENBLAS_NUM_THREADS=1 VECLIB_MAXIMUM_THREADS=1 python3 -B -W error scripts/check_wilson_integrated_ring_response.py | diff -u data/wilson_integrated_ring_response.json -
OPENBLAS_NUM_THREADS=1 VECLIB_MAXIMUM_THREADS=1 python3 -B -W error scripts/check_wilson_integrated_ring_response.py --lean
~~~

The exact tests cover 127,008 monotone path pairs, 12,917 families with different allowed primitive oscillations, 199 rational spectral ratios and the lower bound in (8). The fifteen Lean deductions here concern finite inequalities, including the obstruction constant. The full replay checks 459 named finite deductions across 31 files. The Wilson estimates are mathematical arguments for review, with the stronger rates conditional as specified above.
