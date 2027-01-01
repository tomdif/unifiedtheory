# Detecting excess thermal trace with one binary event

26 December 2026 (New York) · [Arithmetic and finite tests](scripts/wilson_one_bit_pressure.py) · [Record](data/wilson_one_bit_pressure.json) · [Lean comparisons](UnifiedTheory/Audit/WilsonOneBitPressure.lean)

## 1. A test and its contrapositive

Consider ordinary four-dimensional periodic $SU(2)$ Wilson theory at one coupling and positive integer stride $n$. The spatial side is $6n$. On the time circle of length $4n$ let $X,Y$ be the full spatial sections at times 0 and $2n$. Write
$$
 \Gamma(f)=\operatorname{Cov}(f(X),f(Y)),\quad
 \Gamma=\sup_{f:\, f=\pm1}\Gamma(f),\qquad
 \mathcal P=\frac{Z(4n)}{Z(2n)^2}.                                    \tag{1}
$$
Use the **same** measurable sign on both cuts. Equivalently $\Gamma$ is four times the largest excess probability that **both** cuts belong to the same specified event, above the product of its probabilities. It is sufficient to test gauge-invariant signs. The second quantity is ordinary thermal purity on the shorter circle. Its normalization uses identical spectators, coupling and integration conventions.

**One-bit test.** Either of the following implies $U(4n;(6n)^3)<1/99$, where $U$ is the excited trace in units of the vacuum, and hence by [the any-stride period bound](WILSON_TWO_CUT_REFERENCE.md#2-periods-between-multiples-of-the-stride)
$$
 \boxed{\gamma(\mathbf M)\ge .0267/n\qquad (M_i\ge6n).}               \tag{2}
$$

* $\Gamma\le .017\,\mathcal P$.
* The two covariances specified in §2, one a Gaussian average, are at most $.0137\,\mathcal P$. It suffices to keep the first $\lceil2500/\mathcal P\rceil$ excited eigenfunctions. There is also a version using only energies $E$ with $2nE\le\log(10000/\sqrt{\mathcal P})$.

The first test is a statement about the distribution of two cuts. The second specifies where to look for an event if the trace is excessive. It uses spectral data and is primarily an **existence** bound. A sign may depend on the whole spatial volume. A bound just for a list of small Wilson loops would require a further approximation theorem.

For example suppose a sequence of couplings and spatial triples fails a uniform physical lower bound, in the sense that $D_N\gamma(\mathbf M_N)\to0$ and $\min_i M_{i,N}/D_N\to\infty$, with $D_N$ ticks per physical unit tending to infinity. Fix any $r>0$, and take $n_N/D_N\to r$. Then **eventually** there exists a single gauge-invariant binary measurement on the $(6n_N)^3$ section whose sign covariance exceeds $.017\mathcal P_N$ on the $4n_N$ ring. If $\mathcal P_N\ge p>0$, the second test places a witness at threshold $.0137p$ in a bounded number of directions independently of the cutoff. A lower bound on $\mathcal P_N$ at this fixed physical shape follows for example from an upper bound on the bulk-subtracted shorter log partition and nonnegativity at double time. These implications make no assumption about how a blocking kernel processes the witness.

The tests hold at large $n$ in the fixed interval of [the slope calculation](WILSON_THERMAL_SLOPES.md), as shown in §6. Their validity along an asymptotically free trajectory remains open.

## 2. Two sign tests for a square-root kernel

The following argument works whenever the square root of a symmetric joint density is a positive semidefinite trace-class integral kernel. Use the marginal $\mu$ as dominating measure on each side, write $h(x,y)=\sqrt{dP/d(\mu\otimes\mu)}$, and expand
$$
 h=\sum_{i\ge0} a_i e_i\otimes e_i,\qquad
 s=a_0\ge a_1\ge\cdots\ge0,\quad e_0\ge0,\quad
 \sum a_i^2=1,\quad C=\sum a_i .
$$
The functions are real orthonormal in $L^2(\mu)$. Retain only nonzero eigenvalues. For the Wilson cuts, integration of the two strips and the unitary change from spatial Haar measure to $\mu$ give
$$
 a_i=s e^{-2n E_i},\qquad s^{-2}=1+U(4n),\qquad
 C=\frac{Z(2n)}{\sqrt{Z(4n)}}=\mathcal P^{-1/2}
$$
where $E_0=0$ and $E_i$ are transfer energies in lattice units. In particular this $C$ is independent of the choice of bulk factor. Gauge invariance in each argument gives gauge-invariant representatives of the positive-eigenvalue functions. Nothing is inferred from a projected trace omitting a charged sector.

Put
$$
 D=1-s^2,\qquad t(x)=s^2 e_0(x)^2,\qquad
         \sum_i a_i^2 e_i(x)^2=1 \quad(\mu\text{-a.e.}).
$$
The last identity follows from integrating $h(x,y)^2$ in $y$. For any retained excited set $J$, define
$$
 B_J=\sum_{j\in J}a_j,\quad Q=\sum_{j\ne0,\ j\notin J}a_j^2,\quad
 f_0(x)=\operatorname{sign}(e_0(x)^2-1),\quad
 f_g(x)=\operatorname{sign}\sum_{j\in J}a_j g_j e_j(x) .
$$
Use independent standard real Gaussians $g_j$, shared between the cuts. Fix sign at zero to $+1$. Write $\Gamma_0=\Gamma(f_0)$ and $\Gamma_J=\mathbb E_g\Gamma(f_g)$. The series defining the Gaussian field converges in product $L^2$ and almost surely for almost every $x$, by the displayed square sum. A deterministic version of the averaged sign kernel for nonzero vectors $v(x)=(a_j e_j(x))_{j\in J}$ is
$$
 \mathbb E_g f_g(x)f_g(y)
 =\frac2\pi\arcsin\frac{v(x)\cdot v(y)}{|v(x)|\,|v(y)|}.
$$
This follows from the fraction of separating angles in their plane. When one vector vanishes the answer is zero, when both vanish it is one. Integrate against $P-\mu\otimes\mu$ to obtain $\Gamma_J$.

**Main inequality.**
$$
      \boxed{2s(\sqrt D-\sqrt Q)
                 \le\sqrt{\Gamma_0}+\sqrt{\pi s B_J\Gamma_J}.}          \tag{3}
$$
In particular the left side uses the full squared spectral defect after the explicit tail allowance. It does not require a lower bound on the overlap of a predetermined observable with the first excited state.

## 3. Proof of the inequality

For a bounded real $f$ write $F_{ij}=\langle e_i,f e_j\rangle_\mu$. Squaring the kernel pointwise gives the nonnegative decomposition
$$
 \Gamma(f)=\sum_i a_i^2(F_{ii}-\mu f)^2+
                      2\sum_{i<j} a_i a_j F_{ij}^2.                   \tag{4}
$$
Indeed $\sum a_i^2F_{ii}=\mu f$ and the products of finite kernel sums converge in $L^1$. This proves positivity. Assume $D>0$, as otherwise (3) is immediate.

First use the diagonal terms. Their variance is at least
$s^2(F_{00}-\mu f)^2/D$ by averaging all the other indices together. For $f=f_0$ this gives
$$
           \int |t-s^2|\,d\mu\le s\sqrt D\,\sqrt{\Gamma_0}.
$$
The concave function $\sqrt{x(1-x)}$ on $[0,1]$ lies above the chords joining its value at $s^2$ to the endpoints. The two one-sided deviations of $t$ from its mean have equal integrals, each half the absolute deviation. Hence
$$
       \int\sqrt{t(1-t)}\,d\mu
           \ge s\sqrt D-\frac{\int |t-s^2|\,d\mu}{2s\sqrt D}
           \ge s\sqrt D-\frac{\sqrt{\Gamma_0}}2.                     \tag{5}
$$
If $r_J=|v|^2$, replacing $1-t$ in the integral by $r_J$ loses at most $s\sqrt Q$, by the square-root triangle inequality and Cauchy–Schwarz.

Now use the off-diagonal terms in (4). For each Gaussian sample,
$$
 \int e_0(x)\left|\sum_{j\in J}a_j g_j e_j(x)\right|\,d\mu(x)
    =\sum_{j\in J} a_j g_j (F_g)_{0j}
    \le \sqrt{\frac{\Gamma(f_g)}{2s}}\,
                         \sqrt{\sum_{j\in J}a_j g_j^2}.
$$
Both factors are integrable in square since $B_J<\infty$. The equality follows by the sign choice and $L^2$ convergence. Take expectations. The mean absolute value of a centered real Gaussian is its standard deviation times $\sqrt{2/\pi}$. A second Cauchy–Schwarz gives
$$
               \int\sqrt{t r_J}\,d\mu\le
                                  \frac12\sqrt{\pi s B_J\Gamma_J}.
$$
Combining this with (5) proves (3).

## 4. Constants and a finite number of directions

Take $D\ge1/100$. Denote $G=\max(\Gamma_0,\Gamma_J)$, $\eta=\sqrt{Q/D}$, $u=s(C-s)$ and $y=s C=s^2+u\ge1$. The last inequality follows from $\sum a_i^2\le s\sum a_i$. Squaring (3) gives
$$
          C^2G\ge (1-\eta)^2
                       \frac{4D y^2}{(1+\sqrt{\pi u})^2}.             \tag{6}
$$
For $1/100\le D\le1/3$ use
$$
 \frac{y}{1+\sqrt{\pi u}}\ge
           \frac{2s^2}{1+\sqrt{1+\pi s^2}} .
$$
Indeed putting the right side equal to $c$ gives $s^2=c+\pi c^2/4$ and the difference of the cross products is $(\sqrt u-c\sqrt\pi/2)^2$. Since $D(1-D)^2$ increases on this interval, the last fraction in (6) is at least
$$
      \frac{16\cdot.01\cdot.99^2}{(1+\sqrt{1+\pi})^2}>.017 .
$$
For $D\ge1/3$ use $1+\sqrt{\pi u}\le (1+\sqrt\pi)y$ to get at least $4/[3(1+\sqrt\pi)^2]>.17$. Thus the full excited set with $\eta=0$ gives the first test by contraposition, since $C^2=1/\mathcal P$. Specifically $D<.01$ implies $U=D/(1-D)<1/99<.01020$.

For the second test choose the first $k\ge2500 C^2$ excited modes, or all of them if there are fewer. If $a$ is the largest omitted eigenvalue, then
$$
                Q\le a(C-ka)\le C^2/(4k)\le .0001.
$$
One can instead keep the spectral interval $2nE\le\log(10000 C)$. On its complement $a_j\le s/(10000 C)$, so again $Q\le .0001$. This second prescription is independent of any choices at a degenerate eigenvalue. On $D\ge.01$ both choices give $\eta\le.1$, and $.9^2\cdot.017>.0137$. Only two scalar upper bounds in (3) are needed. If one uses all signs in the span of the selected $e_j$, together with the sign of $e_0-1$, the same test follows. The latter sign agrees with $f_0$.

## 5. Converse and the role of the earlier clock

For $s^2\ge1/2$,
$$
                         \Gamma\le2s\sqrt D .                         \tag{7}
$$
For any sign, group the joint probability into the four rectangles of its two values. Take the square roots of the four probabilities to form a $2\times2$ matrix $V$ with entries $a,b,c,d$ in reading order. Its operator norm $\sigma$ is at least $s$. Indeed splitting the bilinear form of $h$ over the four rectangles and using Cauchy–Schwarz separately on each controls it by the form of $V$ on the vectors of the restricted $L^2$ norms. Since the squared Hilbert–Schmidt norm is one, $|\det V|=\sigma\sqrt{1-\sigma^2}$. The covariance is $4(ad-bc)(ad+bc)$ and $ad+bc\le1/2$. Monotonicity on $\sigma\ge s\ge1/\sqrt2$ proves (7).

A vanishing sign covariance without a rank or pressure control is insufficient for general positive transfers. On one fair bit take a positive symmetric transition with nontrivial eigenvalue $\rho$, $0<\rho<1$. The law of two opposite cuts is obtained by squaring and normalizing the entries of this transition. The signs of the bits have correlation $2\rho/(1+\rho^2)$. For $d$ independent copies the sign supremum stays exactly this value. Indeed the Walsh basis diagonalizes the conditional expectation, with each nonconstant product having eigenvalue a positive power of the one-bit correlation. An individual bit attains the largest one. But $D=1-(1+\rho^2)^{-d}$. Taking $\rho=1/\sqrt d$ for $d\ge2$ gives $\Gamma\to0$ and $D\to1-e^{-1}$. All positive roots of these transitions have positive entries, so further time subdivision presents no issue. The earlier-clock cost here is $C^2=[(1+\rho)^2/(1+\rho^2)]^d$, which diverges. The example shows the limitation of a sign bound alone for abstract transfers. It has no Wilson spatial geometry.

## 6. Verification on the fixed Wilson interval

Suppose $U(T;\mathbf M)\le e^{-gT}$ for $T\ge200$ and $6\le M_i\le2T$, as furnished by [the contact proof](WILSON_PARALLEL_CONTACTS.md) at $1.020$ and [the interval proof](WILSON_THERMAL_SLOPES.md) in (2) there. Take $n\ge100$ and $x=e^{-2gn}$. At the desired spatial triple $U(4n)\le x^2$ and (7) gives $\Gamma\le2x$ provided $x\le1$. At the shorter time $2n$ start on spatial side $4n$. There $Y=\log(1+U(2n))\le x$. Enlarging a side to $6n$ with this clock multiplies the bound on $Y$ by at most three. Indeed $Y_{\rm new}\le H_{2,\rm new}\le H_{3,\rm old}\le3Y_{\rm old}$ by the largest thermal probability and the [one-side identity](WILSON_SWARM_BRIDGE.md#2-changing-a-single-side), with the other sides fixed. After three changes,
$$
       C^2\Gamma\le2x\exp(54x).
$$
Thus the stronger threshold $.0137$ holds from $n=100$ at $b=1.020$ (upper bound $.012427099$) and from $n=260$ throughout $[1.0199936,1.0200052]$ (upper bound $.013005503$). These checks apply the already obtained fixed-spacing decay. They do not independently certify that decay.

### Reproduction

~~~sh
python3 -B scripts/wilson_one_bit_pressure.py --test
~~~

The interval bounds agree at 160 and 256 bits. The separate floating-point diagnostics use 160 dense positive transfer examples, 10,200 binary choices up to global sign and 720 choices of retained rank. They check the crux (3) with the explicit Gaussian expectation and the covariance upper bound. The Lean file covers selected algebraic inequalities. Infinite-dimensional convergence, Gaussian integration and the Wilson application are mathematical arguments for review.

