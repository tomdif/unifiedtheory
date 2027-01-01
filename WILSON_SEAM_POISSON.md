# A Wilson test by local trial functions and one endpoint energy

24 December 2026 AST · Proof for review · [Two localizations](WILSON_LOCALIZED_POISSON.md) · [Earlier scalar criterion](WILSON_SCALAR_FLOW.md) · [Winding correction](WILSON_SEAM_WINDINGS.md)

## 1. Single box

Use $SU(2)$ Wilson coefficient $b>0$ multiplying the real part of unit quaternions. Use probability Haar, time $2L$, three equal spatial periods $4L$ and $V=(4L)^3$. Take $L\ge1750$. On the two temporal steps immediately before slices $0,L$ multiply the coefficients of the crossing plaquettes by the same $s\in[0,1]$. Write $\mu_s$ for this law. Let $H_0,H_1$ denote the sums of the respective $3V$ plaquette readings **including** $b$ and omitting $s$. Put $Y=H_0+H_1$.

Choose one of these nonnegative operators $\mathcal L_s$ on the full model.

* For the sum of the single-link heat-bath generators at rate one per link, take $J=3$.
* For the weighted scalar diffusion on unit three-spheres take $J=3b$.

Write $\mathcal E_s(f,g)=\langle f,\mathcal L_s g\rangle_s$. This is the sum of the expected products of the two conditional residuals for each link, or of the two gradients in the diffusion case. Set
$$
   D=L-1,\qquad H=(D-8)^2-4,\qquad \eta=\frac{8J}{H},
              \qquad \delta=\frac{3e^{-40}}{8H}.
$$
For real trial functions $h=h_s$ define
$$
 \begin{split}
  \mathcal B_s&=\mathcal L_s(\mathcal L_s+2\eta),\\
  \mathcal A_s(h)&=
   2\mathcal E_s(Y,(\mathcal L_s+2\eta)h)
   -\mathcal E_s((\mathcal L_s+\eta)h,
                      (\mathcal L_s+2\eta)(\mathcal L_s+\eta)h),\\
  I(h)&=\mathbb E_1 Y-\int_0^1\mathcal A_s(h_s)\,ds .
 \end{split}                                                        \tag{1}
$$
The functions can be piecewise chosen in $s$ with no cost for jumps. Require measurability, square integrability of terms in the quadratic test, and smooth trial functions in the diffusion case. In particular one can use sums of translates of local trial functions.

A sufficient condition is
$$
     \boxed{\displaystyle
             \sqrt{I(h)}+\delta\sqrt{6bV}\le 0.175 .}                \tag{2}
$$
Then the original isotropic transfer at $b$ including **all** physical sectors satisfies
$$
    \mathcal P_{2L}\ge0.94,\qquad
    \gamma_b(M)\ge \frac{3}{160L},\qquad
    z_M(t)-1\le e^{-3t/(160L)}\quad(M\ge4L,\ t\ge M/2).                 \tag{3}
$$
Here $\mathcal P_{2L}=Z(4L)/Z(2L)^2$ on spatial side $4L$, and $z_M$ is the Perron-normalized trace. The integer clocks are those of the [finite entropy result](WILSON_FINITE_ENTROPY.md#1-statement).

The endpoint in (1) needs only one ordinary mean plaquette at full coupling, with multiplicity $6bV$ by translation and spatial symmetry. For local trials **every other term** in (1) is an integral of local expectations. The trial size is free. Obtaining the small **absolute** remainder required by (2) after cancellation of extensive terms is the open part at weak coupling.

## 2. Proof and exact variational identity

Put $X_s=Y-\mathbb E_sY$. The normalization of the positive Wilson integral gives
$$
   \int_0^1\|X_s\|_s^2 ds
      =\mathbb E_1Y-\mathbb E_0Y=\mathbb E_1Y\le 6bV.                  \tag{4}
$$
At zero strength the temporal links on these steps are independent Haar. None of the three spatial directions is interchanged with time in (4).

Let $\mathcal R_s=\eta(\mathcal L_s+\eta)^{-1}$. For brevity suppress $s$ in the following identities. With $h_*=(\mathcal L+\eta)^{-2}X$,
$$
 \begin{split}
  \|X\|^2-\mathcal A(h)
    &=\|X-\mathcal B h\|^2+\eta^2\langle h,\mathcal B h\rangle\\
    &=\|\mathcal R X\|^2+
           \langle (\mathcal L+\eta)(h-h_*),
                         \mathcal B(\mathcal L+\eta)(h-h_*)\rangle .
 \end{split}                                                        \tag{5}
$$
Indeed $\mathcal B=(\mathcal L+\eta)^2-\eta^2$, and constants vanish in $\mathcal E$. The identities follow by expansion at each scalar spectral value. Thus $I(h)\ge0$ and its infimum over arbitrary trials is exactly $\int_0^1\|\mathcal R_s X_s\|_s^2 ds$. The exact optimizer is admissible on the finite compact models by smooth parameter dependence of the strictly shifted inverse, or by spectral approximation. The same formula works as an upper bound using any trial, with no differentiation of the unknown means.

For the geometry, let $T$ be the ordinary projected transfer and $T_s$ the step with modified electric coefficient. The positive Hilbert–Schmidt operator
$$
           A_s=T^{(L-1)/2} T_s T^{(L-1)/2}
$$
has unit normalization $e_s=A_s/\|A_s\|_{\rm HS}$. The half powers are used only under the trace. Cyclically $\langle A_s,A_t\rangle$ is the partition integral with separate seam strengths $s,t$. Differentiating its log once in each strength and then setting $t=s$ gives
$$
       C_s=\operatorname{Cov}_s(H_0,H_1)
                     =\|e_s'\|_{\rm HS}^2\ge0 .                      \tag{6}
$$
At $s=0$ the normalized operator is a rank-one projection, while $\|e_1\|_{\rm op}=z_{4L}(2L)^{-1/2}$. Therefore
$$
  \arccos(z_{4L}(2L)^{-1/2})\le\arccos\langle e_0,e_1\rangle
                               \le\int_0^1\sqrt{C_s}\,ds .           \tag{7}
$$
For instance the second inequality follows by differentiating the angle using $\langle e_s',e_s\rangle=0$ and Cauchy, with continuity at zero angle.

Give the two pairs of adjacent spatial slices and the temporal links of the two seams positions $0,D$ respectively. Linearly interpolate on the intervening intervals using temporal midpoints. Each temporal link has twelve incidences of change at most $1/2$, each spatial link has four of change at most $1/2$ and two of change at most one, and all others cost zero. The sum of squares is at most three in either case. In the diffusion version a mixed Hessian contribution from a face has norm at most $b$ by quaternion multiplication. In the heat-bath version only links sharing a face need be included, by conditional independence.

Apply [the localized estimate (2)](WILSON_LOCALIZED_POISSON.md#1-the-estimate) with buffer $m=4$ to the two individually centered energies, using also [§5 there](WILSON_LOCALIZED_POISSON.md#5-the-same-bound-for-conditional-updates). This gives
$$
              \sqrt{C_s}\le\|\mathcal R_s X_s\|_s+\delta\|X_s\|_s.
$$
Integrate, use Cauchy over the unit interval, and apply (4)–(5). If the right side of (7) is bounded by $a\le0.175$ we have
$$
   \mathcal P_{2L}=\frac{z_{4L}(4L)}{z_{4L}(2L)^2}
               \ge z_{4L}(2L)^{-2}\ge\cos^4 a>0.94 .
$$
This proves (3). For the strict comparison use the degree-six lower Taylor bound on $\cos(0.175)$.

## 3. Locality of the certificate

For a link $i$ use $Q_i$ for its conditional residual. In the heat-bath case each $\mathcal E(f,g)$ in (1) is $\sum_i\mathbb E[(Q_i f)(Q_i g)]$. In the diffusion case use the inner product of the gradients at $i$. Each component kills a summand omitting $i$. Applying $\mathcal L$ once to a local reading enlarges its support by at most one step in the graph joining links sharing a plaquette. This holds because both the conditional density and the drift at a link use only its incident plaquettes. Constants or centering of the trials are unnecessary.

Consequently for a sum of local trials, the two entries of any nonzero local energy product have overlapping supports **before** taking the component at $i$. If each original summand has diameter at most $r$ in the link graph, after at most two applications of $\mathcal L$ its support has diameter at most $r+4$. The residual at $i$ uses at most one more neighborhood. The products in (1) can thus be read in balls of radius $r+5$ around the active link, for $r\ge1$. There is no unknown connected correlation between distant trials and no variance to evaluate by subtracting squares of extensive means. This statement concerns support of the integrands. Their expectations still use the actual finite-volume law. Replacing that law by an unrelated small periodic volume would need a separate proof.

For example, on each of finitely many intervals in $s$, choose $h_s=\sum_\alpha t_\alpha h_{\alpha,s}$ with fixed coefficients on the interval. The integrated gain in (1) is $2t^\top v-t^\top M t$ with a positive semidefinite matrix. The entries of $v,M$ are integrals of the two local expressions in (1) with the corresponding basis entries. Any proposed $t$ can be checked directly, so no inversion error or spectral lower bound on $M$ is needed. Each interval can equally use an unrelated choice of basis.

A useful special case is a polynomial $h_s=p_s(\mathcal L_s)Y$. Write $m_j(s)=\mathcal E_s(Y,\mathcal L_s^{j-1}Y)$ for $j\ge1$. The gain uses exactly the positive-degree moments with coefficients from
$$
            x(x+2\eta)\,[2p_s(x)-(x+\eta)^2p_s(x)^2].                \tag{8}
$$
All powers of $\mathcal L_s$ kill constants. The missing zeroth moment integrated over $s$ is supplied by (4). The optimization is an upper bound on the error for every polynomial, regardless of how much spectral mass lies near zero.


## 4. Eliminate the seam fluctuations before testing

Here are three choices, each giving a sufficient test on its own.

1. Keep the original law and generator. Replace each $H_i$ in (6) by its conditional mean given all links except the temporal links on the two seams. This gives the **same** covariance since the two collections are conditionally independent. The readings still live on the same two end positions. Thus one may apply the resolvent test to the centered sum of the conditional means, also with the original generator. There is no term for projections of the discarded fluctuations.

2. Integrate the seam links in the measure as well. More generally integrate two opposite slabs of $w$ steps each, $1\le w<L$, keeping their end cuts, with exactly one modified step in each at identical offsets. The other ticks are unmodified. In temporal gauge on the two remaining intervals, the result has endpoint kernels
$$
               k_s=T^a T_s T^{w-1-a},\qquad 0\le a<w,
$$
and ordinary unprojected chains of $D=L-w$ steps between those endpoints. The projections already occur in the kernels at both ends, so the usual trace and its derivatives are unchanged. All integrated kernels are smooth and strictly positive. On the retained links use the centered readings from $\partial_s\log k_s$ at the respective seams. Conditional independence of the integrated arcs proves (6) again. For this model use $J=2b$ for diffusion and $J=2$ for single-link heat bath or for heat bath updating an entire spatial slice as a block. Each seam, including both endpoints, is at one position. A retained link interacts across time on an unintegrated interval only with its copy on a neighboring slice, with mixed Hessian norm at most $b$. Each slice as a whole has at most two neighboring slices at nonzero position change. The within-position interaction costs nothing. Use the new $D$ in $H,\eta,\delta$ and require $D>10$.

3. Retain the ordinary links, but integrate a pair of thicker slabs **only in the readings** as in case 1. Use positions constant on each of the two slabs. Then $D=L-w$ and the original constants $3b$ and $3$ work as before. The conditional means can be evaluated in arbitrary endpoint gauges since the integrated transfers contain the gauge projections.

In all three versions let $\widehat Y_s$ be the sum of the uncentered conditional means and $\widehat X_s$ its centered version. In (1) use $\widehat Y_s$ inside $\mathcal A_s$ and replace the integrated variance term $\mathbb E_1Y$ by
$$
  \int_0^1\|\widehat X_s\|^2 ds
      =\mathbb E_1Y-\int_0^1\mathbb E_s
                      [\operatorname{Var}_s(Y\mid{\rm retained})]\,ds .       \tag{9}
$$
Here the condition is on the links used to take the conditional means, even if the final scalar generator acts on all links. Identity (9) is total variance and (4). The subtracted integrand is the expectation of the sum of $\partial_s^2\log k_s$ on the two seams. The variance of the full score still bounds the endpoint error. Formula (2) applies with these changes. The strict locality assertion in §3 is for the original unintegrated readings and generator. Integrating a slab can introduce dependence across its entire spatial width.

One can partition the interval, choose a different model on every part, and sum the lengths. On a subinterval $[u,v]$, the endpoint term before the subtraction in (9) is $\mathbb E_vY-\mathbb E_uY$ and the Cauchy bound on the length acquires a factor $\sqrt{v-u}$. In particular on $0\le s\le g_*/b$, $g_*\le\min(b,1/32)$, one can pay directly $V D_4(g_*)g_*^4/4$ by [the compact seam calculation](WILSON_WEAK_SEAM.md#1-result-and-interpretation), or use the [winding-sensitive estimate](WILSON_SEAM_WINDINGS.md#6-consequences-and-limits) at small enough $g_*$. These separate estimates do not assume that a scalar spectral projection commutes with conditioning.

## 5. A necessary size of the Poisson solution if the transfer test fails

For each version put $U_s=(\eta+\mathcal L_s)^{-1}X_s$, taking the corresponding score. A sufficient test is
$$
    \eta\int_0^1\|U_s\|\,ds+\delta\sqrt{6bV}\le0.175 .
$$
The same is true with the root mean square. The first form tolerates larger responses on small sets of $s$. With $m=4$, if the purity is below $0.94$ and $0.175-\delta\sqrt{6bV}>0$, the estimate requires
$$
 \boxed{\displaystyle
     \frac1V\int_0^1\|U_s\|^2 ds
        >\frac{H^2}{64J^2 V}\left(0.175-\delta\sqrt{6bV}\right)^2 .}        \tag{10}
$$
For $D=L-O(1)$ and $b=o(L)$ the right side is asymptotic to $0.175^2 L/(4096 J^2)$. The factor $1/V$ is per **spatial** site. At fixed $b$, growth strictly slower than $L$ along any sequence of such boxes suffices for some finite starting size. For refinement, a successful size must stay bounded in physical units to give a common physical floor. This latter condition does not follow from eventual success at each coupling.

By [the time identity](WILSON_LOCALIZED_POISSON.md#4-a-time-integral-and-a-converse-test), the left side times $\eta^2 V$ equals the integral of a weighted equilibrium autocorrelation of the specified score. This interpretation requires a quantitative upper bound, including errors if one cuts off the time integral. No empirical relaxation rate is used here.

As a check in an already controlled regime, use the [unequal-link theorem](WILSON_UNEQUAL_LINKS.md#1-result) at $b=3/4$. In the original diffusion the scalar gap there is at least $0.036$ uniformly in $s$. Thus the first term of (2) at the exact optimum is at most $\eta\sqrt{6bV}/(0.036+\eta)$. It tends to zero like $L^{-1/2}$. The resulting size threshold is very large. In that regime the direct transfer proof gives a much better rate. The purpose of this test is to need only one specific response in a regime where a global scalar gap bound may fail.


## 6. A direct residual test

There is a version of (2) for which no two extensive numbers need to be subtracted numerically. In a local model choose a trial $h_s$ and form the **uncentered** local sum
$$
         D_s=Y-\mathcal B_s h_s .
$$
Expand and combine terms algebraically before imposing any inequalities. Suppose one has a decomposition
$$
      D_s=a_s+\sum_i d_{i,s}+\sum_\alpha r_{\alpha,s},\qquad
              \mathbb E_s[d_{i,s}\mid B_i^c]=0,                     \tag{11}
$$
where $a_s$ is deterministic, $B_i$ is an update region and $d_{i,s}$ reads only a specified support $S_i$. For example $(1-P_{B_i})f$ has the required property for a conditional expectation $P_{B_i}$. The $r_{\alpha,s}$ are arbitrary remainders, each within $e_{\alpha,s}$ in $L^2$ of a constant, possibly different for each term. Let $\mathcal N$ consist of ordered pairs $(i,j)$ with $S_i\cap B_j\ne\varnothing$ and $S_j\cap B_i\ne\varnothing$, including the diagonal for all nonzero terms. Put
$$
    B_s^2=\sum_{(i,j)\in\mathcal N}\mathbb E_s d_{i,s}d_{j,s},\qquad
    C_s^{\rm tr}=\mathcal E_s(h_s,(\mathcal L_s+2\eta)h_s).
$$
Both are nonnegative. The first is precisely the squared norm of the sum of the conditional differences, because each omitted pair vanishes by conditioning. One may replace that sum by the upper bound $\sum_i \deg_{\mathcal N}(i)\mathbb E d_{i,s}^2$ by the elementary two-square inequality. Since $\mathcal B_s h_s$ has zero mean, (5) gives
$$
        I(h)\le \int_0^1\left[
              \left(B_s+\sum_\alpha e_{\alpha,s}\right)^2
                                  +\eta^2 C_s^{\rm tr}\right]ds .      \tag{12}
$$
Here $C_s^{\rm tr}=\|\mathcal L_s h_s\|^2+2\eta\mathcal E_s(h_s,h_s)$ can itself be computed as a sum of local energies. This bound applies even to interval enclosures where an absolute error on the endpoint energy in (1) is too large. It has a different cost. It requires a small norm for the remaining uncentered terms modulo constants. For order $V$ terms of bounded overlap a uniform $o(V^{-1/2})$ conditional residual suffices for the first sum to vanish, whereas a general uniformly controlled remainder needs $o(V^{-1})$. No such construction at large $b$ is assumed.

## 7. Size and finite checks

At $b=2.30$ and $L=8192$ the full-model bound on $\delta\sqrt{6bV}$ is $5.25\,10^{-19}$. For link heat bath the allowance in (10) for the per-site mean square exceeds $0.0067756$, for link diffusion $0.0012808$, and for the temporal-gauge slice heat bath with $w=1$ it exceeds $0.0152453$. These are **sufficient allowances**. The absolute integrated threshold in (2) divided by the crude $6bV$ is only about $6.31\,10^{-17}$. Direct subtraction of two uncontrolled floating-point estimates is inadequate. At the separately controlled $b=3/4$, the example at the end of §5 gives an angle bound $<0.12948$ at $L=2^{32}$.

The [replay](scripts/wilson_seam_poisson.py) checks the cutoff inequalities on 6,360 pairs and verifies (5) on fifteen finite binary rings with site heat baths. For the latter the linear space of centered two-spin monomials is invariant. The conditional spin means are linear in the neighbors, and differentiation of the exact ring transfer gives the covariance row. On the smallest rings it also enumerates all spin configurations and checks that generator action and covariance row independently. The binary calculations use exact rationals. The [outward-rounded record](data/wilson_seam_poisson.json) agrees at 192 and 320 bits. The [Lean statements](UnifiedTheory/Audit/WilsonSeamPoisson.lean) cover finite localization and scalar implications. None of these arithmetic checks supplies the Wilson response at an unproved coupling.
