# Why the blocked reference action has to change

26 December 2026 · Proof for review · [Matrix calculation](WILSON_ISOTROPIC_ALIASES.md) · [Exact tests](scripts/wilson_isotropic_reference.py) · [Data](data/wilson_isotropic_reference.json) · [Lean algebra](UnifiedTheory/Audit/WilsonIsotropicReference.lean)

## 1. Three tests for a proposed induction

[Route A MH1T §§1–2](mass_gap_swarm_20261221/route_a_pressure/MECHANISM_HUNT1T_WARD_INDUCTIVE_DEPTH_OB_ARCHITECTURE.md) proposes an action with a scalar constant, one or two running coefficients multiplying fixed unit-stiffness references, and a remainder of order $1/b$ in exponentially weighted second and third derivatives near identity. The step should carry $b$ to $b-O(1)$. [MH1U](mass_gap_swarm_20261221/route_a_pressure/MECHANISM_HUNT1U_ISO4D_KILL_G2_AND_G1_REINSERTION.md) proposes a single running coefficient with the isotropic path rule. [MH1V §2.3](mass_gap_swarm_20261221/route_a_pressure/MECHANISM_HUNT1V_SUPERBLOCK_G1_INNER_AND_UNIFORM_COVARIANCE.md) considers grouping a fixed number of steps to contract the derivative with respect to incoming perturbations.

Here are difficulties already present before the difficult derivative estimates.

1. Starting at **zero remainder**, Wilson produces a discrepancy of order **$b$** against every scalar multiple of Wilson, for both choices of kernel. Grouping any fixed number of steps still requires a different reference. In a stable flat expansion no fixed finite-range reference of unit stiffness and the symmetries below can be invariant even at quadratic order.
2. For the isotropic rule the [finite-torus Ward functional](WILSON_FLUX_WARD.md#1-a-large-box-estimate-for-gauge-invariant-actions) on a $4\times6^3$ output gives a spatial versus temporal difference of $(7100/62909)b+O(1)$ after one step from Wilson. Exact permutation symmetry holds on cubes. On different periods the permutation changes the geometry.
3. Even allowing an infinite-range reference, a condition imposed **only in an identity chart** permits incoming actions that give essentially zero stiffness after the step. An analytic local example is in §6.

These statements test the proposed inputs to the conditional iteration. They do not challenge the scalar iteration given its hypotheses or partition function preservation. The [fixed-lattice gap calculation](WILSON_MAGNETIC_INTERVAL.md) does not use this induction.

## 2. Why the quadratic test is necessary for the exact compact integral

Use the normalized $SU(2)$ observation with density $\exp(bm\,V\cdot B)/Z(bm)$ against probability Haar, $B=M/|M|$, 
$$
        m=\frac{\kappa |M|}{\sqrt{c+(1-c)|M|^2}},\qquad c=1/401,
$$
continuing $mB$ by zero. Here $M$ is the mean path quaternion. Take either the [isotropic 79 paths](WILSON_ISOTROPIC_ALIASES.md) with $\kappa=12$ or the [time-plane 79 paths](WILSON_RADIAL_DETERMINANT.md) with $(\kappa_0,\kappa_i)=(16/3,12)$. Start with $bS_W=b\sum_p(1-\operatorname{ReTr} U_p/2)$ and fix a positive number $J$ of steps and any fixed torus, using precisions $b\kappa+O(1)$ in those steps.

At identity the Hessian of the negative log of the final density is
$$
                        b K_J+O_{J,\mathrm{box}}(1),                  \tag{1}
$$
where $K_J$ is the flat Schur complement throughout the stack. Here is a direct justification to avoid any appeal to a uniform-in-depth expansion. The classical price is the Wilson input plus $\sum m(1-V\cdot B)$ at all observations. Fix internal gauges by rooted trees in each doubling cell from coarse to fine. At zero cost all input faces are identity. All detours agree with straight doubles, the pins align and at each next scale the faces are again identity. Since the final links are identity, each free link is identity in tree gauge. Indeed, close any link within a cell by its tree, and any crossing link by the two trees and a reverse straight double. The same reasoning for the linearized equations gives a positive Hessian on the integrated variables. This proves uniqueness and nondegeneracy, including the possible global holonomies. The argument applies equally to a smooth reference dominating a positive multiple of $S_W$ and vanishing at identity.

Off a fixed neighborhood of that minimum there is a strictly positive cost by compactness, persisting near identity output. This remains true where $M=0$, since the cost is continuous there. The factor $e^x/Z(x)$ is at most $C(1+x)^{3/2}$ for $x\ge0$ by integrating on a spherical cap. Up to two final-link derivatives cost only polynomial factors. Near the minimum $m$ stays positive. By the local Laplace expansion of $Z(x)$, $e^x/Z(x)$ has a smooth expansion in $1/x$ after factoring out $x^{3/2}$. Equivalently integrate $e^{-x(1-t)}\sqrt{1-t^2}$ on $[-1,1]$ near $t=1$. The ordinary finite-dimensional Laplace estimate now applies with two output derivatives. Translate to the moving minimum and reduce to a quadratic phase by the smooth positive square root of the integrated Taylor Hessian. The remaining smooth amplitudes after removal of scalar powers of $b$ and their first two derivatives are bounded, with positive leading amplitude. The Hessian of the minimum price is the Schur complement, proving (1). See also the [joint integral](WILSON_NORMALIZED_INTEGRAL.md) for growing stacks with the time-plane rule.

## 3. Two momenta rule out Wilson

Take momentum $q$ along time and a spatial link polarization. Use unitary Fourier normalization and put $s=\sin^2(q/2)$, $z=\sin^2(q/4)$ so $s=4z(1-z)$. The connectors of this link cancel because its momentum component is zero. All spatial aliases with a $\pi$ component vanish by the double link or by transverse averaging. The two temporal aliases remain in the same transverse polarization. For the isotropic rule the inverse Hessian on this axis obeys
$$
 f_0(s)=\frac1{4s},\qquad f_{J+1}=1/12+L f_J,\qquad
 L f=\frac{(1-z)^2 f(z)+z^2 f(1-z)}4 .                                \tag{2}
$$
Thus $L f_0=f_0-3/16$, $L1=1/4-s/8$ and $L s=s/16$. At the first step
$$
        K_1(s)=\frac{4s}{1-5s/12},\qquad
        K_1(1)=48/7,\qquad K_1(1/2)=48/19 .
$$
On every fixed output with time period a multiple of four, for any real coefficient $d$,
$$
 \max\{|48/7-4d|,\ |48/19-2d|\}
       \ \ge\ |48/7-96/19|/3=80/133 .                              \tag{3}
$$
The weighted derivative norm bounds both normalized Fourier quadratic forms by a constant times that norm, by summing the exponential row bound. Therefore even an optimal scalar subtraction leaves norm at least $(80 b/133-O(1))/C_\rho$. A constant term is irrelevant. For a split Wilson basis the spatial plaquettes vanish on both test fields, so a second coefficient cannot help.

For the time-plane rule the same test replaces $L$ in (2) by
$$
    L_{\rm plane} f=\frac{f(z)+f(1-z)}4,\qquad L_{\rm plane}f_0=f_0 .
$$
Then $K_1(s)=4s/(1+s/3)$, the two values are $3,12/7$, and the right side of (3) becomes $1/7$. This also applies to the spatial-only improvement of the Wilson input when its quadratic correction vanishes on these spatially constant modes. The obstruction holds for every fixed positive spatial pin variance, with a corresponding change of constants.

## 4. The required reference on an axis

For the isotropic rule the exact Wilson sequence is $f_J=f_0+a_J+c_J s$ with
$$
 a_0=c_0=0,\qquad a_{J+1}=-5/48+a_J/4,\qquad
 c_{J+1}=-a_J/8+c_J/16.
$$
In particular $a_J=-(5/36)(1-4^{-J})$, so the Wilson input does not return after any positive depth. For the time-plane rule the sequence is $f_J=f_0+(1-2^{-J})/6$.

Suppose a volume-independent translation and reflection invariant reference has spatial cubic symmetry, a stable flat expansion as in §2, and a strictly positive transverse symbol on this axis away from zero, with unit stiffness $K(s)=4s+O(s^2)$ near zero. At flat input constant gauge rotations make the color matrix scalar. Spatial symmetry and gauge invariance isolate the spatial link polarizations along the temporal axis. The same alias recursion holds for $1/K$. Invariance to leading order after any fixed $J\ge1$ forces $1/K$ to be a fixed point of the $J$-fold affine recursion. One may first take $b\to\infty$ on each fixed torus and use the density of the accessible momenta for a common finite-range stencil. On differences bounded at the pole the operator norms are at most $1/4$ and $1/2$ respectively. The unique fixed points are
$$
 \begin{array}{c|c|c}
 & f_* & K_*\\ \hline
 \text{isotropic} & (4s)^{-1}-5/36+s/54 &
              4s/[(1-s/3)(1-2s/9)]\\
 \text{time plane} & (4s)^{-1}+1/6 & 4s/(1+2s/3).
 \end{array}                                                        \tag{4}
$$
Neither precision is polynomial in $s$. A fixed finite-range stencil would be an even trigonometric polynomial on the axis, hence a polynomial in $s$. This excludes every such stencil under the stated hypotheses. The argument also applies to the sum of two fixed references whose coefficients divided by $b$ both approach one.

The isotropic precision has explicit Fourier coefficients. Put $r_\alpha=(1-\sqrt{1-\alpha})/(1+\sqrt{1-\alpha})$. Partial fractions give $K_*=36[(1-s/3)^{-1}-(1-2s/9)^{-1}]$, hence
$$
 \widehat K_*(n)=36(-1)^n\left[\sqrt{3/2}\ r_{1/3}^{|n|}
                             -(3/\sqrt7)\ r_{2/9}^{|n|}\right].
$$
This follows by summing two geometric series. A range-$R$ polynomial has zero coefficient at $R+1$. Uniform approximation to $bK_*$ with error $C/b$ thus requires
$$
                  R\ge 2\log b/|\log r_{1/3}|-O_C(1).
$$
This is a necessary range for a direct approximation of this quadratic term. A reference given by an exact recursion can retain the tail.

There is also a reflection test. In the convention allowing arbitrary half-space functions **including the fixed spatial links on the two reflection planes**, site reflection positivity of a smooth positive density $e^{-A}$ implies $\partial_{\theta X}\partial_X A(1)\le0$ for a variation $X$ on the open positive half. Localize the fixed-plane links near identity, then use approximate point masses at identity and at $\exp(tX)$ on the open half. Positivity of the resulting two-by-two kernel implies $A(0,0)+A(t,t)\le A(0,t)+A(t,0)$, using reflected coordinates for the negative half. Divide by $t^2$ and take the limit. Use a spatially constant link variation at time 1. The mixed derivative per spatial site is the temporal Fourier coefficient at 2. It is strictly **positive** for the isotropic $K_*$, and for $K_1$ by the geometric series in §5. For $K_1$ this persists on even periods at least four by periodization and hence for the exact density at large $b$ by (1). This rules out site positivity in this convention. It does not affect use of the underlying Wilson transfer matrix or imply failure of positivity for an algebra restricted to fewer functions.

## 5. The Ward projection sees the period

Use the midpoint second moment with shortest lifts, averaging ties, from [the Ward estimate (2)](WILSON_FLUX_WARD.md#1-a-large-box-estimate-for-gauge-invariant-actions). Summing a diagonal Hessian over all displacements except one restricts its symbol to that axis. Let $h_L$ be this moment for the isotropic $K_1$ when the distinguished momentum axis has even period $L$. Set $\tau=\sqrt{7/12}$ and $\lambda=-(1-\tau)/(1+\tau)$. On the infinite line,
$$
 \widehat K_1(n)=\frac{48}{5}\left(\lambda^{|n|}/\tau-\mathbf1_{n=0}\right).
$$
The infinite second moment with the factor $-1/2$ gives one. On the circle the coefficients are periodized, and the square is the squared distance $d_L(n)^2$ to $L\mathbb Z$. For $n\ge0$,
$$
 n^2-d_L(n)^2=2L\sum_{j\ge0}(n-(j+1/2)L)_+ .
$$
Sum the geometric series to obtain
$$
       h_L=1-\frac{2L}{\tau}\frac{\lambda^{L/2}}{1-\lambda^L},
       \qquad h_4=108/133,\qquad h_6=3436/3311 .                     \tag{5}
$$
For example the direct inverse Fourier coefficients at distances $1,2,3$ on the six-cycle are $(-5576,760,-200)/3311$. The signed moment is $-(H_1+4H_2+9H_3/2)$. On a rectangle the symmetric plane functional for axes $i,j$ is $(h_{L_i}+h_{L_j})/2$ at this order. On $4\times6^3$ the spatial minus temporal average is $(h_6-h_4)/2=7100/62909$. On a cube the two agree but even then $h_L\ne1$ at every fixed even period. The order of the large-volume and large-$b$ limits matters. One could instead define the coefficient using the infinite-volume symbol and keep finite-period corrections separately.

## 6. An independent counterexample to using only the local chart

Fix a sufficiently large fine cube of side divisible by four. Take a reference $S$ smooth on the compact group, with unit Ward stiffness, and add the following perturbation to $bS$. Let $\mathcal M$ contain all the isotropic path means, now at **every** fine starting point and in every direction. For testing the time-plane rule include also all its axis permutations at every starting point. Write
$$
 R_b=-b^2\sum_{M\in\mathcal M}(1-M\cdot M)^{\lceil b^8\rceil}.        \tag{6}
$$
The dot is the quaternion Euclidean inner product, extended bilinearly on complexification. This is a real analytic gauge invariant sum of fixed-range terms. The family of paths is closed under translations and the hypercubic group, including reversal of the central double. It vanishes at identity and its Hessian there is zero. On a small fixed complex identity chart $|1-M\cdot M|\le1/2$. Cauchy estimates on a slightly smaller chart give a weighted derivative bound $O_\rho(b^2 2^{-\lceil b^8\rceil})$ at orders two and three, since the supports and incidences are bounded. Thus (6) is inside every positive $A_*/b$ tube of the indicated type for large $b$ and has exactly zero Ward extraction.

There is a field annihilating every mean in (6). Write $\mathrm i$ for a fixed imaginary quaternion of unit length and use
$$
                U_\nu(x)=\mathrm i^{\sum_{\mu<\nu} x_\mu}.
$$
The field is periodic with all plaquette angles $\pi/2$ up to orientation. Each detour changes the straight double by a factor $(-1)^{\sum_{j\ne\nu}d_j}$ in terms of the signed offsets $d_j$. The order has no effect because all links commute. Each path law samples at least one transverse coordinate independently, and $\mathbb E(-1)^{d_j}=0$.

For the posterior of $U$ given final identity in a single step, let $E_b$ be the event that every $|M|\le b^{-2}$. In the radius $b^{-6}$ product neighborhood of the displayed field all means have norm $O(b^{-6})$. Therefore $-R_b\ge b^2|\mathcal M|-O_{\rm box}(b^{-2})$ there by Bernoulli's inequality, and the volume is bounded below by a fixed power of $1/b$ times a positive constant. Outside $E_b$ at least one term of the sum is at most $\exp(-b^4)$ before multiplying by $b^2$. The other contributions to the log posterior from $bS$ and the normalized pins are bounded in absolute value by $C_{\rm box} b$. Comparison of these two integrals gives $\mathbb P(E_b^c\mid V=1)\le e^{-b^2/3}$ for all sufficiently large $b$.

On $E_b$, the pin scores and their first derivatives in final log coordinates are $O(b^{-1})$, since $bm\le \kappa b^{-1}/\sqrt c$. Everywhere they are $O(b)$. The output Hessian equals the negative mean log-pin Hessian minus the score covariance. Consequently it is $O_{\rm box}(1/b)$, including its Ward moment. A claimed output with stiffness $b-O(1)$ and remainder $O(1/b)$ is impossible.

The counterexample in §6 attacks a quantifier over arbitrary incoming remainders. It is excluded by suitable global control of the incoming action. The zero-remainder calculation in §§2–5 uses the actual Wilson law and survives such a restriction.

## 7. What an induction would have to estimate

A bound on the derivative of a blocking map $\mathcal B$ at a reference $A$ estimates the difference $\mathcal B(A+R)-\mathcal B(A)$. Even a zero derivative would leave $\mathcal B(A)$ to estimate. For the steps above, a viable subtraction must include the transformed classical action at order $b$ and the regular determinant at order one, as in [the normalized integral (2)](WILSON_NORMALIZED_INTEGRAL.md#1-range-and-result), or give equally precise substitutes. A separate bound must prevent the rough-field changes of §6. Establishing such estimates uniformly through depth proportional to $b$, followed by control of the physical long-distance spectrum, is open.

