# A sharp separation of orientation and scalar fluctuations in the bulk Wilson measure

29 December 2026 · Proof for review · [Periodic states and mirrors](WILSON_PERIODIC_MIRRORS.md) · [Scalar susceptibility](WILSON_BULK_SUSCEPTIBILITY.md) · [Finite calculations](scripts/wilson_bulk_mirror_checks.py) · [Lean deductions](UnifiedTheory/Audit/WilsonBulkMirror.lean)

## 1. The claim

Take **any periodic Gibbs state** $\nu$ on $\mathbb Z^4$ for isotropic $SU(2)$ Wilson action at $b\ge1$. Use each positive plaquette orientation $\alpha$ once, based at its lower corner. Let
$$
 Y_\alpha(x)=b\big(X_\alpha(x)-\nu X_\alpha(x)\big),\qquad
 X_f=1-\tfrac12\operatorname{Tr}U_f .
$$
Write $C_b(x)$ for the stationary $6\times6$ covariance, $M_b$ for its positive Fourier measure, $dp$ for probability Haar on the four-torus and $s(p)=\max_j|\sin(p_j/2)|$. Use one consistent Fourier convention for fields and kernels. Put $P$ equal to the orthogonal projection on the closure of finite curls, and let
$$
 G_{\alpha\delta}(x)=\frac32|P_{(0,\alpha),(x,\delta)}|^2,\quad
 u=(1,\ldots,1)^T,\qquad Q=I-uu^*/6.
$$
The kernel $G$ is absolutely summable by the square summability of each projection row.

The following estimates use no bound on ratios of partition functions and no hypothesis on the renormalization flow. They concern the infinite-volume state at each $b$.
$$
 \begin{split}
 M_b(dp)&=a_b uu^*\,\delta_0(dp)+S_b(p)\,dp,\qquad
              0\le a_b\longrightarrow0,\\
 0\preceq S_b(p)&\preceq C s(p)^{-2}I,\qquad
              Q S_b(p) Q\preceq C Q,                              \tag{1}\\
 \operatorname*{ess\,sup}_{p}
 \left\|D(p)(S_b(p)-\widehat G(p))D(p)\right\|&\longrightarrow0,
 \qquad D(p)=Q+s(p)uu^*/6 .                                       \tag{2}
 \end{split}
$$
All constants and errors are uniform over the choice of state. In particular the unweighted covariance converges in operator norm on the five-dimensional orientation subspace at every momentum, in the essential supremum sense. This is convergence for arbitrary finite readings with coefficients of sum zero among the six orientations at each site. On the full space the densities converge in $L^r$ for $1\le r<2$. The possible atom in (1) is absent if the state is translation ergodic.

The method adapts [the finite-volume comparison](WILSON_PLAQUETTE_LIMIT.md) to bulk states. The different point here is the use of opposite monotonicities in two infinite clocks. It avoids any exchange between a shifted and an unshifted thermal trace. The [three-dimensional infrared paper](https://hexagonmath.org/pdf/2612.10218v1) discusses earlier infinite-volume arguments and the obstacle in its single-link proof at dimension four. Our constant for the unscaled energy in (1) is $C/b^2$ with $C$ unspecified. The order of limits matters.

## 2. Moments, the local limit and a uniform lower comparison

Let $f(t)$ be the infinite-volume log partition per site for exponent $-t\sum X_f$. It exists by tiling with fixed cubes, deleting boundary faces with cost at most $2t$ each, and then increasing the cube side. Write $A(x)=\sum_\alpha A_\alpha(x)$, where $A_\alpha$ is the average of the four parallel prices of orientation $\alpha$ in the unit four-cell at $x$. For a cube $B$ of $L^4$ lower corners put $A_B=\sum_{x\in B}A(x)$. For $t$ with $b-t>0$,
$$
                \log\nu e^{t A_B}\le L^4(f(b-t)-f(b)).            \tag{3}
$$
In fact reflect the cube across a bounding site plane. Reflection positivity and Cauchy–Schwarz with the constant give $(\nu e^{tA_B})^2\le\nu e^{tA_{2B}}$ where the rectangle doubles in that direction. The price pattern is even under this reflection, with all boundary multiplicities retained. Use the [periodic mirror argument](WILSON_PERIODIC_MIRRORS.md) and double repeatedly in all four axes. The specification inside the growing box compares the final log expectation to the difference of ordinary log partitions with an $O_{b,t}(\text{surface})$ error, uniformly in the exterior. Each interior plaquette occurs with total weight one. This proves (3).

The [direct mean estimate](WILSON_MEAN_DIRECT.md#6-a-separate-refinement-from-the-shared-walls) by integration over fixed real intervals and passage to the pressure limit gives
$$
                 -b f'_\pm(b)=9/2+O(b^{-1/29}).
$$
Indeed one can first bound each pressure secant between the integrals of the two uniform finite-volume bounds and then shrink its interval. Both one-sided tests in (3) therefore give $b\nu A=9/2+o(1)$. Permutation symmetry gives $b\nu X_f\to3/4$. Using $t=b/2$ and $L=1$ in (3) gives $\nu\exp(bX_f/8)\le C$, since $f(b/2)-f(b)$ is bounded. Bounded $b$ can be covered by enlarging $C$.

For completeness the [local Gaussian argument](WILSON_LOCAL_GAUSSIAN.md#3-one-ward-identity-for-all-windows) now needs just the single-link specification. Transport $\sqrt b\,\operatorname{Im}U_f$ into a common frame along fixed paths. In a fixed finite box a loop is a product of conjugates of finitely many faces and inverses. The moment estimate makes changes of transport negligible in all fixed moments. For each link being varied choose all paths to avoid it. Left rotation in a transported unit color, at speed $1/\sqrt b$, has zero Haar divergence. In a subsequential limit $B$ of the transported variables its integration by parts gives
$$
     \mathbb E D_{d\eta}F(B)=\mathbb E[F(B)B(d\eta)]
$$
for every finite color one-form $\eta$ and smooth bounded cylinder test with bounded derivatives. The six incident faces give the signed curl by differentiating the quaternion product. The derivative of the action is the corresponding signed sum of the scaled imaginary parts, with vanishing error by the loop estimate. The characteristic functions on finite curls thus give a Gaussian isometry $T$ on their closed span. Testing by each individual coordinate $B_\delta$, by truncation, gives
$\mathbb E|B_\delta-T(P\delta)|^2=\mathbb E B_\delta^2-\|P\delta\|^2$ per color. Each projection diagonal is $1/2$ by symmetry and rank three of the curl image at almost every character. Summing over the 18 coordinates at a point gives zero, since $b|\operatorname{Im}U_f|^2=b(2X_f-X_f^2)$. Every error vanishes. The scaled prices converge in fixed moments to half the squared norms of these three-color Gaussians. In particular
$$
            C_b(x)\to G(x)\quad\text{for each fixed }x.            \tag{4}
$$

We also have a comparison simultaneously for all finitely supported complex weights, or equivalently for measures,
$$
                 M_b\ \succeq\ (\widehat G-\epsilon_b I)\,dp,
                 \qquad\epsilon_b\downarrow0 .                    \tag{5}
$$
Here are details of the bulk passage in the [Dirichlet argument](WILSON_DIRICHLET_VARIANCE.md#2-boxes-and-the-boundary-condition). Pack a grid of closed boxes of side $R$. For a fixed finite reading use the interiors of the finitely many boxes meeting its support. Given the other links these interiors are independent. At fixed $R$ the boundary links can be gauged uniformly close to identity with probability tending to one, by tree gauge, the moment estimate, and simple connectivity of the boundary of the four-box. At identity boundary the unique zero in interior forest gauge is the flat one and the Hessian is the injective Dirichlet curl squared. The conditional quadratic calculation in [§§3–4](WILSON_DIRICHLET_VARIANCE.md#3-the-dirichlet-curl-and-a-moving-minimum) therefore gives the variance lower bound with the projection $P_R$ on the direct sum of the box interior curls, up to $o_R(1)\|w\|_2^2$ as $b\to\infty$ for fixed $R$. It projects out all affine terms before passing to the local Gaussian integral. The error is per unit squared weight, so no joint good-boundary event is required.

For detail on the projection error, extend the interior links by zero. Their curls have no support in another interior. We have $P_R\le P$ and the deficit per site averaged over the $R^4$ grid shifts is $3-(3R+1)(R-1)^3/R^4=O(1/R)$ by the interior rank. Each orientation deficit is nonnegative. For $W=\operatorname{diag}(w)$,
$$
 \|P W P\|_{\rm HS}^2-\|P_R W P_R\|_{\rm HS}^2
       \le 2\sum_f |w_f|^2(P-P_R)_{ff}.
$$
Expand in the two orthogonal ranges and drop projections in the terms involving the deficit. Averaging over shifts and then taking $R$ large proves (5), since the Gaussian quadratic form is $3\|PWP\|_{\rm HS}^2/2$. Positivity against finite trigonometric vector tests gives the measure form by approximation.

## 3. What the two signs of reflection give

Write $v$ for an axial unit step or $e_i\pm e_j$, and $L_v=\{x:x\cdot v=0\}$. Advance by $v$ in the clock and translate by elements of $L_v$ in the wall. For a diagonal this describes an index-two sublattice. Reflection positivity gives a self-adjoint positive contraction $T$ on the reflected half-space Hilbert space, with commuting unitary wall translations. To see this without a spectral assumption, translate a positive-side function one step deeper into the half-space. The reflected form makes the shift symmetric by translation invariance, and its quadratic form is positive by reflection halfway along the step. The halfway mirror is allowed in (1) of the [mirror note](WILSON_PERIODIC_MIRRORS.md#1-claim-and-scope). The squared reflected norms of all successive shifts are bounded by the ordinary second moment and are log convex by Cauchy–Schwarz. They are therefore nonincreasing, including for null vectors. This proves contractivity on passage to the quotient and completion.

Consider a real centered mark supported in a strip of length $a$ steps, $a=0$ or $1$, even or odd under reflection about its middle, with sign $\sigma$. Use the left boundary as the reflection plane. In transverse Fourier variables the covariance at distance $m\ge a$ in steps is the signed measure
$$
                       \sigma\int_{[0,1]}r^{m-a}\,\rho(dr,d\xi)  \tag{6}
$$
for a positive measure $\rho$. Indeed the translated reflection by $a$ steps gives $\sigma$ times the original mark. Apply the joint spectral theorem to the mark and the transverse translations. Reflection gives the same covariance in reverse time. The case $a=1$ has a free contact at $m=0$.

Here and below a density comparison along a frequency line is understood for almost every transverse frequency. One rigorous way to obtain it is to disintegrate (6) and the physical positive Fourier measure over the transverse marginal of the contact. The transverse measure at $m=a$ is dominated in modulus by the contact, by integrating a phase of modulus one. For $a=1$ the free contact contributes a constant in the clock angle. For $r<1$ the kernel multiplying $\sigma$ in addition to that contact is
$$
       g_r(\theta)=2\,\frac{\cos\theta-r}{1-2r\cos\theta+r^2}.
$$
For $a=0$ and sign plus the kernel including contact is the Poisson kernel $(1-r^2)/(1-2r\cos\theta+r^2)$. These formulas follow from Fourier series, or first by Abel damping. At $r=1$ the two-sided series gives an atom at zero, with the constant removed when the contact was separate. In the negative-sign case its coefficient must vanish by positivity. Thus:

* Even marks have densities nonincreasing in $|\theta|\le\pi$, with a possible atom at zero.
* Odd length-one marks have densities **nondecreasing** in $|\theta|$, with no atom in that clock.
* For either length of an even mark, the density $H$ satisfies
$$
 H(\theta)-H(\pi)\le
 \frac{\cot^2(\theta/2)}{\cot^2(\eta/2)}
        [H(\eta)-H(\pi)]\quad(0<\theta\le\eta<\pi).               \tag{7}
$$
For each kernel the ratio of differences is the ratio of $1+\cos$ times the inverse ratio of $(1-r)^2+4r\sin^2(\cdot/2)$. Bounding the latter by the corresponding inverse ratio of squared sines proves (7). Use limits at $\pi$. The comparisons also hold as comparisons of measures in $\xi$, so a bound at angles in a fixed interval controls the absolutely continuous part even if the contact has a singular transverse marginal.

## 4. Regularity off the exceptional characters

All the raw $Y_\alpha$ have second moments bounded uniformly. For any fixed covariance entry and any $v$ as in §3,
$$
 |\Delta_v^k C_b(x)|\le C_k(1+|x\cdot v|)^{-k},\qquad
             \Delta_v H(x)=H(x+v)-H(x).                         \tag{8}
$$
At large positive separation insert the two marks on opposite sides, leaving a free gap of $m\ge c|x\cdot v|-C$ steps. A residual displacement in the wall is unitary, and a possible one-height remainder in a diagonal direction is absorbed in one mark. This gives $T^m(1-T)^k$ in a pairing of norms bounded by the ordinary second moments, using the reflected left mark. Its norm is at most $\sup_{[0,1]} r^m(1-r)^k$. Negative separations reverse the argument after a bounded translation. Small separations use ordinary Cauchy–Schwarz.

In particular for every $j$,
$$
               |\Delta_{2e_j}^{16} C_b(x)|
                         \le C(1+|x|_\infty)^{-8}.               \tag{9}
$$
If $|x_j|\ge|x|_\infty/2$ use (8) in that axis. Otherwise take a maximizing $l$ and write $2e_j=(e_j+e_l)+(e_j-e_l)$. In the binomial expansion of the difference at least eight factors have one of the two large-separation directions. All other factors cost boundedly many translations. This proves (9).

By (4), (9) and summability, the Fourier measures multiplied by $(e^{2ip_j}-1)^{16}$ have continuous densities converging uniformly to the corresponding multiple of $\widehat G$. Consequently the original measures have uniformly bounded, uniformly converging densities on compact subsets off $\{0,\pi\}^4$. The remaining singular part is supported on that finite set. Each raw diagonal is an even mark in every ordinary clock, of length zero or one. By §3 any atom must have every coordinate zero. The same holds for the matrix by positivity.

At the origin the atom is the covariance of the projections onto translation-invariant random variables. Its range is scalar in orientation. Indeed if an invariant bounded real variable is used to reweight the state by a positive bounded density, the resulting translation-invariant state is again Gibbs. The variable is measurable modulo null sets outside any fixed finite set, by translating increasingly accurate local approximations off that set. The reweighted state therefore satisfies the same conditional laws, and [§6 of the mirror proof](WILSON_PERIODIC_MIRRORS.md#6-all-states-inherit-the-reflection) makes all its orientation means equal. Testing all these reweightings proves the assertion. Weak convergence of the matrix measures to $\widehat G\,dp$ by (4) and positivity shows $a_b\to0$.

For each raw diagonal density use (7) and monotonicity. For $|p_j|\ge\eta$ bound by the value at $\eta\in(0,\pi/2)$ with $\eta$ fixed. For $0<|p_j|<\eta$ use $H(\pi)\ge0$ and (7). The densities on the slice $|p_j|=\eta$ are bounded from (9). Taking a largest component gives the first density bound of (1). This reasoning can use typical $\eta$ in a fixed open interval and continuous representatives away from the exceptional set. It also gives
$$
           \operatorname*{ess\,sup}_p s(p)^2
                      \|S_b(p)-\widehat G(p)\|\to0.             \tag{10}
$$
In detail, near a nonzero exceptional character move one component approaching $\pi$ to $\pi-\delta$ in absolute value. Monotonicity bounds the limsup of each raw diagonal by the Gaussian value at the moved character. Send $\delta$ to zero and apply (5) and matrix Cauchy–Schwarz to the positive residual with $\epsilon_b I$ added. This gives uniform convergence off any neighborhood of zero. For a sequence tending to zero, (7) in a largest component bounds the limsup of $s(p)^2$ times each raw diagonal by $C\tan^2(\eta/2)$, because the Gaussian density is bounded and the comparison slice is at fixed positive angle. Let $\eta\downarrow0$. Positivity controls the remaining entries.

## 5. Controlling the five other combinations at zero

Choose three distinct axes $i,j,k$ and the cell mark
$$
                 F=b(A_{ik}-A_{jk}),\qquad v=e_i+e_j.
$$
Its support in height $x_i+x_j$ lies in $[0,2]$. It is odd under reflection at height one. The step $v$ has height two, so this is the negative-sign length-one case of §3. Let $f_b(p)$ be its spectral density in the full lattice. Its atom vanishes by §4. The measure seen on $\mathbb Z v+L_v$ has density
$$
       H_b(\theta,\xi)=\tfrac12\big(f_b(p)+f_b(p+\pi v)\big),       \tag{11}
$$
where $\theta=p_i+p_j$ modulo $2\pi$, and $\xi$ consists of $p_i-p_j$ and the spectator coordinates. Indeed the dual mapping has two preimages of equal Haar weight. This time $H_b$ is **nondecreasing** in $|\theta|$ at fixed $\xi$.

When $p$ tends to zero, fix $\eta\in(0,\pi/2)$ and replace $\theta$ by $\eta$, retaining $\xi$. Neither preimage at that angle approaches an exceptional character. By (9) the right side at the new angle is uniformly bounded. Equation (11) and nonnegativity bound $f_b$ near zero, with a constant independent of state and $b$. Also for $p\to0$ and $b\to\infty$,
$$
                 \limsup f_b(p)\le f_G(0)+f_G(\pi v)=f_G(0),      \tag{12}
$$
where $f_G$ is computed from $\widehat G$ with the same cell multipliers. For this, first use convergence at the fixed new angle and then let $\eta\downarrow0$. The last equality follows because both averages at $\pi v$ contain the factor $(1+e^{i\pi})/2$ in a missing direction. These sequence statements can be taken off a null set for each member of any sequence of states, using disintegration in §3. The comparison at $\eta$ can equally be averaged on an interval shrinking to $\eta$.

The raw difference $d=e_{ik}-e_{jk}$ of coordinate vectors differs from the cell multiplier by $O(s(p))$. Equation (1)'s first density bound thus gives a uniform upper bound on $d^*S_b d$ even at small nonzero momenta. By (10) the squared norm of the multiplier error in $S_b$ tends to zero as $b\to\infty$, $p\to0$. Apply the triangle inequality to (12) and use (5) for the lower bound. Together with convergence off zero,
$$
           \operatorname*{ess\,sup}_p
              |d^*(S_b-\widehat G)d|\longrightarrow0 .
$$
These differences span $u^\perp$, since the graph of two-element subsets with one common element is connected. Use (5) for mixed products by matrix Cauchy–Schwarz, first among the differences and then against $s(p)u$ using (10). This proves (1)–(2). The density convergence in $L^r$ follows by the integrability of $s^{-2r}$ in dimension four for $r<2$.

## 6. Interpretation for the gap

On finitely supported coefficients of sum zero among orientations at each site the comparison error is $o(1)\|w\|_2^2$ regardless of support size. There is no exceptional sequence of couplings in this assertion. The result also applies to a lattice derivative of the scalar channel by (2). It leaves a possible scalar excess at momenta approaching zero and says nothing about observables amplified beyond the ordinary variance scale. [The pressure comparison](WILSON_BULK_SUSCEPTIBILITY.md) treats the full linear variance at selected coefficients. None of these estimates gives a positive lower edge of the full interacting spectrum.

