# Time-plane pins, their contraction and two tests on conditional screening

25 December 2026 AST · Proof for review · [Route B Hunt 2B](mass_gap_swarm_20261221/route_b_affinity/MECHANISM_HUNT2B_PIN_INFORMATION_APE2_FIBER.md) · [Earlier plane-preserving map](WILSON_BLOCK_REFLECTION.md#5-keeping-the-time-reflection) · [Replay](scripts/wilson_pin_reflection.py) · [Data](data/wilson_pin_reflection.json)

## 1. Conclusions

The useful new input in Hunt 2B is a small stencil that keeps time reflection. Both its full version and the 13/79-path plane-preserving sym27 rule of 23 December admit a uniform Gaussian iteration and a nonlinear conditional transmission estimate. They have sharp squared adjoint constants $3/4$ and $1/2$, respectively. The second is optimal among time-plane preserving averages in the class of §2. The straight-time version has a different behavior under iteration.

There are two counterexamples to the proposed screening argument. Individual link marginals can carry **zero** boundary information even when the cross ratio is positive. A pair of exactly flat fine and record configurations can have **negative** horizontal action Hessian of order $b$. We give replacements for the two failed inequalities. We also compute an exact sector of the flat conditional propagator and enclose the radial heat-kernel convexity intervals. No post-crossover coupling is certified by these calculations.

## 2. Sharp constants with time reflection

Use the counting norms of [the quadratic argument](WILSON_APE_CASCADE.md). A path goes out along distinct signed transverse **spatial** directions, takes two positive longitudinal steps and reverses the detour. Order matters. The following are weights per path, in units of $1/32$, indexed by the detour length starting at zero. Average then project to the unit quaternions with the straight path as fallback. Write $P$ for the derivative at identity.

| Map | Spatial output | Time output |
|---|---|---|
| Route B full | $(16,4)$ | $(64/5,16/5)$ |
| Plane-preserving sym27 | $(8,4,1)$ | $(4,2,1/2,1/12)$ |
| Route B straight time | $(16,4)$ | $(32)$ |

For the second row this is precisely the earlier independent binomial offset rule, uniform over orders of nonzero offsets. Write $v=(v_0,v_s)$ for a divergence-free field at the new scale, with time component first. Then
$$
 \begin{split}
  \|P_{\rm full}^*v\|^2
      &\le \tfrac34\|v_s\|^2+\tfrac{14}{25}\|v_0\|^2,\\
  \|P_{\rm plane}^*v\|^2
      &\le \tfrac12\|v_s\|^2+\tfrac14\|v_0\|^2 .                    \tag{1}
 \end{split}
$$
Each coefficient is attained by a constant field of its indicated kind. On a constant component, the connectors cancel. The mass of the path weights landing on each transverse parity is split across two fine edges in the longitudinal pair, each with that full weight. There are only four spatial transverse parities for a spatial output staying on its time plane and eight for a temporal output. Cauchy–Schwarz gives respective lower bounds $2/4$ and $2/8$ on the two constants for all such path mixtures. This lower bound also follows by testing against fields constant on the allowed fine edges of that orientation, using the net displacement two.

Here are details of the upper bounds. Put $z_i=v_i(a)-v_i(a-\hat i)$, $t=z_0=-\sum_{i=1}^3 z_i$ and $Z=\sum_{i=1}^3\|z_i\|^2$. For a fine pair of spatial direction $i$ in an even time layer let $S$ be the set of odd transverse spatial positions and $h=|S|$. There are $2^h$ abutting bases. For each base the two terms in outward and inward order are
$$
       A_h v_i(a)+H,\quad A_h v_i(a-\hat i)-H,\qquad
       H=C_h\sum_{j\in\{1,2,3\}\setminus(S\cup\{i\})}z_j+E_h t .
$$
All terms use that base, with translation as in [the pair construction](WILSON_APE_CASCADE.md#2-combining-the-connectors). Entries in the table are still in units of $1/32$.

| Map | $A_0,A_1,A_2$ | $C_0,C_1,C_2$ | $E_0,E_1,E_2$ | Time pair $A'_0,A'_1,A'_2,A'_3$ |
|---|---|---|---|---|
| Full | $16,4,0$ | $4,0,0$ | $16/5,0,0$ | $64/5,16/5,0,0$ |
| Plane | $8,4,2$ | $6,1,0$ | $14/3,2/3,1/6$ | $4,2,1,1/2$ |

Indeed the first term uses all orders of the $h$ transverse steps. To use a connector, order the $h$ previous steps, take the specified signed step, then sum over completions on the remaining transverse axes. For the time-path contribution to a spatial connector at $h=2$ in the second row this gives $2!/12=1/6$. Time edges have no connectors. Spatial edges in odd time layers have no terms.

Bound each base sum by $2^h$ times the sum of squares, then sum over locations. The leading spatial and temporal coefficients are $2\sum_h\binom{2}{h}4^h A_h^2$ and $2\sum_h\binom{3}{h}4^h (A'_h)^2$. The correction to the spatial sum from the connectors is
$$
  \sum_{i,S}4^h(2 A_h\langle z_i,H\rangle+2\|H\|^2)
  =
  \begin{cases}
       -96 Z+(416/25)\|t\|^2 &\text{full},\\
       -40 Z-(56/3)\|t\|^2  &\text{plane}.
  \end{cases}                                                        \tag{2}
$$
This follows by expanding and using $\sum z_i=-t$ on the spatial indices. Since $\|t\|^2\le 3 Z$, both corrections are nonpositive. Divide by $1024$ to get (1). The replay constructs all 64 fine rows for each rule from the signed paths, checks the unreduced identities including divergence and tests (2) on a determining set for quadratic forms over the rationals.

### Iteration

The assertions (2)–(6) of [the quadratic estimates](WILSON_APE_CASCADE.md) and (1)–(3) of [the nonlinear comparison](WILSON_PIN_CASCADE.md) hold with any sequence from the original two rules and the first two rows of our table. Use $\kappa=3/4$ in the quadratic proof. Gradients still telescope. The signed detours give real midpoint symbols, with the normalized low branch $I/2+O(|k|^2)$ because any connector carries the longitudinal difference times an odd transverse sine. A bounded square filling to the straight path suffices for the tree estimates. Neither isotropy nor permutation symmetry between time and space is used. In §3 of the nonlinear argument change the maximum path length six to eight and the recursion multiplier 12 to 16. The geometric sum $\sum_{h<i}16^{i-1-h}(1+4^h)\le C16^i$ still gives $C D^4$ with $D=2^j$. The same fixed-neighborhood counts, smooth derivatives near identity and Haar gauges apply throughout. In particular the allowed regime is still $b\ge C_\eta D^{20+\eta}$ and the transmission exponent is at least $c/(1+j)$ per last-grid tick under the stated size conditions.

In contrast, repeating the straight-time option breaks the uniform lower comparison $K_j\ge c d^*d$ in that proof. Prescribe a purely temporal terminal field $y$ constant in time, alternating along one spatial coordinate of even coarse period. Take the original temporal links supported on the retained spatial columns, with value $y/D$ there at all fine times. Set all spatial links to zero and take every next field equal to its exact linear observation. This gives the prescribed data. The cost is at most $12\|y\|^2/D$ by the spatial difference bound, while $\|dy\|^2=4\|y\|^2$. The obstruction concerns this particular uniform comparison. A single straight-time step still has the one-step conditional estimate.

## 3. What reflection gives

Consider a fixed finite spatial torus, the stationary strictly positive Wilson cylinder, and one or more successive time-plane rules. Write $D$ for the stride and $Q$ for the fine Perron Markov operator. At a time cut use the state $Z$ consisting of the spatial fine slice and all sampled spatial slices there through the last level. Its transition is
$$
                         R=J^*Q^D J,
 \qquad Jf=\mathbb E[f(Z)\mid U_{\rm sp}] .
$$
Indeed an unobserved coarse slab integrates to one given the fine field. The conditional samplings at distinct planes are independent. Given $Z$ the past and future slabs are independent and their laws are reflections, including reversal of temporal links. This proves time-site reflection positivity by conditioning. On an even periodic cylinder one conditions on the two planes. These assertions also hold for mixtures of the listed steps in a fixed order.

For a future reading $F$ let $\Phi F=\mathbb E[F\mid Z]$. The positive-time Hilbert space for the final observations is the closure of this range in $L^2(Z)$. Translation one observed tick into the future acts by $R$ there, since $\Phi(\tau F)=R\Phi F$. This is a reducing subspace by self-adjointness. The nonzero observable spectrum is therefore a subset of the nonzero spectrum of $Q^D$, using $JJ^*=1$. The Hilbert space can contain more than functions of the final spatial slice. For example, at a single step with strictly positive finite noise there is no Markov cut at that slice alone.

To see the latter assertion, take $F$ the real part of a spatial winding product around a simple coordinate circle on the observed grid, with period at least three. Then $h(U)=\mathbb E[F\mid U_{\rm sp}=U]$ is invariant under fine gauge changes and nonconstant. Each noisy link contributes a strictly positive mean multiplier by centrality and the positivity of the derivative of the pin normalizer. Compare neighborhoods of identity and of a flat central sheet with negative holonomy. All detoured paths give the straight value on the two central configurations. With $Y_k$ the observed spatial slice at time $k$,
$$
 \operatorname{Cov}(F(Y_{-1}),F(Y_1)\mid Y_0)
                 =\operatorname{Var}(Q^D h(U_0)\mid Y_0)>0 .         \tag{3}
$$
The posterior has full support, and the fine transfer is injective on invariant functions. Indeed multiplication by the spatial half-weight is invertible on a finite slice. On the invariant space the intervening product convolution is strictly positive by the exponential tensor-moment argument of [the weak-pin proof](WILSON_WEAK_PINS.md#2-the-noisy-exponent). Gauge averaging leaves that space fixed. Conjugation to the Perron representation preserves injectivity.

In fact the process of spatial slices alone has no finite Markov order. For $r$ intervening spatial readings all equal to the same $y$, let $M$ multiply by the likelihood of $y$ given the fine slice, averaged over fine site gauges. This averaging is justified between successive projected transitions. The two-end bilinear form on $1,h$ is given, before normalization, by
$$
        T M T M \cdots M T,\qquad T=Q^D
$$
with $r$ multipliers. It is strictly positive definite on their span since it equals $T^{1/2}(T^{1/2}M T^{1/2})^r T^{1/2}$ and $M$ is bounded below by a positive constant. The two by two Gram determinant is positive. Continuity in the readings yields positive conditional covariance on a neighborhood of positive probability for every $r$.

In particular (2.1) of Hunt 2B gives time reflection, but taking powers of a kernel built solely from an adjacent pair of spatial records does not in general give the many-time law. Reflection around fine odd planes at a single step also gives a half-grid inequality on spatial probes with **no crossing links**. The supports can reach the shared fine plane but stay in their own closed half, with separate auxiliary draws. This observation applies even to isotropic one-step APE2 for the restricted probes. The all-direction unit-cell chessboard bound [(5) of the transmission proof](WILSON_PIN_TRANSMISSION.md#2-exponential-moments-for-scattered-local-variables) uses reflections through all the corresponding *site* planes and a specific Wilson partition comparison. Time reflection alone gives the reflection step for time strips. It does not provide that four-dimensional conclusion for the effective action.

## 4. Repairing the cross-ratio estimate

The marginal premise (1.1) of Hunt 2B does not imply its (1.2) as written. In an ordinary Wilson arm with no informative record, every individual interior spatial link has Haar marginal for every pair of fixed spatial end cuts. Change gauge at one endpoint of the link in the interior. This also applies with a coarse record whose anchors avoid that slice, by gauge covariance. The sum of marginal distances is then zero. The unobserved arm has strictly positive cross-ratio diameter at every finite length $r\ge2$ and $b>0$. Otherwise its kernel would factor into a product of a function of each end, so the $r$th transfer power would have rank one, contradicting the injectivity just proved. One can also add a spatial pin strictly inside on a different plane. For fixed finite positive strength on that plane the transfer sandwich remains injective on the invariant space after gauge averaging. The marginal distances on the unpinned adjacent plane remain zero.

**Update on [Wave 104, Patch MH2B-1](mass_gap_swarm_20261221/route_e_redteam/AUDIT_WAVE104_COLUMN_SPECTRUM_AND_MH2B.md#L59).** The same counterexample applies after adding the individual temporal link marginals to the sum. Every last-step temporal link also has an endpoint at the free interior slice, hence Haar marginal. The issue is the dependence among the three factors. A sum of their costs under a single coupling does work, but taking the three infima separately can reduce that sum to zero.

Here is a sufficient replacement for a last step untouched by the record, allowing arbitrary factors depending only on the outer cut. For each outgoing spatial edge $e$ of the last cut $y$, let $S_e$ be the other three sides of its time plaquette, oriented so the coupling is $b\,y_e\cdot S_e$. Thus $S_e$ is the previous spatial link transported using **both** temporal links. Define
$$
  \epsilon=\sup_{x,x',y}\ \sum_e
        |\mathbb E_{x,y,A} S_e-\mathbb E_{x',y,A} S_e| .
$$
Then
$$
                 \Delta(K_A)\le \pi b\,\epsilon .                   \tag{4}
$$
Differentiate the log ratio in $y$ along simultaneous shortest geodesics. The outer-only factors cancel, and each derivative has norm at most $\pi$. This proves (4). A sum of Wasserstein distances of the individual **transported** variables suffices, or a joint coupling controlling the three constituent links. In a gauge where precisely these last temporal links are fixed to identity by rotations of the previous slice, use the marginals *in that gauge*, including the transformed law of every other interaction. For a heat-kernel last step use the transported variables' Wasserstein distances and the Lipschitz bound on $S\mapsto (\log K_b)'(y\cdot S)S$. Pins involving both the interior and the outer cut add their own score terms. In applications an unobserved last step avoids these derivatives.

The seven-star assertion needs its local squared influence inequality under the actual exterior metric. A transitive permutation action on 24 incidences by itself does not turn an operator norm into the stated factor $1/24$ per neighbor. For example the identity between two copies of Euclidean 24-space is permutation equivariant with unit norm and has unit response to a coordinate input. One must track whether an input on a neighboring star already denotes a sum over all its spokes, how its two incident spokes enter a plaquette, and how that sum is charged in the sweep. The orbit matrix calculation alone does not make this check.

## 5. A flat counterexample and a valid small-field comparison

On any fixed even torus let every fine link be $1$ and let every coarse target in a specified direction $\mu$ be $-1$, with all others $1$. **All** plaquettes on **both** grids are identity. Each path mean is nonsingular. This is a critical point for the fine Wilson action with the record pinned. Vary each fine $\mu$ link as $\exp(sA)$ for a fixed unit imaginary quaternion $A$, leaving every other link unchanged. Fine plaquettes are unchanged along the entire curve. Every path for $\mu$ gives $\exp(2sA)$ and all other outputs remain $1$. Hence the second derivative of the negative log density divided by squared speed is
$$
               \frac{-4\alpha b\ \#\{\text{coarse sites}\}}
                       {\#\{\text{fine sites}\}}=-\alpha b/4 .        \tag{5}
$$
The tangent is divergence-free and in particular horizontal for gauges fixed at the retained sites. At a critical point it gives the same quotient Hessian. The internal gauge action is free, by propagation along cell trees from the fixed sites. Any Ricci and orbit-volume terms for the fixed smooth metric are finite here and independent of $b$. Thus (2.2) in Hunt 2B fails for sufficiently large $b$ even at $\delta=0$. The sign persists in neighborhoods at fixed sufficiently large $b$. This has no implication of long-range propagation for typical records.

Here is a volume-uniform substitute for the action Hessian. Use the product round metric on the fine links. Let $\lambda_*>0$ be the infimum of the **whole real Bloch spectrum on horizontal fields** of the flat Hessian divided by $b$. For a fixed positive $\alpha$ assume throughout
$$
           |1-U_p|\le\delta,\qquad |V_f-B_f(U)|\le\delta .
$$
For any of the listed rules and sufficiently small $\delta$,
$$
  b^{-1}\operatorname{Hess} S(U;V)[v,v]\ \ge\
      (\lambda_*-C_\alpha\delta^{2/3})\|v\|^2
                 \quad(v\perp\operatorname{ran}G_U),                \tag{6}
$$
where $G_U$ is infinitesimal internal gauge change and $S$ includes the pins. No numerical threshold for $\delta$ is asserted.

To prove this, work first on the infinite flat grid. Internal scalar fields vanish at even anchors. The paths to those anchors give $\|u\|\le C\|G_1u\|$ by a bounded-length sum and bounded overlap. To bound a horizontal $v$ from below, add an internal gradient to set the 15 tree values to zero in each cell. This only increases the norm and does not change the curl and pin rows. The local tree estimate [(8) here](WILSON_PIN_TRANSMISSION.md#4-a-finite-range-uniformly-positive-comparison-matrix) controls every remaining component by a bounded number of those rows with bounded overlap. This proves $\lambda_*>0$. The same proof works at each real momentum. The gradient bound and the exact vanishing of the flat Hessian on internal gradients imply that for a fixed large $c_\alpha$ the augmented operator
$$
       L_U=b^{-1}\operatorname{Hess} S(U;V)+c_\alpha G_U G_U^*
$$
is bounded below by $\lambda_* I$ at the flat aligned reference. It has uniformly bounded entries and fixed finite range on the specified tube since the paths differ from the straight path by $O(\delta)$.

On a lifted box of side $O(R)$ choose ordered coordinate paths from a corner as a gauge, transforming targets at their endpoints too. Commuting a unit step past the later parts of the coordinate path uses at most $C R$ fine squares. Hence all links in this frame, and by alignment all targets on interior stencils, differ from identity by at most $C R\delta$. This change acts isometrically on the tangent and internal gauge spaces. Smoothness on the fixed stencils gives a local operator comparison with the flat aligned reference of error at most $C_\alpha R\delta$ by bounded row and column sums. This applies to test vectors supported in the box with a fixed margin, including all terms on their support.

Localize by translates of real cutoffs of diameter $O(R)$ whose squares sum to one and whose squared differences summed over translates are $O(R^{-2})$ across any fixed stencil. For instance translate a product tent by every integer site and divide by the common square-sum norm. In the quadratic form the error is bounded by $C_\alpha R^{-2}\|v\|^2$ because the sum of products at $i,j$ equals one minus half that squared-difference sum. On a finite torus this argument can be applied to repeated lifts on arbitrarily large periods, dividing by the number of copies. We obtain a lower bound $\lambda_*-C_\alpha(R\delta+R^{-2})$. Taking $R$ of order $\delta^{-1/3}$ actually gives error $O_\alpha(\delta^{2/3})$ and the flat case follows by $R\to\infty$. Restrict to horizontal fields to remove the augmentation. This proves (6). The two simultaneous smallness assumptions and control of the real spectrum are essential to this proof. Convexity only on this set does not give a global posterior Poincaré inequality.

## 6. A Gaussian pole that can be found without scanning a determinant

Fix coarse spatial momentum zero and a spatial polarization $\mu$ with fine $p_\mu=0$. At these momenta the $\mu$ component is transverse. The output row in that direction has no connector since its signed coefficient carries a coarse longitudinal difference. Contributions from $\mu$ to other rows cancel in pairs by sign of the transverse step. The fine $p_\mu=\pi$ double contributes zero to that row. Consequently the block on the eight aliases is diagonal plus rank one, with the overall factor $1/2$ in the normalized pin amplitudes from two steps and the cell Fourier normalization $1/4$.

At imaginary coarse time momentum $iM$, put
$$
 X=2(\cosh(M/2)-1),\qquad Y=X(4+X)=2(\cosh M-1).
$$
The two temporal Laplacians are $u=-X,4+X$. If $j$ of the two other spatial aliases equal $\pi$, the free diagonal is $4j+u$. Write the normalized weights per path as $a,b,c,h,g$ in the order straight, one space, ordered two space, one time, ordered mixed. The pin amplitude in that column is
$$
 \tfrac12(A_j-B_j u),\qquad
 \begin{aligned}
 s_j&=2-2j, & B_j&=h+4g s_j,\\
 A_j&=a+2b s_j+8c(-1)^j+2B_j, &C_j&=A_j+4j B_j .
 \end{aligned}
$$
This follows by summing the two signs on each axis and the two orders on an axis pair. The rank-one determinant lemma now gives the secular equation away from free poles
$$
  0=\frac4\alpha+
   \sum_{j=0}^2\binom2j
        \left\{\frac{(8j+4)C_j^2}{16j(j+1)-Y}
                         -4 C_j B_j+(8j+4)B_j^2\right\}.             \tag{7}
$$
Indeed divide $(A_j-B_j u)^2$ by $4j+u$ and add the two temporal branches. The expression rises strictly from minus infinity on $0<Y<32$ because $C_0=1$. If $C_1\ne0$ it goes to plus infinity there, proving a unique first root in this sector. For the plane rule only $C_0$ survives and every $B_j$ is zero. The coupled pole satisfies $Y=\alpha$ exactly, with a decoupled free pole at $Y=32$. Thus the smaller of these gives the first singularity of this block.

| Spatial rule | First transverse $M$ at $\alpha=4$ |
|---|---:|
| Straight | 1.313390387698 |
| Route B full or straight time | 1.631707835171 |
| Plane-preserving sym27 | 1.762747174039 |
| Isotropic APE2 | 1.791719632126 |
| Isotropic sym19 | 2.380351842593 |

This explains the agreement of the two Route B choices in this sector for **every** strength. A zero-spatial-momentum test alone gives no lower bound on the decay rate over all momenta. The [Hunt 2B verifier](mass_gap_swarm_20261221/route_b_affinity/verify_mechanism_hunt2b.py#L590) tests five corners for the real lower edge and scans determinant signs for the imaginary pole. An even-multiplicity zero can evade such a scan. The conditioning constants for a Chebyshev polynomial also require a uniform spectral interval for the operator being approximated, including boundaries and exceptional rows in the nonlinear proof. The numerical degree and onset estimates there should be treated as estimates. A large sufficient threshold from a chosen error budget is not a necessary threshold.

## 7. Radial heat-kernel convexity

Set $x=\cos\theta$, $t=1+x$ and
$$
 K(x)=\sum_{n\ge1} n e^{-(n^2-1)/(2b)} U_{n-1}(x),\qquad
 V(\theta)=-\log K(\cos\theta).
$$
Here $U_{n-1}$ is the Chebyshev polynomial of the second kind. For example at the antipode
$$
 V''(\pi)=\frac{\sum_n (-1)^{n-1} n^2(n^2-1)e^{-(n^2-1)/(2b)}}
                     {3\sum_n(-1)^{n-1} n^2 e^{-(n^2-1)/(2b)}} .
$$
The table gives rounded values. The replay encloses each entry and proves that $V''$ has exactly one zero on the entire interval in each row.

| $b$ | Zero of $V''$ in radians | $V''(\pi)$ |
|---:|---:|---:|
| 0.65 | 1.8531399361 | −0.5599482533 |
| 1 | 2.0797008855 | −1.8813717337 |
| 1.5 | 2.2785398663 | −5.1630959977 |
| 2 | 2.4005070450 | −10.0883204735 |
| 4 | 2.6282778531 | −46.2352538866 |

In particular the [floating second difference test](mass_gap_swarm_20261221/route_b_affinity/verify_mechanism_hunt2b.py#L742) requiring the last value below $-300$ fails for the mathematical kernel. Near the antipode the quotient of sines, alternating sum and second difference are all sensitive to rounding. The endpoint is smooth.

For the enclosure put $d=K'$, $e=K''$, $f=K'''$, using $x$-derivatives. Then
$$
 \begin{split}
   N=K^2 V'' &=xKd+(1-x^2)(d^2-Ke),\\
   N'&=Kd+x(3Ke-d^2)+(1-x^2)(de-Kf).
 \end{split}
$$
Truncate at $n=40$. For $0\le m\le3$ one has $\sup|U_{n-1}^{(m)}|\le n^{2m+1}$ by the sine sum bound and repeated polynomial Markov inequality. Thus for each of the four rows the absolute tail is at most $2\cdot41^8 e^{-(41^2-1)/(2b)}$ by a geometric ratio below $1/2$ starting at 41. Add a centered ball of that radius to the constant term of *each* derivative in $t$. At any fixed $t$ these independent choices enclose all true inputs at that point. Derivatives of the augmented balls are never needed, since $N'$ uses the separate formula.

With $j=1,1,2,2,4$ in table order the code proves
$$
 K>0,\quad t N'-(j-1/2)N>0,\qquad 0\le t\le2 .
$$
It uses positive coefficients for $K$ and subtracts the sum of $2^i$ times absolute bounds for all inconclusive or negative coefficients from the constant term for the second polynomial. Therefore $t^{1/2-j}N$ is strictly increasing on the positive interval. The endpoint signs are opposite and ball bisection encloses the unique root. This is radial convexity. The tangential Hessian on the round three-sphere is $V'(\theta)\cot\theta$ and is negative beyond $\pi/2$ when $V'>0$. The wider radial interval alone cannot be used as a wider geodesic convexity interval.

Run `python3 -B scripts/wilson_pin_reflection.py` with python-flint. The checks use rational arithmetic and 384-bit Arb. They do not turn a Gaussian pole, a table of sampled correlations or a local Hessian bound into a Wilson mass gap.

