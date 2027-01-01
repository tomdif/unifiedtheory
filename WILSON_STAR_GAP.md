# A Wilson transfer gap through 0.422 by conditional star updates

[Progress](WILSON_MASS_GAP_PROGRESS.md) · [Line-block geometry](WILSON_LINK_DIAMETER.md) · [Gemini Wave 9](mass_gap_swarm_20261221/route_b_affinity/WAVE9_JOINT_BLOCK_AND_4D_BRIDGE.md) · [Gemini Wave 10](mass_gap_swarm_20261221/route_b_affinity/WAVE10_BEYOND_HAAR_AND_HDBULK.md) · [Integer and interval checks](scripts/wilson_star_gap.py) · [Record](data/wilson_star_gap.json) · [Lean](UnifiedTheory/Audit/WilsonStarGap.lean) · [Wave 10 audit](WILSON_WAVE10_AUDIT.md)

## 1. Bounds for the periodic lattice

Use the four-dimensional isotropic $SU(2)$ Wilson measure, probability Haar and log weight $\beta\operatorname{Re}U_p$ per plaquette in unit quaternions. Let $\gamma$ denote the transfer gap in lattice units, including all electric sectors. For each row, the gap holds on **every** spatial triple whose sides are at least the indicated size, for the entire interval $0\le\beta\le B$. The last two columns use larger boxes as specified below.

| $B$ | Minimum spatial side | $\gamma\ge$ | Signed band $g_*$ | $W_m$ upper bound |
|---:|---:|---:|---:|---:|
| 0.413 | 323 | 0.360 | 0.325 | $10^{-350}$ |
| 0.4177 | 643 | 0.314 | 0.280 | $10^{-300}$ |
| 0.420 | 1027 | 0.230 | 0.200 | $10^{-200}$ |
| 0.421 | 1027 | 0.170 | 0.138 | $10^{-140}$ |
| 0.4215 | 2051 | 0.132 | 0.098 | $10^{-98}$ |
| 0.422 | 4099 | 0.075 | 0.034 | $10^{-37}$ |

At the last endpoint the same proof gives $\gamma\ge0.048$ on sides at least 515 and $\gamma\ge0.065$ on sides at least 1027. At $0.4177$ it already gives $\gamma\ge0.300$ on sides at least 103.

For a four-cube of integer side $L\ge10000$, a real reading $|F|\le1$ on a slab of width $w$ with $0\le2w<L$ obeys
$$
 \boxed{\qquad
 \nu_{F-\mathbb E_L F}((-\infty,g_*))\le4e^{-g_*(L-2w)} .
 \qquad}                                                        \tag{1}
$$
The [signed weights](WILSON_SLAB_PERIODS.md#4-observations-up-to-half-the-period) include negative energy differences, the diagonal and transitions between excited states. The [ordinary opposite-step response](WILSON_RESPONSE_WINDOW.md#1-the-upper-bound-to-prove) $W_m$ uses an even time period $m\ge10000$ and spatial cube $(2m)^3$. The entire interval through $0.422$ has zero cost in all three excess tests.

The argument builds on Gemini’s induced stars and curvature barrier. A sharper estimate for a star comes from subtracting a tangent from the log partition function of each leaf and controlling **both** variances in a covariance under the same center marginal. This gives one diagonal correction per center. We choose disjoint stars separately for each source and deleted link. The proof works directly at finite length with a certified sum over all walks, including returns. It uses no Route C path estimates. This fixed coupling interval does not cover a continuum refinement.

## 2. A variance bound for the linear tilt

Write $\mu_H(d\omega)=Z(H)^{-1}e^{Ht}d\sigma(\omega)$ on $S^3$, $t=\omega_0$, where $\sigma$ is surface area. Set $m=Z'/Z$ and $p(H)=m(H)/H$, with $p(0)=1/4$. We prove
$$
       \operatorname{Var}_{\mu_H} f\le p(H)\operatorname{Lip}_{\rm chord}(f)^2,
             \qquad 0<p(H)\le1/4 .                              \tag{2}
$$
Here and below a tilt in any direction is covered by rotation. The [ball integral](WILSON_LINK_DIAMETER.md#1-one-flux-suffices-for-the-chordal-estimate) gives
$p(H)=\int_0^1 r^3 Z(rH)/Z(H)\,dr$, which is nonincreasing for $H\ge0$ since $m$ is nonnegative and nondecreasing.

Here is a direct proof of the weighted trace inequality used in Wave 9. With angular gradient and Laplacian on $S^3$ let
$$
  \mathcal H_y=-\Delta-y\nabla t\cdot\nabla-3-yt.
$$
The form of $\mathcal H_y$ is nonnegative on functions of mean zero under $\mu_y$. To see this, split into the average on the two-spheres at fixed $t$ and its orthogonal complement. The form splits too.

* On the complement put $t=\cos\theta$. The angular energy on the unit two-sphere is at least twice the squared norm at each $\theta$, by the spherical harmonics with eigenvalues $\ell(\ell+1)$ for $\ell\ge1$. The remaining one-dimensional operator has density $w=e^{y\cos\theta}\sin^2\theta$, derivative part $-w^{-1}(w\partial_\theta)'$ and potential $2/\sin^2\theta-3-y\cos\theta$. It annihilates $\sin\theta$. Substitution $v=\sin\theta\,h$ and integration by parts leave $\int w\sin^2\theta\,|\partial_\theta h|^2\,d\theta$ at each angular direction. The boundary terms vanish since the angular remainder of a smooth function is $O(\sin\theta)$.
* On the radial part suppose $y>0$ and choose $d\in(0,1)$ with $yd^2+3d=y$. Directly $\mathcal H_y t=-y$ and $\mathcal H_y(t-d)=yd(t-d)$. For a smooth radial $v$ vanishing at $d$, write $v=(t-d)h$. The form equals $yd\|v\|^2+\int(t-d)^2|\nabla h|^2d\mu_y\ge0$. For mean-zero $v$ apply this to $v-v(d)t/d$. The cross term vanishes since $\mathcal H_y t$ is constant, and $\langle t,\mathcal H_y t\rangle=-ym(y)\le0$. This proves the claim. For $y=0$ take the limit after subtracting the varying mean.

For smooth $u$ on the closed four-ball put $v=u(r\omega)-\mathbb E_{\mu_{rH}}u(r\cdot)$ and $y=rH$. With the angular integrals taken against $e^{yt}d\sigma$, the identity is
$$
 \begin{aligned}
 &\int (r^3 u_r^2+r|\nabla_{S^3} u|^2)e^{yt}d\sigma
      -\frac{d}{dr}\left[r^2\int v^2e^{yt}d\sigma\right]\\
 &\qquad=\int r^3(u_r-v/r)^2 e^{yt}d\sigma
             +r Z(y)\langle v,\mathcal H_y v\rangle_{\mu_y}\ge0.
 \end{aligned}
$$
The moving mean drops out because its derivative multiplies $\int v e^{yt}d\sigma=0$. Integrate from zero to one. A chord-Lipschitz function extends to Euclidean space with the same constant by the infimum extension. Smooth by convolution as in the ball argument, then pass to the uniform limit on the sphere. The energy is bounded by the squared Lipschitz constant times the weighted ball volume $Z(H)p(H)$. This proves (2). In particular the linear tilt derivative of a chord-one-Lipschitz expectation is at most $p(H)$ by Cauchy–Schwarz.

## 3. Center and leaf sensitivity

Fix the largest coupling $B$ in one row and set
$$
 g=B/4,\quad T=\frac{10B^2}{8+26B^2},\qquad
 d=\frac{25 B^4}{12(8+26B^2)}
              \left(1+\frac{T}{3(1-T)}\right).
$$
Throughout $0\le\beta\le B$ and $T<1/7$.

### The curvature estimate

For clarity we give the argument behind Gemini’s $c=6$ bound. By the ball identity $Z''+3Z'/r=Z$. For $u=rm(r)$ this gives
$$
 r u'=r^2-2u-u^2,\qquad
 -p'(r)/r=\big((u+2)^2-r^2-4\big)/r^4 .
$$
Use $x=r^2$, $S=x+4+x^2/(48+6x)$, $v=\sqrt S-2$. With $S'$ the derivative in $x$,
$$
 4(S-x)^2 S-(4S-2xS')^2
     =\frac{x^4(x+6)(7x^2+128x+768)}{54(x+8)^4}>0
        \qquad(x>0).
$$
Since $S>x$, this gives $r v'>r^2-2v-v^2$. Thus $r(v-u)' +(2+v+u)(v-u)>0$. Multiply the divided inequality by the integrating factor $r^2\exp\int_0^r (v+u)/s\,ds$, which tends to zero as $r\downarrow0$ since both functions are $O(r^2)$. Hence $v>u$ and
$$
                   0\le-p'(r)/r\le1/(48+6r^2).
$$
The lower bound was proved in §2. The removable value at zero follows from the even analytic series of $Z$.

The [Lean comparison](UnifiedTheory/Audit/WilsonStarGap.lean) also gives both sides directly from the scalar equation. Write $P(x)=p(\sqrt x)$, with the continuous value at zero. The identity for $Z$ gives
$$
 2x P'(x)=1-4P(x)-xP(x)^2,\qquad U(x)=xP(x),\qquad
 2xU'(x)=x-U(x)^2-2U(x).
$$
For $x>0$, $w(x)=\sqrt{x+4}-2$ is a strict subsolution of the equation for $U$. Multiplying the residual $x-w^2-2w-2xw'$ by $\sqrt{x+4}$ gives $w^2>0$. The factorization above gives the strict supersolution $v$. All three functions start at zero. If $U-v$ has a positive maximum on $[0,X]$, it occurs at a positive point where its derivative is nonnegative by slopes from the left. Yet $z\mapsto x-z^2-2z$ decreases for $z\ge0$, so the derivative is negative there. The same reasoning applied to $w-U$ gives $w\le U\le v$. Squaring after adding two gives $0\le-2P'(x)\le1/(48+6x)$. The theorem `riccati_curvature` takes continuity on the closed interval, nonnegativity, differentiability and the equation for $P$ on its positive part as inputs.

### Tangent subtraction

On the reduced tube graph from [the line comparison](WILSON_LINK_DIAMETER.md#2-one-tube-and-its-exterior), after deleting a leg, every pair interaction is $\beta\langle X_i,O_{ij} X_j\rangle$ for a fixed orthogonal map. In a conditional update of a center $X$ and $q\le4$ independent leaves, let $h\le5$ denote the norm of a leaf's field from all other links, before multiplication by $\beta$. Each of the five other plaquettes contributes at most one. Integrating the leaf adds
$$
 \phi(s)=\log Z\big(\beta\sqrt{h^2+1+2hs}\big),\qquad s=\langle v,X\rangle
$$
to the center log density up to a constant, for a suitable unit $v$. If $h=0$ the term is constant. Write $a=8+\beta^2(h^2+1)$ and $t=2\beta^2 h/a$. The curvature estimate gives $0\le-\phi''(s)\le\beta^4 h^2/[6a(1+ts)]$. Both $t$ and $\beta^4 h^2/a$ increase with $\beta$ and $h$ on this range, since $\beta^2 h^2<8$. In particular $t\le T$.

Subtract the tangent at zero, absorbing the constant and linear terms into a baseline linear tilt on the center. The remaining factor is $e^{-R(s)}$ with
$$
 0\le R(s)\le\frac{\beta^4h^2 s^2}{6a}
                 \int_0^1\frac{1-v}{1+tsv}\,dv\le d s^2.         \tag{3}
$$
Indeed $1/(1+tsv)\le1+tv/(1-t)$. The quadratic dependence in (3) is useful before averaging.

For the resulting baseline tilt of magnitude $H$ put $p=p(H)$. Each transverse coordinate has second moment $p$, by differentiating the radial normalizer twice in a transverse direction. The axial second moment is $1-3p\ge p$. Thus $\mathbb E_{\mu_H}s^2\le1-3p$ in every direction. The normalizing expectation of $\exp(-\sum R)$ is at least $1-qd(1-3p)$ by $e^{-z}\ge1-z$. Using its pointwise upper bound one in the numerator of the variance about the baseline mean and (2), the center marginal $\pi$ satisfies
$$
 \operatorname{Var}_\pi f
     \le\frac{p}{1-qd(1-3p)}\operatorname{Lip}(f)^2
     \le\frac{E_q}{4}\operatorname{Lip}(f)^2,\qquad
           E_q=(1-qd/4)^{-1}.                                  \tag{4}
$$
The fraction is increasing in $p$ because $qd<1$.

### One variance estimate handles both derivatives

A perturbation of the center field gives the derivative $\beta\operatorname{Cov}_\pi(f,\langle v,X\rangle)$ in a unit direction $v$, of absolute value at most $E_q g\operatorname{Lip}(f)$. A perturbation of the outside field of leaf $i$ instead gives
$$
        \beta\operatorname{Cov}_\pi
               \big(f,\mathbb E[\langle v,X_i\rangle\mid X]\big).
$$
The second argument is $g$-Lipschitz by the single-link estimate (2), since the map from the center to the leaf field is an isometry up to a translation. Apply (4) to **both arguments** and use Cauchy–Schwarz. The derivative is bounded by $E_q g^2\operatorname{Lip}(f)$. This avoids a second comparison of perturbed marginals.

For arbitrary tests on the star let $c_j$ be the coordinate Lipschitz constants. Integrating the independent leaves at a fixed center costs at most $\sum_i c_i g\,\delta h_i$ for leaf field changes and gives a center Lipschitz constant at most $c_c+g\sum_i c_i$. Interpolate outside fields along their straight segments, preserving the norm bounds. For field displacements $\delta h_j$ before multiplication by $\beta$, the expectation changes by at most $\sum_j c_j x_j$ with
$$
         x_c=E_q g\left(\delta h_c+g\sum_i\delta h_i\right),
                  \qquad x_i=g(\delta h_i+x_c).                 \tag{5}
$$
The center-leaf maps remain fixed throughout. In particular the changed exterior link is on the unique face made into a field at the source by deletion. A changed free leg outside a star may affect several fields, in which case every such incidence is counted.

## 4. The response at a fixed deletion

Take a line of $k$ vertices, its $7k+1$ incident links and the $6k+2$ legs after separating the $k-1$ interior axial links. The [tree change of variables](WILSON_LINK_DIAMETER.md#2-one-tube-and-its-exterior) sets the interior axial links and one leg $l$ to one. Each exterior link belongs to exactly one face meeting the block. For a variation of that exterior link choose one of its two leg partners as $l$ and the other as source $a$. The only direct change in the reduced law is then a field displacement at $a$ equal to the chord displacement of the exterior link. The averaged test has coordinate constants no larger than those on the remaining legs. The independent vertex frames also account for tests on the eliminated links.

Let $A$ be the adjacency on the remaining legs. Partition them into disjoint induced stars, with $a$ a center, and singletons. Use $q_i$ for the number of leaves at a center and zero elsewhere. In (5) bound each field change by the sum of the displacements of the neighboring legs outside that star plus the source input. On singletons use $g$ times the corresponding field change. This defines nonnegative rows $Mx+v$ for unit source input. A center row sums to at most $R_c=E_q[(6-q)g+5qg^2]$, a leaf row to at most $5g+gR_c$, and a singleton row to at most $6g$. All are below $2/3$ by the [rational checks](scripts/wilson_star_gap.py).

Selecting one of the $J$ parts uniformly and resampling gives a heat-bath average whose action on the column of coordinate constants is bounded by $[(1-1/J)I+M^{\mathsf T}/J]c$. This follows from (5), keeping also the direct variation of the test on unupdated coordinates. The change of the average between the two specifications at a fixed field is bounded by $v^{\mathsf T}c/J$ times the exterior displacement. Each law is invariant for its own average. Telescope their expectation difference as in [the single-leg iteration](WILSON_LINK_DIAMETER.md#2-one-tube-and-its-exterior). The residual tends to zero by contraction in the sum of coordinate constants. Thus the response is bounded by $c^{\mathsf T}x$ times the exterior displacement, with $x=(I-M)^{-1}v$. This treats repeated visits to every part and needs no invariant coupling.

Each leaf of a center $c$ now has $x_i=g(x_c+T_i)$ with $T_i$ the sum over its other neighbors. If $H_c$ is the sum over the center's outside neighbors plus its source input, then
$$
 x_c=E_q g(H_c+g\sum_i T_i)
 \quad\Longleftrightarrow\quad
 (1+q(g^2-d/4))x_c=g(H_c+\sum_i x_i).
$$
Consequently
$$
       \left[I+\operatorname{diag}(q_i(g^2-d/4))-gA\right]x
                                  =g e_a .                     \tag{6}
$$
This diagonal term is positive at every center. The checker rounds $g^2-d/4$ **down** to a multiple $C$ of $10^{-6}$, giving an upper comparison on $x$ by the nonnegative series for the inverse. The endpoint constants in (5) majorize every smaller coefficient before elimination. No monotonicity of a difference of coefficients in (6) is required.

## 5. Certifying the actual exponential time weights

For every adjacent ordered pair $(a,l)$ choose the partition anew. Write $x_i^{a,l}$ for the upper solution of (6), zero on the deleted leg and the interior axial links. For each exterior $f$ sum over the two orientations $(a,l)$ belonging to its face with weight $1/2$. The resulting coefficients replace the matrix of [the line-block comparison](WILSON_LINK_DIAMETER.md#3-exponential-weights-on-the-actual-link-midpoints). Average the valid comparison also over all signed axis permutations of the block, translating to account for all positions. These are symmetries of the incidence bounds, including orientation reversal since inversion is a chord isometry.

Let $p_i$ be the midpoint in ordinary units and $u_i$ the axis of link $i$. The temporal and spatial tests are respectively
$$
 \begin{aligned}
 R_t &=\frac{1}{2(7k+1)}
       \sum_{f,(a,l),i}x_i^{a,l}\cosh(\alpha(p_f-p_i)_{u_i}),\\
 R_s &=\frac{1}{6(7k+1)}
       \sum_{f,(a,l),i}x_i^{a,l}
             \sum_{\tau\ne u_i}\cosh(\alpha(p_f-p_i)_\tau).
 \end{aligned}                                                   \tag{7}
$$
Indeed for a specified axis of the target link, the six permutations sending $u_i$ to it contribute equally. If the target is spatial, any of the other three canonical axes maps to time equally often. The sign average gives the hyperbolic cosine, so (7) works for either exponential weight. Only incidences within one unwrapped block matter. Spatial sides at least $k+3$ preserve them even on the torus.

### Finite computation with a bound on every omitted walk

Put $D=I+\operatorname{diag}(q_i C)$. Start at $x^{(0)}=0$ and update
$$
               x^{(n+1)}=D^{-1}g(e_a+A x^{(n)}).
$$
Round every component up in units $2^{-42}$. Entrywise positivity ensures an upper bound on the first $N=48$ terms. In either time direction, moving one edge or moving from $f$ to $a$ changes time by at most one. Each vertex has at most six neighbors. For $r=6g e^\alpha<1$ the omitted weighted mass of **one column** is at most $g e^\alpha r^N/(1-r)$. Thus the extra allowance on each row of (7) is
$$
                       \frac{30k+18}{7k+1}
                                  \frac{g e^\alpha r^N}{1-r} .   \tag{8}
$$
No upper bound on the whole tube diameter enters this tail.

For each level the transverse legs are indexed in order $-1,+1,-2,+2,-3,+3$. The two lists `PLANE` and `AXIAL` in the [checker](scripts/wilson_star_gap.py) give center and leaf offsets from the index of the source, which is the first transverse leg. In the first list the deleted leg is two indices later, and in the second it is six indices later, one level up. The lists apply when the source is at least six levels from both ends. Near the ends the checker chooses stars greedily, starting at the source. In all cases it verifies disjointness, adjacency, independence of leaves and deletion. The two interior lists were selected with a numerical integer optimization of the positions of disjoint stars. Their optimality is irrelevant.

There are three types of directed pairs.

* At one level there are $6\cdot4=24$ directed transverse pairs, each with two exterior links. Signed permutations of the three transverse axes give the representative in `PLANE`.
* Each seam has six transverse legs paired with the next level, each with one exterior link. Reflection of the line swaps the two orientations while reversing the seam list. Use multiplicity twelve for the representative in `AXIAL` as the seam varies.
* For the outward axial leg and one transverse leg there are twelve pairs over the two endpoints for each of the two orientations, each with two exterior links.

The total including exterior multiplicities is $2(30k+18)$. Under these symmetries the sums in (7) for a directed pair are unchanged, so representative choices can be transported to every pair. The checker uses a reference length $2R+1=99$ with $R=N+1$. The finite iteration uses walks of length at most 47. It cannot distinguish sources at distance at least $R$ from both ends, because the interior patterns are translates. The end patterns inspect at most seven levels in choosing stars. Increasing $k$ adds one interior transverse group and one forward seam group per extra level. This explains the factor $k-2R$ for the middle representatives. The tail (8) is always computed for the actual $k$.

With integer scale $S=2^{42}$ each entry lies in $[0,S]$. The largest numerator before division is bounded by $7S\cdot105500+10^6+4\cdot10^4<2^{63}$. Aggregates use unbounded Python integers. The remaining hyperbolic cosines, geometric tails and scalar trace estimates use 160-bit Arb balls. For $B=0.422$ the ceilings including the tails are

| $k$ | $\alpha$ | $R_t$ | $R_s$ |
|---:|---:|---:|---:|
| 512 | 0.048 | 0.999917578 | 0.999974599 |
| 600 | 0.054 | 0.999916211 | 0.999988539 |
| 1024 | 0.065 | 0.999881030 | 0.999986366 |
| 4096 | 0.075 | 0.999845540 | 0.999986569 |

All tested rows have both upper bounds below $0.99999$. The [record](data/wilson_star_gap.json) lists the lengths, rates and tail allowances for every endpoint.

## 6. Transfer and signed weight

The rest is the [common-slab argument](WILSON_LINK_DIAMETER.md#4-comparing-two-laws-on-a-common-slab). Both weighted sums contract strictly, so oscillations on the core are bounded by the sum of coordinate constants with weights $2e^{-\alpha(R_0-k-2)}(e^{\alpha t_i}+e^{-\alpha t_i})$ for a slab of radius $R_0$. Conditioning on the opposite cut gives exponential decay of fixed-volume Lipschitz covariances. Testing the ratio of a transfer eigenfunction to the positive Perron function and taking roots gives $\gamma\ge\alpha$. The [step-mean and trace comparisons](WILSON_LINK_DIAMETER.md#5-step-means-transfer-and-trace) use the same contraction and give
$$
   \log z_s\le192\beta s V e^{-\alpha(s/2-k-3)},\qquad
   W_m\le192m^4 e^{-\alpha(m/4-(k+3)/2)} ,
$$
for $s,m\ge2(k+4)$ with the respective geometries there. Here $V$ counts spatial sites, and $z_s$ is the full trace in Perron units.

For each row take the shorter trace certificate $(k,\alpha)$ from the record, and the longer gap $\gamma_0$ from §1. Put $\eta=1-g_*/\gamma_0$. At $s\ge L/2$, $L\ge10000$ and $r_0=\lfloor\eta s\rfloor$, the scalar checks give $r_0\ge2(k+4)$ and
$$
  384 B\eta s L^3\exp\big(\alpha(k+3)-\alpha(\eta s-1)/2\big)<1 .
$$
Indeed use $L\le2s$ and verify $4/s<\alpha\eta/2$ starting at $s=5000$. Thus $\log z_{r_0}\le1/2$ and $z_{r_0}-1<1$. Applying the long gap to the excited levels gives $z_s-1\le e^{-\gamma_0(s-r_0)}(z_{r_0}-1)\le e^{-g_*s}$. This proves (1) by the cited signed-weight estimate. For instance at $0.422$ use $(600,0.054)$ for the trace, $(4096,0.075)$ for the gap, $\eta=41/75$ and $(1024,0.065)$ for $W_m$. The response bound decreases from $m=10000$ since $4/m<\alpha/4$ for each chosen response rate.

Run `python3 -B scripts/wilson_star_gap.py` to reproduce the record. The [Lean audit](scripts/CheckWilsonStarGap.lean) checks 39 declarations, including the comparison for regular Riccati solutions, variance and covariance comparisons given their inputs, elimination, the endpoint penalty and geometric tail. The rational and Arb record checks the indicated graph and scalar inequalities. The measure, geometric reduction and transfer arguments are analytic proofs for review.
