# The eight-coupling refit at weak coupling

25 December 2026 EST · Proof for review · [Rational calculation](scripts/wilson_fit_limit.py) · [Scalar checks in Lean](UnifiedTheory/Audit/WilsonFitLimit.lean) · [Gemini Route F, Wave 62 §4](mass_gap_swarm_20261221/route_f_formal_comp/WAVE62_E113_OPNORMS_MIDDEG_AND_ITERATED_RG_LAB.md#4-exp-2--millennium-weak-coupling-bridge-autonomous-iterated-markovian-aniso7d1-rg-flow-into-the-unconditional-b--102-mass-gap-basin-sym27_plane_pin12-163)

## 1. Result

Take Wilson $SU(2)$ or $U(1)$ at $b$ on the **fixed periodic $8^4$**, the [79 paths](WILSON_SPATIAL_POLE.md#1-rule-and-result), and independent output pins of strengths $12b$ on spatial links and $16b/3$ on temporal links. Call the exact blocked law on $4^4$ $P_b$. Compute the eight coefficients of [the Wave 62 fit](mass_gap_swarm_20261221/route_f_formal_comp/wave62_mechanism_discovery_lab.py#L535) by **population** normal equations, using exact mean plaquette traces as centers. Let $Q_b$ be the Gibbs measure of the resulting eight-term action. Then for any one plaquette $p$,
$$
   \lim_{b\to\infty} E_{P_b}\tau_p=1,\qquad
   \lim_{b\to\infty} E_{Q_b}\tau_p=-1,\qquad
   \lim_{b\to\infty} \|P_b-Q_b\|_{\rm TV}=1.                     \tag{1}
$$
Here $\tau$ is half the fundamental trace, or the cosine for the circle. The second conclusion holds uniformly if the coefficients and centers from the fixed fit are transplanted to even periodic rectangles of sides at least four, including the fresh $8^4$ used in the experiment. It is a global instability of an unconstrained force fit. A center change of variables to transport this new phase back to $+I$ would also change the coefficients.

There is an independent error at the quadratic level. The Wave 62 reported scalar divided by $b$ tends to a number in
$$
     (1.076333,1.076334)\quad\text{for }SU(2),\qquad
     (1.076370,1.076371)\quad\text{for }U(1).                      \tag{2}
$$
The unprojected linear blocking has unit infrared stiffness, interpreted by continuous extension of the nonzero-momentum symbol. Even using just five quadratic shapes gives $(1.076322,1.076323)$. Section 7 gives a local replacement with exact unit stiffness in both orientations and a uniform global action lower bound.

This result concerns the idealized first refit as $b\to\infty$. It supplies no onset value for (1) at $3,4,6$, and the signs of the measured product coefficients there are different. A finite sample, a metastable simulation and the equilibrium law $Q_b$ need separate treatment. The [observed-process gap comparison](WILSON_CAUSAL_PINS.md) uses the actual observations. Replacing the law at each step still requires a proof. The scalar $1.020$ is a target in [a conditional Wilson criterion](WILSON_TWO_EARS.md), and a small scalar attached to an action with extra interactions does not invoke that criterion.

## 2. Regular coordinates for a singular fit

Write $y=1-\tau$ and $m_p=E_{P_b} y_p$. Use $s,t$ for spatial and temporal planes. A pair $p\sim q$ is an unordered pair of parallel plaquettes differing by one perpendicular translation. Each face occurs four times. The other loops are the two rectangles per plane and the bent hexagons made by adjoining two noncoplanar faces sharing an edge. See [the force computation](mass_gap_swarm_20261221/route_f_formal_comp/_wave62_iterated_rg_kernel.c#L530) and [the action](mass_gap_swarm_20261221/route_f_formal_comp/_wave62_iterated_rg_kernel.c#L702). The signs below use **negative log density**.

Use five columns $b\sum y$ for the two kinds of plaquettes, two kinds of rectangles and all bends. Use three further columns
$$
     b^2\sum_{p\in s}y_p^2,\qquad b^2\sum_{p\in t}y_p^2,\qquad
     b^2\sum_{p\sim q}(y_p-m_p)(y_q-m_q).
$$
Denote the coefficients by $x_s,x_t,r_s,r_t,l,a_s,a_t,d$. This is an invertible change of basis at each $b>0$, modulo constants. In terms of the original coefficients, with $j=s,t$,
$$
 x_j=(\beta_j+w\beta_{A,j})/b,\quad
 a_j=-w\beta_{A,j}/(2b^2),\quad r_j=\beta_{R,j}/b,\quad
 l=\beta_L/b,\quad d=-\beta_{d1}/b^2,\qquad
 w=8/3 \text{ or }4.                                               \tag{3}
$$
Indeed $1-\tau_A=wy-wy^2/2$. Changing a fixed center adds only a linear plaquette term and a constant to the product. The space fitted and the fitted probability law are invariant under a consistent change of center.

The two reported directional stiffnesses in units of $b$ are $R_j=x_j+8r_j+16l$. The corresponding coefficients obtained by expansion of the fitted action at the identity are
$$
                 R_j-4 b m_j d.                                    \tag{4}
$$
In particular the original units require adding $4(1-\bar\tau_j)\beta_{d1}$ to the reported directional coefficient. The logged simulation estimates the center in [five warmup measurements](mass_gap_swarm_20261221/route_f_formal_comp/_wave62_iterated_rg_kernel.c#L1058) and then sets the center for the next action from the measurement means. In an empirical test these two estimates can differ.

For the columns $L_i$ above the equations are $G c=v$, where $G_{ij}=E\langle\nabla L_i,\nabla L_j\rangle$ and $v_i=E\Delta L_i$. Normalize both by $b D N$, with $D=3$ or 1 and $N=4^4$. Use unit group directions, e.g. imaginary unit quaternions for $SU(2)$. These equations follow also by minimizing squared force error by Haar integration by parts. We now calculate their limits.

## 3. The torus mode matters

We record the fixed-volume weak-coupling law explicitly. The nonconstant part of the rescaled fine curvature is the curl of a Gaussian link field with action $\tfrac12\|dA\|^2$ on the orthogonal complement of gradients and constants, independently per color. For $U(1)$ this is the whole answer. The curvature map is a torus homomorphism onto a subtorus with tangent space the real curl image. Near the unique minimizing curvature the induced Haar measure is flat in these coordinates. Flat holonomies can be removed on the local paths, or cancel in loop products.

For $SU(2)$ there is also a constant curvature. Put $N_f=8^4$. Choose independent uniform $e\in S^2,u\in S^3$ and a standard real Gaussian $Z$ in $e^\perp\otimes u^\perp$. Up to a rotation within $e^\perp$ the extra fine term is
$$
       N_f^{-1/2}(u_i Z_j-u_j Z_i) \quad\text{on plane }ij.          \tag{5}
$$
This is independent of the nonconstant field. All statements use a common gauge near a central flat connection and hold for the invariant contractions needed below.

Here are details of the singular integral, using the rank-one coordinates of [the trace calculation](WILSON_SYM27_REFINED_TRACE.md#4-the-size-of-the-logarithmic-interval). The minimum set is flat. Tree gauge leaves the four commuting holonomies. Away from the 16 fully central tuples it is smooth with six real parameters after based gauge fixing, four angles and two axis coordinates. The Hessian is positive in the normal directions. Indeed for a commuting constant representative the linear curvature is the curl with momenta shifted in the two charged colors. At least one holonomy has a nontrivial adjoint phase there. A nonzero frequency vector has curl kernel its gradient line, and only the neutral color has harmonic one-forms. This gives exactly the flat tangent kernel including gauge. Away from any fixed neighborhoods of the central orbits, compactness and the normal Gaussian bound give $O(b^{-(9N_f-3)/2})$ for the integral, with Haar normalization and the minimum subtracted. This bound survives insertion of fixed powers of rescaled curvatures by absorbing part of the exponential.

Central seam flips reduce each of the 16 charts to the identity. They preserve contractible loops and transport the blocking rule since every path has the same endpoints and relative winding zero. Apply the inverse function theorem with based gauge, constant log links $A_i\in\mathbb R^3$ and a divergence-free mean-zero log field $Y$. At zero the three differential spaces are complementary, so in a sufficiently small chart the density is smooth positive. One can use a tube around the whole based orbit by compactness and freeness of based gauge. Its density at zero is constant. Write $Y=b^{-1/2}X$. The rescaled plaquette vector is
$$
     (dX)_{ij}+ 2\sqrt b\, A_i\times A_j
       +O\big((|A|+|Y|)(|X|+\sqrt b\,|A\wedge A|)\big).
$$
Here $|A\wedge A|^2=\sum_{i<j}|A_i\times A_j|^2$. For constant links this follows by factoring the quaternion commutator difference through the cross product of the two imaginary parts. The remaining error follows by differentiating in $Y$. The two leading terms are orthogonal over sites and $d$ is injective on the chosen space. Thus the action in the exponential bounds $c(|X|^2+b|A\wedge A|^2)$ from below on a small chart, with all volume factors fixed.

Outside a narrow cone of rank one, $|A\wedge A|^2\ge c|A|^4$ and the constant integral is $O(b^{-3})$. In the cone use
$$
 A=r e u^t+H,\quad H u=0,\quad H^t e=0,\quad |H|\le c_0 r.
$$
The volume density is $\tfrac12 r^5(1+O(|H|/r))\,dr\,de\,du\,dH$, by differentiating the five angular directions at $H=0$ and scaling, with the simultaneous sign counted twice. The squared minors sum to $r^2|H|^2+|H\wedge H|^2$. Below $r=b^{-1/4}$ the volume costs $O(b^{-3})$. Above it set $Z=2\sqrt{bN_f}\,rH$. This leaves a multiple of $b^{-3}\,dr/r$ times Gaussian-dominated variables. With $r=b^{-s}$ for almost every $0<s<1/4$ we have $r\to0$, $|H|/r\to0$ at fixed $Z$. Dominated convergence after division by $\log b$ gives the independent laws claimed above. The color rotation in (5) is cross product by $e$. The nonconstant Jacobian factor is $b^{-9(N_f-1)/2}$, so the logarithm indeed selects these charts. The same proof gives every fixed polynomial moment.

The output pin errors scaled by $\sqrt b$ converge independently to isotropic Gaussians of variances $1/12,3/16$ in spatial and temporal link coordinates, with bounded moments by the one-link Laplace estimate. In the charts the normalized mean is smooth. On constant input the displaced doubles are conjugated by short paths. Their difference from the straight double is $O(|A\wedge A|)$ and the change in the **constant output commutator** is $O(|A|\,|A\wedge A|)$. Thus the homogeneous face term is multiplied by four, changing $N_f^{-1/2}$ to $N^{-1/2}$ in (5). On the varying part use the ordinary derivative at identity. Bounded chart errors follow from the same Taylor estimate and Gaussian domination. Equivalently, a finite spanning surface bounds a loop defect by a sum of fine defects, and a normalized mean near a common path obeys the same bound. Off the chart, rescaled loop moments cost at most fixed powers of the rescaled fine defects and pin errors by that comparison, using the trivial bound when a fine defect exceeds a fixed small constant. This handles the noncentral flats in the normalized integral as well.

For the score calculation differentiate in one link by $\exp(h/\sqrt b)$. For a fixed simple loop with limiting scaled curvature $f$, its $b y$ and first two such derivatives converge to those of $\tfrac12|f+Ch|^2$, with $C$ the signed incidence on that link. The transports converge to identity in the central charts up to signs that cancel. The first derivative is bounded by a constant times $\sqrt{b y}$, the second by a constant. Products follow by the product rule. These estimates justify taking the above moment limit in all entries of $G,v$.


## 4. Output covariance

Use unitary Fourier transforms, $d_i(k)=e^{ik_i}-1$, $C(k)A=d(k)\wedge A$ and $J(k)=C(k)C(k)^*$. For a coarse momentum $K$, the aliases are $k=K/2+\pi a$, $a\in\{0,1\}^4$. The common spatial offset multiplies the middle double by
$$
      h(k)=\prod_{i=1}^3 \cos^2(k_i/2).
$$
The connector contribution is a coarse gradient because its two path distributions agree for every output direction. Thus taking a curl kills it. The middle-link multiplier is $h(k)(1+e^{ik_\mu})/4$ in component $\mu$ including the alias normalization. It sends fine gradients to coarse gradients. In the covariance calculation we can replace the fine transverse projector by the identity. At $K\ne0$ this gives the following nonconstant covariance per color,
$$
 V(K)=C(K)\operatorname{diag}(T_\mu(K))C(K)^*,\quad
 T_\mu(K)=\nu_\mu+\frac1{16}\sum_{k\mapsto K}
        \frac{h(k)^2 |1+e^{ik_\mu}|^2}{\sum_i|d_i(k)|^2},
 \qquad (\nu_0,\nu_i)=(3/16,1/12).                                  \tag{6}
$$
Set $V(0)=0$. The singular alias at small nonzero $K$ gives $|K|^2 T_\mu(K)\to1$. At exactly zero there is only (5) for $SU(2)$. Given $u$, take color 0 along $e$. Two charged colors add the following covariance between any two positions with planes $p,q$,
$$
               H_{pq}=N^{-1}[(u\wedge)(u\wedge)^t]_{pq}.             \tag{7}
$$
For a single plane $E_u H_{pp}=1/(2N)$. In what follows $V_{pq}(r)$ denotes the inverse transform of (6) at basepoint difference $r$. Set $B_{i,pq}(r)=V_{pq}(r)+c_i H_{pq}$ with $c_i=0$ for the neutral color and $1$ for each of the other two, and use $H=0$ for the circle. Write $s_p=\sum_i B_{i,pp}(0)$, $\bar s_p=E_u s_p$. Then $bm_p\to\bar s_p/2$.

## 5. Normal equations in rational arithmetic

On a coarse plane $p$ define $I_p=\sum_{j\in p}|d_j(K)|^2$, $O_p=\sum_{j\notin p}|d_j(K)|^2$. Each quadratic column acts by a diagonal multiplier $W$ on curvatures, with gradient $C^* W F$ at the linearized level. The five multipliers are
$$
           1_s,\ 1_t,\ (8-I_p)1_s,\ (8-I_p)1_t,\ 16-O_p.            \tag{8}
$$
For rectangles add the two adjacent face vectors. For bends each face occurs 16 times, four choices of edge and four noncoplanar partners. The mixed terms at a hinge subtract the square of the signed sum of the attached faces and add back the squares of the same-plane sums. The full multiplier form is therefore $16+I_p$ on the diagonal minus $CC^*$. On the curl image $CC^*$ equals $|d|^2$ times identity. The verifier also compares (8) to the 72 explicit paths per link at all 256 frequencies.

Work conditionally on $u$. At the force level split each cubic into its Gaussian linear projection and its Wick cubic. For the on-site quartic, the force before applying $C^*$ is $F_{p,i}|F_p|^2$ restricted to the corresponding orientation. Its linear multiplier is $s_p+2B_{i,pp}(0)$. For the product column it is $F_{p,i}\sum_{\delta}(|F_{p+\delta}|^2-\bar s_p)/2$ and its linear multiplier is
$$
            2(s_p-\bar s_p)+\sum_{\delta}B_{i,pp}(\delta)\cos(K\cdot\delta),  \tag{9}
$$
with $\delta$ the four signed perpendicular steps. This conditional centering correction is needed even though the unconditional mean was used.

For each color and nonzero momentum accumulate the linear terms
$$
   G_{ab}^{\rm lin}=\operatorname{Re}\operatorname{tr}(J W_a V W_b),
   \qquad v_a=\operatorname{tr}(J W_a).
$$
Divide the sum by $DN$. The zero mode is annihilated by $C^*$. The expected derivative of a Wick cubic vanishes, and its covariance with a linear force is zero.

Here are explicit rules for the rest of $G$. For each output color $i$ and face type $p$ use a list of monomials $:F_{p,i}|F_{p+\delta}|^2:$ with coefficient 1 for the corresponding on-site column at $\delta=0$, and $1/2$ for the product column at each of the four neighbor offsets. Pair this with the corresponding list for $q$ at offset $\epsilon$. Suppress the plane indices $pq$ in $B$ below. At basepoint difference $r$ the Wick expectation is
$$
 2 B_i(r)\sum_j B_j(r+\delta-\epsilon)^2+
 4 B_i(r-\epsilon)B_i(r+\delta)B_i(r+\delta-\epsilon).               \tag{10}
$$
The first term pairs the two singled-out factors, the other four pairings instead match them into the squares. Multiply (10) by the two list coefficients and $J_{pq}(r)$ in real space, sum over $p,q,r$ and average over output colors. These local sums already have the site normalization.

Finally average the normal equations over $u$, **before** inversion. The degree-six part in $u$ in (10) is constant in $r$ and cancels since $\sum_r J_{pq}(r)=0$. All remaining integrands have degree at most four. A mixture with mass $1/3$ uniformly on the eight signed coordinate axes and $2/3$ uniformly on the 16 half-sign corners has the exact second and fourth moments, with $E u_i^4=1/8$ and $E u_i^2u_j^2=1/24$ for $i\ne j$. The aggregate is invariant under coordinate reflections and spatial permutations, also directly by the signed permutation action on the lattice and loop orientations. Thus only three evaluations are necessary, with weights $1/12,1/4,2/3$ at a temporal axis, spatial axis and half-sign corner.

[The verifier](scripts/wilson_fit_limit.py) sums the aliases in $\mathbb Q(\sqrt2)$ and checks that the radical cancels. Coarse characters are powers of $i$. All normal equations and their solutions are rational. Every successive leading principal determinant is strictly positive, so convergence yields the unique limiting coefficients. Some rounded outputs are given here. The last row omits (5) as a sensitivity test.

| Input | $10^6 a_s$ | $10^6 a_t$ | $10^6 d$ | $(R_s+R_t)/2$ | Mean of (4) |
|---|---:|---:|---:|---:|---:|
| $SU(2)$ | $4.650855$ | $5.051592$ | $-125.024515$ | $1.07633312$ | $1.07679648$ |
| $U(1)$ | $13.487085$ | $14.711834$ | $-367.734092$ | $1.07637026$ | $1.07682360$ |
| Three Gaussian colors | $4.612860$ | $5.031750$ | $-125.772623$ | $1.07633273$ | $1.07679788$ |

## 6. Equilibrium consequence

By (3), after division of the energy by $b^2$ the only surviving terms are the quartics in the scaled coordinates, now evaluated on unscaled $y=1-\tau$. The convergence is uniform **per face** since all loop functions are bounded, with fixed incidence counts. Denote limits by the same letters. Regularity of the perpendicular pair graph gives
$$
 E_\infty=\sum_p(a_{j(p)}+2d)y_p^2
                 -\frac d2\sum_{p\sim q}(y_p-y_q)^2.                  \tag{11}
$$
Both actual groups have $d<0$ and $a_j+2d<-244/10^6$ for both $j$. Hence the minimizing faces have $y_p=2$ everywhere. This is attainable on every even rectangle with links $U_\mu(x)=(-1)^{\sum_{\nu<\mu}x_\nu}$. The excess above minimum is at least $2(244/10^6)\sum_p(2-y_p)$ by $4-y^2\ge2(2-y)$.

For any fixed $\epsilon>0$ the event with average $2-y_p\ge\epsilon$ has an excess in the limiting action of at least $2(244/10^6)\epsilon$ per face. A sufficiently small fixed product neighborhood of the displayed minimizing configuration costs less than a quarter of this excess per face, uniformly by locality. Its Haar volume is bounded below by $\exp(-C_\epsilon N_{\rm faces})$. For all large $b$ the uniform convergence per face leaves a probability bound $\exp[-c_\epsilon b^2 N_{\rm faces}]$ for the event. Translation invariance and the six plane types yield the asserted single-face limit even on varying even rectangles. Equation (1) follows on $4^4$ by the event $\tau_p>0$ and the actual curvature limit. The two laws separate already on a single plaquette.

## 7. A positive reference that retains both stiffnesses

For adjacent parallel oriented plaquettes let
$$
    D_{p,i}=1-\tau(P_p U_i P_{p+i}^{-1} U_i^{-1})
$$
with bases separated by $+i$ and connecting link $U_i$. Use this definition also when $i$ lies in the plane. Start with coefficient one on every $y_p$. Fit only five sums of $D_{p,i}$, grouping by
1. spatial plane, direction in the plane
2. temporal plane, direction in the plane
3. spatial plane, remaining spatial direction
4. spatial plane, time direction
5. temporal plane, remaining spatial directions.

Each has face multiplier $|d_i|^2$ on its selected planes and directions. Minimize the same quadratic force error using (6), with the two plaquette coefficients held fixed. Equivalently use the seven-column system, subtract the first two Gram columns from the right side and solve the last five rows and columns. The solution in order is approximately
$$
        (0.03619134,-0.03703289,-0.02908194,-0.04095675,-0.05156630).
$$
The resulting action $S_{\rm ref}$ has unit zero-frequency stiffness in both directions. On the whole group $D_{p,i}\le 2(y_p+y_{p+i})$ by the Euclidean chord triangle inequality, so the negative coefficients cost at most four times their magnitude per direction. The rational solution proves
$$
  S_{\rm ref}\ \ge\ 0.719\sum_{p\in s}y_p+0.291\sum_{p\in t}y_p.
$$
This is a candidate local reference for estimates. It has neither an asserted reflection positivity property nor a bound here on its interaction error over multiple steps. In particular (1) is an obstruction to a proposed proof by projection. It says nothing adverse about an exact, unprojected renormalization argument.

## 8. Reproduction

Run `python3 -B scripts/wilson_fit_limit.py` with python-flint. The [18 Lean checks](scripts/CheckWilsonFitLimit.lean) cover the polynomial change of variables, the graph energy comparison and scalar bounds. The torus integral, identification of the normal equations and rational computation are separate arguments.

