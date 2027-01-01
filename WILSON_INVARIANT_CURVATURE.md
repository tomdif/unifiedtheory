# Curvature tests on actual invariant gradients

26 December 2026 · Proof for review · [Route A MH1AI §2](mass_gap_swarm_20261221/route_a_pressure/MECHANISM_HUNT1AI_INVARIANT_CUBE_AND_CORE_SQUEEZE.md) · [Route B W4](mass_gap_swarm_20261221/route_b_affinity/WAVE4_RG_ONEILL_BAND.md) · [Route B W5](mass_gap_swarm_20261221/route_b_affinity/WAVE5_GEOMETRIC_GAP_AND_CROSSOVER.md) · [Rational check](scripts/wilson_invariant_curvature.py)

## 1. What projection can do

Consider the Euclidean four-dimensional periodic Wilson measure on products of unit three-spheres. Write $F=\sum_p(1-\tau_p)$ with $\tau$ the real part of the unit quaternion, $d\mu_b\propto e^{-bF}dU$ with $b\ge0$, and
$$
 B=2I+b\,\mathrm{Hess}\,F,\qquad
 \Gamma_2(f)= B[\nabla f,\nabla f]+\|\mathrm{Hess}\,f\|_{\rm HS}^2.
$$
Here $\Gamma_2$ is for $\Delta-b\nabla F\cdot\nabla$. Take invariant **real polynomials** on all the links, imposing local gauge symmetry, translations, reflections, axis permutations preserving the box, electric center flips and charge conjugation. Write $\mathcal I$ for that space. It concerns the four-dimensional configuration measure. The invariant subspace of the spatial transfer in the [cube test](WILSON_INVARIANT_CUBE_TEST.md) is a separate space.

On **every periodic rectangle with sides at least three**, including odd periods,
$$
 \boxed{\displaystyle
 \inf_{U,f\in\mathcal I}
 \frac{B[\nabla f,\nabla f](U)}{|\nabla f(U)|^2}
 =
 \inf_{f\in\mathcal I}
 \frac{\int B[\nabla f,\nabla f]\,d\mu_b}{\int|\nabla f|^2\,d\mu_b}
 =2-16b .}                                                       \tag{1}
$$
Only nonzero denominators enter. The two infima run over configurations $U$ and polynomials $f\in\mathcal I$, or just the latter, respectively.

For the **full pointwise** quotient including the second derivative of the test function we also get
$$
 \boxed{\displaystyle
 \inf_{U,\,f\in\mathcal I}\frac{\Gamma_2(f)(U)}{|\nabla f(U)|^2}
          \ \le\ 16(b_P-b),\qquad b_3=\frac{23}{110},\qquad
    0.21307930\le\lim_{P\to\infty,\;P\ \mathrm{odd}} b_P\le0.21314390}
                                                                    \tag{2}
$$
on odd $P^4$. The numbers $b_P$ are witnesses, with no optimality claim. W5 studied the analogous geometric obstruction with free horizontal directions and an even-volume construction. Here the test directions arise from globally invariant polynomials.

A one-link evaluation $2+b\sum_{p\ni e}\tau_p\to2-6b$ as in MH1AI does not evaluate the full gradient of the proposed star observable. In particular every gradient of a gauge-invariant scalar vanishes at an all-central configuration by simultaneous conjugation. We give different witnesses. No statement here excludes an **integrated** positive bound for $\Gamma_2$ or proves a mass gap.

## 2. A geodesic using two quaternions

Use the W4 corner inequality $\mathrm{Hess}\,F\ge-16I$. To recall its normalization, add to the negative Hessian of each face the four cross terms of the squared gauge divergence from consecutive sides. In frames transported to one corner, with face angle $\theta$, the longitudinal eigenvalues are $-4\cos\theta-2,0,0,2$. In the transverse complex coordinates the diagonal phase change with increments $\theta/2$ gives a real circulant with first row $(-\cos\theta,-2\cos(\theta/2),-1,-2\cos(\theta/2))$. Its eigenvalues are at most 2. Summing costs 12 per link. The summed cross terms are the squared divergence less the squared sums on opposite half-edges at each vertex. Those squared sums cost at most 4 per link, proving the bound.

Set $c=(1,1,-1,-1)$ and take the constant-in-space links
$$
 U_\mu(s)=
 \begin{cases}
 A=\mathbf i\exp(s\mathbf k),&\mu=1,2,\\
 C=\mathbf j\exp(-s\mathbf k),&\mu=3,4 .
 \end{cases}
$$
Write vectors as $U_e X_e$ and let $X_{x\mu}=c_\mu\mathbf k$. This is the parallel velocity. The same-type plaquettes have product $1$. The mixed ones have product $(AC)^2=-\cos(4s)+\mathbf k\sin(4s)$ up to inversion. Thus $F(U(s))=4|\Lambda|(1+\cos(4s))$. Moreover
$$
               \nabla F(U(s))=-4\sin(4s)\,X.
$$
Indeed, varying any one occurrence on a mixed face by right multiplication with $\exp(h\mathbf k)$ gives derivative $-c_\mu\sin(4s)$ of its action, by quaternion multiplication. The other two components vanish since the imaginary part of the face is parallel to $\mathbf k$ and all partial products preserve its line by conjugation. Each link lies on four mixed faces. It follows that the pointwise quotient for $f=F$ is exactly $2-16b\cos(4s)$ for $\sin(4s)\ne0$. This proves the first infimum of (1).

For any $q>2-16b$, choose a nonzero smooth invariant cutoff $\phi$ supported where $(B-qI)[\nabla F,\nabla F]<0$. A smooth function of this scalar suffices. Sum the quadratic forms of $B-qI$ on the two gradients of $\phi\cos(kF),\phi\sin(kF)$. The sum is
$$
 (B-qI)[\nabla\phi,\nabla\phi]+k^2\phi^2(B-qI)[\nabla F,\nabla F].
$$
Its integral is negative for large $k$, by full support. Approximate in $C^1$ by invariant polynomials to retain strict negativity. For example, extend smoothly to a compact neighborhood, approximate with derivatives on a containing box by polynomials and average over the compact symmetry group acting orthogonally on the ambient coordinates. The same procedure works in $C^2$ below. This proves (1). The oscillation does incur a second-derivative cost.

## 3. The pointwise cost of gauge invariance

Work at a regular configuration, meaning that the gauge stabilizer consists of the common center. In Lie algebra coordinates write
$$
 (d\xi)_e=\operatorname{Ad}_{U_e^{-1}}\xi_x-\xi_y,\quad
 (M\xi)_e=\operatorname{Ad}_{U_e^{-1}}\xi_x+\xi_y,\quad
 R=(d^*d)^{-1},\quad \Pi=dRd^*,\qquad e=(x,y).
$$
For a horizontal gradient $g$ set $J_g z=(z_e\times g_e)_e$. Differentiating invariance of $f$ and using the unit sphere connection gives
$$
    (\mathrm{Hess}\, f)\,d\xi=J_g M\xi .
$$
Indeed the derivative of the gauge vector in direction $Y$ in the covariant frame is $-Y_e\times(M\xi)_e$. The forced columns therefore have squared norm $W=\|J_gMR^{1/2}\|_{\rm HS}^2$ and the vertical-vertical block costs $V=\|\Pi J_gMR^{1/2}\|_{\rm HS}^2$. By symmetry the minimum squared Hessian is **$2W-V$**, setting the horizontal-horizontal block to zero.

Here is the justification for realizing these data under the extra symmetries. Near a principal orbit, a function on the quotient has arbitrary first and symmetric second covariant derivatives in normal coordinates. Its pullback realizes the corresponding horizontal gradient and horizontal-horizontal Hessian, as one sees along initially horizontal geodesics, which remain horizontal by the Killing identity. At a point whose orbit has no extra effective discrete stabilizer, shrink the support in the quotient and sum the translates, which are then disjoint. Approximate the resulting smooth invariant function in $C^2$ as in §2. Thus the infimum is bounded above by the cost with zero horizontal-horizontal block. Such points are dense. A nonidentity lattice motion moves a face for side lengths at least three, and the equality of the two plaquette traces is a proper analytic equation. Nontrivial center flips alone are detected by winding traces. Charge conjugation is inner for $SU(2)$. The gauge principal stratum is dense by using two noncommuting loop holonomies. At every regular point, approximate by these generic points with gradient $(1-\Pi)g$ evaluated using the varying projector. All the displayed costs are continuous there. This last step handles special configurations with additional discrete symmetry.

## 4. Explicit mode sum

Take $U(0)$ in §2 on an odd $P^4$. The two based winding holonomies are $\pm\mathbf i$ and $\pm\mathbf j$, so this is a regular configuration. The vector $g=X$ is horizontal since each link reverses $\mathbf k$ and $\sum c_\mu=0$. Put $p_\mu=2\pi n_\mu/P$, $z_\mu=\cos p_\mu$, and average uniformly over the modes. With $S=\sum z_\mu$, $L=\sum c_\mu z_\mu$, write
$$
 D_\pm=8\mp2L,\qquad G_P=\mathbb E D_+^{-1},\qquad
 T_P=2\mathbb E\frac{S^2}{D_+D_-}.
$$
The $\mathbf i,\mathbf j$ colors have link signs $\epsilon=\pm c$ respectively. In each, $d,M$ have multipliers $\epsilon_\mu-e^{ip_\mu},\epsilon_\mu+e^{ip_\mu}$ so $d^*d=D_\pm$. Their means of $1/D_\pm$ agree by exchanging the coordinate pairs. The third color drops out of $J_g$. Summing the four squared multipliers for $M$ gives $16-D_\pm$. The operator $d^*J_g M$ interchanges the first two colors up to signs with absolute multiplier $2|S|$, since
$$
 \sum_\mu(-\epsilon_\mu-e^{-ip_\mu})c_\mu
                         (\epsilon_\mu+e^{ip_\mu})=\mp2S .
$$
Dividing the two Hilbert–Schmidt squares by $4P^4=\|X\|^2$ now gives
$$
 \frac{W}{\|X\|^2}=8G_P-\tfrac12,\qquad
 \frac{V}{\|X\|^2}=T_P,\qquad
                    b_P=\frac1{16}+G_P-\frac{T_P}{16}.            \tag{3}
$$
This proves the finite bound (2) by §3 and $\mathrm{Hess}\,F[X,X]=-16\|X\|^2$. At $P=3$, enumeration with $z_\mu\in\{1,-1/2,-1/2\}$ gives $G_3=93/616$ and $T_3=27/385$.

## 5. A rational enclosure for the limiting obstruction

The mode averages converge to the torus integrals. Near the two possible singularities, distance $r$ gives an integrable $O(r^{-2})$ bound for both integrands. On the odd grids the distance is at least $\pi/P$. Counting the points in dyadic annuli gives an $O(\eta^2)$ contribution within distance $\eta$, uniformly in $P$. Now take independent uniform angles. Change two of the cosine signs to put $S$ in the denominator. Set $h_j=\mathbb E(S/4)^{2j}$. Then
$$
 G_\infty=\tfrac18\sum_{j\ge0} h_j,\qquad
 T_\infty=\tfrac16\left(1-4\sum_{j\ge1}\frac{h_j}{2j-1}\right).
$$
Indeed $T_\infty=\tfrac12\mathbb E[L^2/(16-S^2)]$. Given $S$, the conditional mean of $L^2$ equals the conditional mean of $(4\sum z_\mu^2-S^2)/3$ by exchangeability. Integration by parts on each circle gives
$\mathbb E[(1-z_\mu^2) f'(S)]=\mathbb E[z_\mu f(S)]$.
Take $f(S)=\tfrac14\operatorname{atanh}(S/4)$, first with a factor $\rho<1$ inside the inverse hyperbolic tangent and then pass to the limit by the integrable bounds above. This yields $6T_\infty=1-\mathbb E[S\operatorname{atanh}(S/4)]$ and the claimed series.

Counting returning steps in two pairs of axes gives
$$
 h_j=\frac{\binom{2j}j}{64^j}
       \sum_{r=0}^j\binom jr^2\binom{2r}r\binom{2j-2r}{j-r}.
$$
On the half $S\ge0$, use $(S/4)^{2j}\le\exp(-j\sum_\mu(1-\cos p_\mu)/2)$. In the cube $|p_\mu|\le1$ use $1-\cos p_\mu\ge11p_\mu^2/24$ and integrate the Gaussian on the whole space. Elsewhere the bound is $e^{-11j/48}<(4/5)^j$. Doubling for symmetry and using $\pi>3$ gives
$$
 \sum_{j>R} h_j\le\frac{32}{121R}+8(4/5)^R.
$$
For the weighted sum divide this tail by $2R+1$. At $R=512$ this gives (2).

Run `python3 -B scripts/wilson_invariant_curvature.py` for the [saved check](data/wilson_invariant_curvature.json). It includes individual quaternion derivatives, a separate real-space rational matrix calculation of both costs on $3^4$, and the last enclosure. These checks concern the test above. The pointwise obstruction does not block a proof retaining integrated Hessian control, averaged transport, or a bound on the invariant thermal trace.

