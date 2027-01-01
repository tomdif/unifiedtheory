# Local fluctuations exhaust the leading scalar susceptibility

[Leading susceptibility](WILSON_VACUUM_LEADING.md) · [Scalar cell estimate](WILSON_CELL_CURVATURE.md)

On the periodic four-dimensional $SU(2)$ Wilson cube, independent fluctuations inside fixed boxes account for the full leading scalar variance in the large-box limit. The remaining long-time signal at spatial momenta tending to zero is smaller than the bound obtained from susceptibility alone. The argument uses the real Wilson action, the first two derivatives of the pressure and ordinary axial transfer positivity.

## 1. Statement and conventions

Take the cube of tick side $n$ with probability Haar, coefficient $b$, and half traces $W_f=\tfrac12\operatorname{Tr}U_f$ on the plaquettes. Let $S=\sum_f W_f$, and suppose along a sequence $n,b\to\infty$ that
$$
 \frac{b}{n^4}\mathbb E_b(6n^4-S)=O(1),\qquad
 \limsup\frac{b^2}{n^4}\operatorname{Var}_b S\le \frac92 .          \tag{1}
$$
These are supplied on the prescribed reference cube at fixed period index by [Leading susceptibility (1)](WILSON_VACUUM_LEADING.md#1-result) under its stated source assumptions.

For the cell $A_x=\tfrac14\sum_{f\subset x+[0,1]^4}W_f$ take the centered spatial Fourier row
$$
  G_t(k)=n^{-3/2}\sum_{\mathbf x}e^{i k\cdot\mathbf x}
                  (A_{(t,\mathbf x)}-\mathbb E_b A_{(t,\mathbf x)}).
$$
Here $k$ is a spatial character in **tick** units, represented in $[-\pi,\pi)^3$. Let $\nu_k$ be its reflected transfer measure at zero free gap between touching one-tick rows, with signed tick energies $E$. For every finite $M\ge0$ and every sequence $k\to0$,
$$
        \boxed{\displaystyle n b^2\,\nu_k((-\infty,M/n])\to0.}    \tag{2}
$$
This includes zero momentum. Equivalently convergence is uniform over any band $|k|\le\epsilon_n\to0$ by taking a maximizing sequence. If $n=P D$ for fixed physical period $P$, choose $M=P E_*$ for fixed physical energy $E_*$. Bounded physical momenta are included. The ordinary squared norm of this row is at least $c b^{-2}$ eventually by [Cell curvature (3)](WILSON_CELL_CURVATURE.md#3-a-uniform-lower-bound-on-the-ordinary-variance). For instance the temporal plaquette coefficients, after the common normalization and phase, are products of two factors $(1+e^{\pm i k_j})/2$ tending to one. The fraction of ordinary variance below the indicated energy is therefore $o(1/n)$.

## 2. What must be accounted for inside a short slab

Write $K(m,k)=\mathbb E_b[\overline{G_0(k)}G_m(k)]$. As in [Cell curvature §2](WILSON_CELL_CURVATURE.md#2-why-the-zero-fourier-mode-suffices),
$$
 K(m,k)\ge0,\qquad
 \sum_{m=0}^{n-1}K(m,k)\le\chi_n:=n^{-4}\operatorname{Var}_b S .
$$
Indeed reflection across the row center gives the adjoint mark, the positive transfer gives nonnegative covariance at distinct rows, and the equal-row term is an ordinary variance. Repeating the coordinate argument makes the all-zero Fourier variance maximal. For $1\le m<n$ the finite-energy contribution is $\int e^{-(m-1)E}\,d\nu_k(E)$, with possible nonnegative endpoint terms.

Fix an integer $L\ge2$ and take $n>2L$. Put
$$
  T_L(k)=\frac1L\operatorname{Var}_b\left(\sum_{t=0}^{L-1}G_t(k)\right)
          =\sum_{|m|<L}(1-|m|/L)K(m,k),
$$
where negative separations are taken modulo $n$ and complex variance means squared absolute deviation. By positivity,
$$
 (n-2L+1)e^{-M}\nu_k((-\infty,M/n])
           \le\sum_{m=L}^{n-L}K(m,k)\le\chi_n-T_L(k).             \tag{3}
$$
We will prove
$$
       \liminf b^2 T_L(k)\ \ge\ \frac{3d_L}{2L^4},\qquad
                       d_L=(3L+1)(L-1)^3                         \tag{4}
$$
at each fixed $L$ as $k\to0$. The right side approaches $9/2$.

## 3. Free variables with the boundary held fixed

Use boxes with vertices $\{0,\ldots,L\}^4$, translated within the slab of times from $0$ through $L$. In each spatial direction pack $\lfloor n/L\rfloor$ intervals of $L$ steps starting at multiples of $L$. If the last endpoint is $n$ it is identified with $0$ only in the ambient torus. Each individual box embeds, and any leftover strip is left fixed. The boxes share at most their boundaries.

A boundary link lies in a boundary three-face. An interior link in direction $\mu$ thus has all three transverse coordinates strictly between $0$ and $L$, and may start at any of $0,\ldots,L-1$ in its own direction. Condition on all links except these interior links in the packed boxes. Any plaquette touching such a link lies in the same box. Its two coordinates transverse to the plaquette are both strictly interior, so **all four four-cells** containing it also lie there. No such plaquette involves an interior link of a different box. Hence the conditional laws of the box interiors are independent. Their actions are $b\sum_{f\subset\text{box}}(1-W_f)$ up to constants from fixed faces.

For a box whose spatial lower corner is $\mathbf x_B$, remove the phase $e^{i k\cdot\mathbf x_B}$ and the normalization $n^{-3/2}$ from its contribution to the slab sum. Each affected plaquette has coefficient
$$
       c_f(k)=\tfrac14\sum_{\text{four incident cells }x}
                        e^{i k\cdot(\mathbf x-\mathbf x_B)} .
$$
It satisfies $|c_f(k)|\le1$ and $c_f(k)\to1$ uniformly within the fixed box, including when a cell is represented across a period. This uses the characters on the actual torus. One may include boundary-only faces with coefficient one, as they have zero conditional variance. Up to an additive constant and sign the quantity to study in each box is $\sum_f c_f(k)(1-W_f)$.

There are $4L(L-1)^3$ interior links. With boundary vertices fixed, gauge-fix the incoming time edge at every strictly interior vertex to identity. These edges form line segments rooted on the lower time face and ending at time $L-1$. Each vertex in the strict interior occurs once as a child. No edge ending on the upper time face is fixed by this choice. In the product Haar integral, conditional on the chosen tree edges the other links are independently translated on the left and right. Boundary links do not move. Gauge invariance of the densities and marks then integrates out the chosen edges exactly. This leaves product Haar on
$$
               4L(L-1)^3-(L-1)^4=d_L
$$
free links before the Wilson weight.

## 4. Boundary gauges with high probability

Identify $SU(2)$ with unit quaternions and use the Euclidean chord distance. Then $1-W_f=\tfrac12|U_f-1|^2$. By translation and coordinate symmetry and (1), the mean of $b|U_f-1|^2$ is bounded uniformly on every face. For a fixed $L$ and $\varepsilon>0$, Markov's inequality and a union bound put every plaquette in a given box within chord $C_{L,\varepsilon}/\sqrt b$ of identity with probability at least $1-\varepsilon$.

Choose a spanning tree of the boundary graph. This graph is connected. From a boundary vertex hold one extreme coordinate fixed and vary the others to zero, then move the retained coordinate to zero. Gauge the boundary tree to identity, using only the fixed boundary links. Such a change of boundary gauges leaves the conditional variance invariant, by extending it to the interior vertices and applying Haar invariance. Each transformed boundary link is now a holonomy around a fixed loop in the box, up to inversion or conjugation. Its distance from identity is bounded by $C_L$ times the largest plaquette chord **in the full box**. Indeed the loop reduces to the constant path by finitely many square moves and cancellation of consecutive inverse steps. To see this, use increasing coordinate paths from the origin to each vertex. Any two such paths to the same vertex differ by swaps of adjacent steps. Compare the paths to the two ends of each positive edge with the path extended by that edge, and reverse this comparison for negative edges. The triangle inequality and invariance of chord under group multiplication give the bound. This does not require filling the loops on the boundary itself.

Thus the event that all boundary links in this gauge are within $C'_{L,\varepsilon}/\sqrt b$ is measurable in the conditioned links and has probability at least $1-\varepsilon$ for each box. No simultaneous good event over the growing number of boxes is used.


## 5. The conditional Gaussian limit

Fix $L$ and any fixed bound on the scaled boundary chords after the gauge in §4. We claim, uniformly over all such boundaries,
$$
 \operatorname{Var}_{\rm box}\!\left(b\sum_f c_f(k)(1-W_f)\right)
                                      \longrightarrow \tfrac32 d_L
                 \qquad (b\to\infty,\ k\to0).                    \tag{5}
$$
Work in the interior tree gauge of §3. For any sequence of eligible boundary data, write each boundary link as $\exp(z_e/\sqrt b)$ in imaginary quaternion coordinates. The $z_e$ are bounded and on a subsequence converge to fixed vectors $\zeta_e$. Write the free links near identity as $\exp(X_e/\sqrt b)$, and put $X_e=0$ on the pinned edges. Use $D$ for the linear oriented plaquette sum on the free links, with the other entries zero. Write $r$ for the corresponding sum of the limiting boundary values, extended by zero on interior links. On compact sets of the $3d_L$ real free variables,
$$
   b\Phi \ \longrightarrow\ Q(X)=\tfrac12\|D X+r\|^2,\qquad
   \Phi=\sum_{f\subset\text{box}}(1-W_f).
$$
This follows by expanding each finite product to first order before taking the squared chord. The scaled weighted sum in (5) has the same limit because the coefficients tend to one.

The map $D$ is injective. For a zero curl, sums along increasing paths from the origin define a vertex potential by the adjacent swaps of §4. It is constant on the boundary by connectivity and zero boundary increments. Every interior value equals its lower boundary root value by the tree pins. Thus every free increment vanishes. The same path argument with ordered group products shows that for identity boundary the unique zero of $\Phi$ on the gauge-fixed product of groups is the all-identity configuration.

For the required moment convergence let $\Phi_0$ denote the price with boundary replaced by identity and the same free links. The triangle inequality applied to each plaquette gives
$$
             \tfrac12\Phi_0-C/b\le\Phi\le 2\Phi_0+C/b
$$
uniformly over these boundaries. Near the identity in unscaled free coordinates $x$ the zero-boundary price satisfies
$c|x|^2\le\Phi_0\le C|x|^2$ by the injective linearization. On the complement of a small chart it has a positive minimum by compactness and the unique zero. Therefore the integrals of the weight times moments through order two outside the chart, even after multiplication by $b^{3d_L/2}$, tend to zero exponentially. In the scaled chart the same multiplication leaves a bounded Haar density converging to a positive constant. The scaled integrands are dominated by $C(1+|X|^4)e^{-c|X|^2}$ since the modulus of the weighted statistic is at most $b\Phi$. Dominated convergence gives the normalizer and both moments in the limiting Gaussian law with density proportional to $e^{-Q(X)}$.

Finally decompose $r$ into its projection onto $\mathrm{ran}\,D$ and the orthogonal residual. Under that Gaussian law, $DX+\operatorname{proj}_{\mathrm{ran}\,D}r$ is a standard normal vector on the $3d_L$-dimensional range. The residual contributes a constant to $Q$. The variance of half the squared norm of this normal vector is $3d_L/2$, independently of $r$. Every sequence of bounded scaled boundary data has such a subsequence with the same limiting variance. This proves the uniform claim (5).

## 6. Removing the conditioned links

Apply the lower bound by expected conditional variance to the slab sum. Independence adds the individual conditional variances, and the removed Fourier phases have modulus one. Use (5) on each good boundary event, discarding the other nonnegative contributions. At fixed $L,\varepsilon$ this gives
$$
 b^2 T_L(k)\ge
 \frac{\lfloor n/L\rfloor^3}{L n^3}
       (1-\varepsilon)\left(\tfrac32d_L-o(1)\right).
$$
Taking the lower limit and then $\varepsilon\downarrow0$ proves (4). Combining (1), (3) and (4),
$$
 \limsup n b^2\,\nu_k((-\infty,M/n])
 \le e^M\left(\tfrac92-\frac{3d_L}{2L^4}\right)
 \le \frac{12e^M}{L}.
$$
The last inequality follows from $d_L=3L^4-8L^3+6L^2-1$. Sending $L\to\infty$ after refinement proves (2). The same calculation shows that the susceptibility in (1) must converge after scaling to $9/2$.

The fixed-box proof uses no rate in (1). The next section tracks the errors for growing boxes.


## 7. A quantitative version for growing boxes

One can keep a power of the bare coefficient by restricting the conditional integral before comparing it with a Gaussian. Assume the first bound in (1), put $\delta_b=(b^2\chi_n-9/2)_+$, and take $L$ sufficiently large with $L^{29}\le b$, $4L\le n$. Then
$$
 n b^2\,\nu_k((-\infty,M/n])
    \le C e^M\left(\delta_b+L^{-1}+\frac Ln+L^2|k|^2\right).       \tag{6}
$$
The constants depend on the uniform first-moment bound. With $n=P_pD_N$, $b\asymp\log n$ as in [Leading susceptibility](WILSON_VACUUM_LEADING.md), and bounded physical spatial momentum, take $L=\lfloor b^{1/29}\rfloor$. The right side in (6) is $O_{p,M}(b^{-1/29})$ for a fixed bound on that momentum.

### Geometry and the restricted chart

Choose a shortest-path tree in the boundary graph rooted at the origin. Its depth is at most $4L$ by the path in §4. Combined with the time edges pinned in §3 it is a tree of the whole box of depth at most $5L$. After those gauges each link satisfies
$$
    |U_e-1|\le C L^2\max_f |U_f-1| .
$$
Indeed the tree loop has at most $10L+1$ steps. For the canonical coordinate paths with axes in fixed order, extending one such path by one positive step takes at most $4L$ adjacent swaps to put it in order. Apply the comparison independently to each loop edge, reversing negative steps, and telescope as in §4. The additive version for any real vector-valued edge assignment $x$ zero on the combined tree is
$$
                    \|x\|_\infty\le C L^2\|dx\|_\infty .          \tag{7}
$$
Here $d$ denotes the linear oriented square sum on all links.

In a given box call $b\Phi\le L^5$ the small-action event. Its probability under the full law is at least $1-C/L$, by the first bound in (1) and the $O(L^4)$ faces. Call a boundary admissible if it has **some** extension with this action bound. The minimum over the compact link space is continuous in the boundary. For any such extension the combined tree gauge puts all links in the principal exponential chart, with scaled logarithms $x_e$ satisfying $\|x\|_\infty\le C L^{9/2}$ by the chord inequality. The boundary part of $x$ depends only on the boundary. The following estimates are uniform in the particular admissible boundary.

Whenever $\|x\|_\infty\le C_1 L^{9/2}$, expand the four quaternion factors of each face. With imaginary vectors embedded in the quaternions,
$$
 \big\|\sqrt b\,(U_f-1)_f-dx\big\|_2
       \le C L^2\|x\|_\infty^2/\sqrt b
       \le C L^{11}/\sqrt b\le C L^{-7/2}.                       \tag{8}
$$
The factor $L^2$ counts the square root of the number of faces. For every small-action extension $\|\sqrt b\,(U_f-1)_f\|_2\le\sqrt2 L^{5/2}$, so $\|dx\|_2\le 2L^{5/2}$ for large $L$.

Use $X$ for the free coordinates and $r$ for the linear curl of the actual scaled boundary extended by zeros, so $dx=DX+r$. For admissible boundaries restrict to
$$
                  \mathcal E=\{X:\|DX+r\|_2\le4L^{5/2}\}.
$$
By (7) this entire set satisfies $\|x\|_\infty\le C_1 L^{9/2}$ for a fixed $C_1$, so it maps injectively into the chart and (8) applies. The event of admissibility and membership in this chart subset contains the small-action event. It therefore has probability at least $1-C/L$ after averaging over boundaries. This avoids any need for a uniform lower bound on the conditional probability of $\mathcal E$.

### Comparing the variances inside the chart

On $\mathcal E$, the Euclidean norms on the two sides of the linear approximation in (8) are $O(L^{5/2})$. Comparing squared norms costs at most $C L^{5/2}L^{-7/2}=C/L$ in the action. The same error bound applies with face coefficients of modulus at most one, by Cauchy–Schwarz. The log of the Haar Jacobian, apart from constants, has modulus at most $C L^4 L^9/b$ since each free-link density has the factor $(\sin(|X_e|/\sqrt b)/(|X_e|/\sqrt b))^2$. Thus the conditional law restricted and renormalized on $\mathcal E$ dominates $e^{-C/L}$ times the Gaussian of §5 restricted and renormalized there.

For the real part of the weighted statistic use the Gaussian quadratic
$$
              Q_k=\tfrac12\sum_f \Re c_f(k)\,|(DX+r)_f|^2 .
$$
The real weights are between $1-C L^2|k|^2$ and $1$ by the cell formula. Under the unrestricted Gaussian, $DX+r=Z+r_\perp$, with $Z$ standard normal on the $3d_L$-dimensional range and $r_\perp$ orthogonal to it. The latter has norm at most $2L^{5/2}$ by existence of a small-action extension. The symmetric quadratic matrix on the range is the compression of those real weights. Every eigenvalue differs from one by at most $C L^2|k|^2$. The linear part is orthogonal to the quadratic part in Gaussian covariance. Hence
$$
          \operatorname{Var}(Q_k)
              \ge \tfrac32d_L(1-C L^2|k|^2).
$$
Restricting to $\mathcal E$ costs an exponentially small additive error in this bound. Indeed the complement requires $\|Z\|\ge2L^{5/2}$, while $\mathbb E e^{\|Z\|^2/4}=2^{3d_L/2}$. The discarded moments of $Q_k$ through order two are $O(e^{-cL^5})$ by $|Q_k|\le C(\|Z\|^2+L^5)$ and the same exponential estimate.

The standard deviation changes by at most $C/L$ under the uniform error in the weighted statistic. Variance under the restricted Wilson law is bounded below by $e^{-C/L}$ times the restricted Gaussian variance of that statistic, by minimizing the expected squared deviation over constants. Taking just the real part gives a lower bound for complex variance. Combining these estimates yields a conditional lower bound
$$
              \tfrac32d_L(1-C/L-C L^2|k|^2)
$$
for the scaled mark on admissible boundaries given $\mathcal E$. For example, to handle the standard-deviation error one may use $(u-v)_+^2\ge(1-1/L)u^2-Lv^2$ for $u,v\ge0$.

At each fixed boundary the unconditional box variance is at least the last lower bound times the conditional probability of $\mathcal E$ if admissible, and is nonnegative otherwise. For a negative displayed lower bound (6) follows directly from (3) after increasing its constant. Otherwise use the averaged probability $1-C/L$ from above. Summing as in §6 and using $\lfloor n/L\rfloor^3\ge(n/L)^3(1-3L/n)$ proves
$$
              b^2 T_L(k)\ge\tfrac92-C(L^{-1}+L/n+L^2|k|^2).
$$
Equation (3) now gives (6). Even this rate leaves open smaller spectral weights at arbitrarily low energy.

