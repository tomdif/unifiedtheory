# Eight electric sectors obstruct a crossing on short Wilson rectangles

1 January 2027 · Analytic argument for review · [Fixed clocks](WILSON_ROW_HOLONOMY.md) · [Rectangle test](WILSON_PACE.md) · [Twisted geometry](WILSON_TWISTED_SHORT_BOXES.md) · [Face estimate](WILSON_FACE_LAPLACE_ORDER.md)

**Claim for review.** For the four-dimensional defining $SU(2)$ Wilson law with probability Haar, unit quaternions and price $1-\operatorname{Re}U$, take $L=4m$, $t=2m$, $V=L^3 t$. Keep **all** electric sectors. For absolute constants $c,C>0$, all large coefficients $b$ and $4\le L\le c b^{1/7}$ the argument below gives
$$
       \frac{Z_b(L,L,L,2t)}{Z_b(L,L,L,t)^2}\le\frac18+C b^{-3}.       \tag{1}
$$
Thus any witness for [the loss threshold $0.052$](WILSON_PACE.md) would require $m>(c/4)b^{1/7}$. The [earlier bound](WILSON_ROW_HOLONOMY.md) gives stronger decay at fixed size. The range excluded here grows as a power of the bare coefficient. At $b\asymp\log D$ it leaves most of the range up to $m\asymp D$ open.

This argument uses the ordinary finite law and the elementary geometry of the [twisted charts](WILSON_TWISTED_SHORT_BOXES.md). It needs no continuum or history comparison. Section 7 identifies a shorter route through $b^{1/12}$. The stronger exponent uses all of the estimates below, including the uniform chart and Gaussian bounds. Neither estimate is in the Lean audit.

## 1. Temporal twists

Each of three commuting involutions changes the signs of all links through a fixed spatial seam in one direction. Spatial plaquettes are unchanged, as is the kinetic kernel under the simultaneous change on two slices. The products $W_\eta$, $\eta\in\mathbb F_2^3$, therefore commute with the positive gauge-projected transfer $T$. Write
$$
               Z_\eta(b)=\operatorname{Tr}(W_\eta T^t).
$$
Closing the time direction with $W_\eta$ changes the plaquette signs only at intersections of the time seam with the chosen spatial seams. With signs $\sigma_f$ and $E=\tfrac12\sum_f|1-\sigma_f U_f|^2$ this is the integral of $e^{-bE}$. In particular $0< Z_\eta(b)\le Z_0(b)$ by unitarity and positivity of $T^t$.

We will prove $Z_\eta(b)/Z_0(b)\le C b^{-3/2}$ for $\eta\ne0$. The probability of sector $\chi$ under $T^t/Z_0(b)$ is $p_\chi=\tfrac18\sum_\eta(-1)^{\chi\cdot\eta} Z_\eta(b)/Z_0(b)$. The purity in (1) is the sum of squares of the individual eigenvalue probabilities. It is bounded by $\sum_\chi p_\chi^2=\tfrac18\sum_\eta (Z_\eta(b)/Z_0(b))^2$, giving (1).

## 2. A low energy set and a choice of root

The part of a twisted integral with $E>E_*:=K(V+\log b)/b$ is at most
$$
 e^{-bE_*/4} Z_\eta(3b/4)\le e^{-bE_*/4} Z_0(3b/4)
                 \le e^{-bE_*/4} 2^{(3/4)6V}Z_0(b).
$$
Use the [ordinary face estimate](WILSON_FACE_LAPLACE_ORDER.md#1-bound) with every $u_f=1/4$. Fix $K$ large enough to make this at most $b^{-4}Z_0(b)$.

For each possible root put the seams at the ends of its fundamental intervals. One can move the seams by fixed central signs on links. To move one seam of an $i4$ background, multiply the links crossing the other seam throughout the intervening strip by $-1$. The boundary is the symmetric difference of the two lists of negative faces. Combine these moves for the required axes. The signed chord at every face is preserved. These changes and vertex gauges preserve product distances and Haar volume.

In coordinate tree gauge take root paths in axis order. Let $h_i$ be the four based period products. Compare a link with one off the seams and with $h_i$ on a wrap in its direction. Move the link step through the ordered path by adjacent swaps. This needs at most $CL$ swaps for a nonwrapping link. For a wrap move the resulting full cycle back to the root across the earlier coordinates using at most $CL^2$ swaps in total. At least one direction at each swap is nonwrapping, so the prescribed face sign is positive. For the six root commutators instead fill the coordinate rectangles. Their sign bits are $\omega_{i4}=\eta_i$ and $\omega_{ij}=0$ for spatial $i,j$.

Write $d_e$ for each link error and $q_{ij}=|h_i h_j-(-1)^{\omega_{ij}}h_j h_i|$. Each error is bounded by a sum of the signed face chords at the exchanges. At each fixed relative label the list translates with the root. For $k$ exchanges the mean squared error over roots is at most $2k^2 E/V$ by Cauchy–Schwarz, even with repeated positions. Only $O(V/L)$ links wrap. Thus **one root** gives
$$
           \sum_e d_e^2+(V/L)\sum_{i<j} q_{ij}^2\le C L^3 E .         \tag{2}
$$

Take $\eta\ne0$ and choose the time axis and a spatial axis with bit one. Their holonomies nearly anticommute. Conjugation by the other bounds each scalar part by half the anticommutator chord. The scalar equation bounds the imaginary dot product by a constant times that chord. Orthogonalize and conjugate to approximate $\mathbf i,\mathbf j$ with error $O(\max q_{ij})$. The two remaining holonomies satisfy prescribed signs against both. The simultaneous eigenspaces of conjugation by $\mathbf i,\mathbf j$ are four real lines. Projecting away the three wrong lines leaves two signed choices per remaining holonomy up to the same error. Both remaining spatial holonomies lie near signed powers of the spatial unit, so the exact choices commute.

Only wrapping links need this last adjustment. By (2) the field lies within distance $CL^{3/2}\sqrt E$ of an exact signed flat field modulo gauge, in the unnormalized product metric. Undo the seam moves. All exact solutions at the original seams belong to the same four gauge orbits by the zero-error argument at a fixed root. There is no volume multiplier from the choice of root in the integral. For $L\le c b^{1/7}$ we have
$$
        L^{3/2}\sqrt{E_*}\le C_K(L^{7/2}+L^{3/2}\sqrt{\log b})/\sqrt b.
$$
The resulting tube radius is as small as needed by taking $c$ small and then $b$ large.

## 3. Two gauge charts

Use the link chart around a reference field $R$,
$$
      (g,a)\mapsto \big(g_x \exp(a_e) R_e g_{x+\hat\mu}^{-1}\big)_e,
          \qquad D_R^*a=0 .
$$
Here $D_R$ is the adjoint gradient on vertices and $d_R$ the linearized plaquette curl. For a signed flat reference, adjoint transport is flat. Use representatives with identity links away from the seams and constant quaternion units on the wraps. Their adjoint matrices are diagonal signs in the three imaginary coordinates. In the twisted case the three sign characters are all nonzero, since two seam rotations are half turns about perpendicular axes. Use the full vertex gauge group in this case. At the ordinary reference $R=1$ fix the root gauge to one, which leaves the image of the gradient unchanged.

In the twisted case minimize the sum of squared geodesic distances to $R$ over gauge transformations. The coordinatewise geodesic distance is at most $\pi/2$ times the chord. The minimizing field therefore has the form $\exp(a_e)R_e$ with $\|a\|_2\le CL^{3/2}\sqrt E$. Differentiating the squared distance at the two endpoints of each link gives $D_R^*a=0$ exactly. This uses the radial derivative of squared distance inside the injectivity radius. Thus the charts cover the required set. Multiplicity can only increase an upper bound from integrating their positive densities.

Use frequencies $p_i=2\pi(j_i+\chi_i/2)/N_i$, $(N_i)=(L,L,L,t)$. Let $\Delta_\chi$ be the scalar Laplacian of sign character $\chi$, with symbol $\Lambda(p)=4\sum_i\sin^2(p_i/2)$, and $\Delta$ its periodic version. On the cover the gradient is multiplication by the vector with entries $e^{ip_i}-1$ and the curl is exterior product with it. At every nonzero momentum $d_R^*d_R$ on transverse fields has eigenvalue $\Lambda$ with multiplicity three per color. At ordinary zero momentum all twelve one-form coordinates are harmonic. Determinants are real-space determinants computed by complexification.

On nonzero frequencies, $\Lambda\ge c_1/L^2$ and $\sum\Lambda^{-1}\le CV$ by shell counts in dimension four. Each scalar evaluation of the inverse gradient on its range has bounded Euclidean functional norm by Fourier Cauchy–Schwarz. For the based periodic gauge, subtract the value at the root from the mean-zero solution. This at most doubles that bound. In particular $\|g-1\|_\infty\le C\|Dg\|_2$ for a based gauge, applied to its ambient quaternion components.

The ordinary chart is injective on $\|a\|_2\le\epsilon$ for small absolute $\epsilon$. If a based gauge relates two such fields $a,a'$, then $\|Dg\|_2\le2\epsilon$. Write $g=\exp\xi$ with $\|\xi\|_\infty\le C\epsilon$ and $\|D\xi\|_2\le C\|Dg\|_2$. On a link factor the transformation as $\exp(\operatorname{Ad}_{g_x} a_e)g_xg_y^{-1}$. The logarithm of $g_xg_y^{-1}$ differs from $\xi_x-\xi_y$ by at most $C\epsilon|\xi_x-\xi_y|$, using smoothness and vanishing on the diagonal. The product logarithm contributes at most $C|a_e|\,|\xi_x-\xi_y|$ more. The conjugation error in total norm is at most $C\|a\|_2\|\xi\|_\infty\le C\epsilon\|D\xi\|_2$. Consequently $a'-a$ equals the gradient of $\xi$ up to sign and an error of norm at most $C\epsilon\|D\xi\|_2$. Orthogonality forces $D\xi=0$, hence $g=1$.

## 4. The volume element

Use invariant orthonormal frames and Euclidean measure on the transverse subspace. The derivative $J_0$ at zero consists of the gradient and the isometric inclusion of its orthogonal complement. For the ordinary chart the rooted scalar determinant is $\det'\Delta/V$, by the normalized constant zero mode. The absolute Jacobians are
$$
   (\det'\Delta/V)^{3/2} \quad\text{and}\quad
               \prod_{\chi}\big(\det\Delta_\chi\big)^{1/2}
$$
respectively, where the second product runs over the three twisted colors.

For uniformity in volume we check that at small $a$ the log Jacobian changes by $O(\|a\|_2^2)$. In link coordinates put $B=(J_a-J_0)J_0^{-1}$. Each evaluation of the gauge component of $J_0^{-1}$ is bounded by the inverse-gradient estimate. Its transverse component is an orthogonal projection. The rows at edge $e$ of $B$ therefore have Euclidean norm at most $C|a_e|$, and after removing the term linear in $a_e$ at most $C|a_e|^2$. Indeed, translating the output derivative to the identity on the right gives, at unit gauge,
$$
   X_x-\operatorname{Ad}_{\exp(a_e)}\operatorname{Ad}_{R_e}X_y
                 + (d\exp)_{a_e}(u_e)\exp(-a_e)
$$
for vertex variation $X$ and transverse variation $u$. All first-order corrections are commutators with $a_e$. Each has zero diagonal in color, whereas $J_0^{-1}$ preserves colors. Thus $|\operatorname{tr} B|\le C\|a\|_2^2$ and $\|B\|_{\rm HS}\le C\|a\|_2$. For $\|a\|_2\le\epsilon$ the log determinant series is bounded as claimed by $|\operatorname{tr}B^k|\le\|B\|_{\rm HS}^2\|B\|_{\rm op}^{k-2}$ for $k\ge2$. The estimates hold at every gauge by isometry.

Let $H=2\pi^2$ be the volume of the unit three-sphere. Probability Haar contributes $H^{-4V}$. The ordinary chart has gauge volume $H^{V-1}$. In the twisted upper bound we can use $H^V$ on each of four orbits, counting the two-element central stabilizer twice harmlessly.

## 5. The ordinary lower bound

At a flat reference and inside the chart, Taylor expansion of the signed face chords gives
$$
 E(a)=\tfrac12\|d_Ra\|_2^2+\mathcal C_3(a)+O(\|a\|_4^4),\qquad
       \mathcal C_3(a)=\langle d_Ra,Q_2(a,a)\rangle.                 \tag{3}
$$
The quadratic chord correction is polarized to a bilinear form with $\|Q_2(v,w)\|_2\le C\|v\|_4\|w\|_4$. These statements follow facewise from the four exponential factors and fixed incidence. In particular the third-order term is odd.

For the ordinary law write $a=h+n$, with $h$ constant and $n$ transverse of zero mean. In orthonormal coordinates take the twelve components of $h$ of absolute value at most $r=L b^{-1/4}$. Thus $\|h\|_2\le Cr$, $\|h\|_4\le C r/V^{1/4}\le C b^{-1/4}$. Under the Gaussian density proportional to $\exp(-b\|dn\|_2^2/2)$, each component variance is at most $C/b$ by the inverse frequency sum. Restrict to the symmetric set
$$
                 \|n\|_2\le C L^2/\sqrt b,\qquad
                 \|n\|_4\le C L/\sqrt b .
$$
Its Gaussian mass is at least half by the second and fourth moments with large fixed $C$. Throughout this set $\|a\|_2=o(1)$ and $b\|a\|_4^4\le C$. Average the integrands at $a,-a$. By (3) the two cubic exponentials average to at least one after taking out the quadratic and bounding the remainders. The Jacobian is bounded below at both points. Integrating the harmonic box and the other $9(V-1)$ Gaussian directions now yields
$$
       Z_0(b)\ge c_2 H^{-3V-1} V^{-3/2} r^{12}
              (2\pi/b)^{9(V-1)/2}(\det'\Delta)^{-3}.                \tag{4}
$$
The determinant power includes the gauge Jacobian. No restriction was imposed on the ordinary law prior to this lower bound.

## 6. The twisted upper bound

For twisted transverse fields a discrete Sobolev inequality gives $\|a\|_4\le C\|d_Ra\|_2$. Indeed group frequencies by $2^j\le\sqrt\Lambda<2^{j+1}$. Each nonempty group has at most $CV2^{4j}$ points, so $\|a_j\|_\infty\le C2^{2j}\|a_j\|_2$. Bound $\|a\|_4^2$ by twice the sum of product norms for $i\ge j$. Each is at most
$C2^{j-i}(2^i\|a_i\|_2)(2^j\|a_j\|_2)$. Summing the geometric kernel gives the claim. All twisted colors have no zero mode.

On the set obtained in §2, $\|a\|_2$ is small. The chord expansion and the Sobolev inequality give
$$
    \|d_Ra\|_2\le\sqrt{2E}+C\|a\|_4^2
             \le\sqrt{2E}+C'\|d_Ra\|_2^2.
$$
Since $\|d_Ra\|_2\le C\|a\|_2$, absorb the last term to get $\|d_Ra\|_2\le C\sqrt{E_*}$. Put $A=\sqrt b\,a$. Relative to the centered Gaussian with exponent $-\|d_RA\|_2^2/2$, the exponential correction is bounded above on the retained set by
$$
       \exp(C\sqrt{E_*}\,\|A\|_4^2).                                \tag{5}
$$
Indeed $|\mathcal C_3(a)|\le C\|d_Ra\|_2\|a\|_4^2$, and the fourth-order remainder is smaller than the same bound up to constants.

Here is the concentration estimate used below. For a function $f$ of standard Gaussian variables with Lipschitz constant $D$, the expectation of $\exp(f-\mathbb E f)$ is at most $\exp(\pi^2D^2/8)$. For smooth functions take independent standard vectors $X,Y$, use Jensen to replace the centered difference by $f(X)-f(Y)$ inside the exponential, and integrate the derivative along $Y\cos s+X\sin s$, $0\le s\le\pi/2$. Jensen in uniform $s$ gives the stated bound since the velocity at each point is an independent standard Gaussian. Smooth approximation with the same Lipschitz bound proves the general case. Scaling the function gives Gaussian upper tails.

In standard Gaussian coordinates for $A$, Euclidean displacements are measured by $\|d_R\Delta A\|_2$ where $\Delta A$ denotes the field increment. Thus $\|A\|_4$ is uniformly Lipschitz by Sobolev. Its mean is at most $CL$ by the fourth moment bound from the inverse frequency sum. For large fixed $K_1$ its tail above $u\ge K_1 L$ is bounded by $e^{-c_3u^2}$. Integrating this tail against (5) gives a uniform bound on the part with $\|A\|_4>K_1 L$, since $\sqrt{E_*}=o(1)$.

On the remaining part use the symmetric convex set
$$
             \|A\|_4\le K_1 L,\qquad
             \|d_RA\|_2\le C\sqrt{bE_*}.
$$
The remainder in the exponent in (3) is at most $C_{K_1} L^4/b$. The odd correction $-\mathcal C_3(A)/\sqrt b$ is Lipschitz in the standard Gaussian coordinates on this set with constant at most
$$
           C_{K_1}\frac{L^2+L\sqrt{bE_*}}{\sqrt b}=O(1).
$$
For the derivative on the first factor use the bound on $Q_2$. For a derivative on either other factor use Sobolev on the increment. Extend with that same constant by taking the infimum of the values plus the Lipschitz constant times distance. Antisymmetrize by half the difference at opposite points. This keeps the prescribed values and gives mean zero. The preceding exponential bound proves that the total Gaussian correction on this part is bounded as well.

There are $9V$ Gaussian coordinates here. Each adjoint character contributes the power $-3/2$ of its determinant from the transverse integral and $+1/2$ from the gauge volume element. Restoring the high-energy error,
$$
        Z_\eta(b)\le C H^{-3V}(2\pi/b)^{9V/2}
                  \prod_\chi(\det\Delta_\chi)^{-1}
                    + b^{-4} Z_0(b).                               \tag{6}
$$

## 7. Cancellation and the shorter range

Turning one periodic axis of length $N$ antiperiodic replaces the product along that axis at fixed other frequencies by $2(\cosh(Nu)+1)$ in place of $2(\cosh(Nu)-1)$, with $2\cosh u=2+\Lambda_{\rm other}$. Factor over roots of $z^N=\pm1$ to see this. At the first flip and zero other frequencies the periodic product with zero removed is $N^2$, whereas the antiperiodic product is four. Every subsequent ratio is at most one in the periodic-over-antiperiodic direction. Hence for every nonzero sign character,
$$
                \det'\Delta/\det\Delta_\chi\le L^2/4 .
$$
Divide (6) by (4) and use $V=L^4/2$, $r=L b^{-1/4}$. This gives
$$
      Z_\eta(b)/Z_0(b)
             \le C V^{3/2} b^{-9/2}r^{-12} L^6+b^{-4}
             \le C' b^{-3/2},
$$
as needed for (1).

A shorter argument is available for $L\le c b^{1/12}$. Even charging $O(L^2)$ swaps on every link and adjusting all links in (2) gives distance $CL^2\sqrt{E_*}=o(1)$. In §6 stop after absorbing the curl estimate. By (3) and Sobolev the exponential correction is at most $\exp(C b E_*^{3/2})=O(1)$ directly. This bypasses the Gaussian concentration and extension steps. For the Jacobian one can also use $\|J_0^{-1}\|_{\rm HS}\le CL^2$ by the bounded row estimates, $\|J_a-J_0\|_{\rm HS}\le C\|a\|_2$ and $\|a\|_2\le CL\sqrt{E_*}$ on twisted fields by the frequency gap. Their product is small. On ordinary fields the same product is $O(L^3 b^{-1/4}+L^4/\sqrt b)$, small when $c$ is small. Trace norm control then bounds the log determinant without the color cancellation.

The short-box limit constrains the lower end of a possible clock. It supplies no upper bound on the time needed for a single electric sector to dominate, and gives no mass estimate for the reconstructed theory.

## 8. A direct check at any larger clock

Two scalar bounds help specify the remaining search. Let $P$ be the purity on the left of (1) and $w_\eta=Z_\eta/Z_0$. For any single twist, split the thermal weights into its plus and minus eigenspaces. Their sums are $(1\pm w_\eta)/2$, hence
$$
                     P\le (1+w_\eta^2)/2 .
$$
Thus any witness for $P\ge0.9494$ requires **each** nonzero twist ratio to be at least $\sqrt{0.8988}>0.94805$. For the original strict test $P>e^{-0.052}$ use $\sqrt{2e^{-0.052}-1}$ instead.

Conversely, write $P_0$ for the purity after restricting to the trivial global electric character and normalizing again. Then $P\ge p_0^2P_0$. It suffices to prove
$$
           \frac17\sum_{\eta\ne0} w_\eta\ge0.98,\qquad P_0\ge0.984
$$
at the **same** measurement and clock, since $p_0\ge0.9825$ and $0.9825^2(0.984)=0.94986135$. This separates a twist estimate and a neutral spectral estimate. Neither is established at the required physical times. The [finite checks](scripts/check_wilson_twisted_clock.py) cover the discrete sign geometry, character algebra and rational margins. The [saved checks](data/wilson_twisted_clock.json) count 672 signed quaternion solutions, 666,624 step exchanges and 6,560 sector weight vectors. The integral estimates need independent mathematical review.
