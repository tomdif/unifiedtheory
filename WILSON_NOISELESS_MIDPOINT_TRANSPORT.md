# Removing the Gaussian noise from parallel transports on Wilson midpoints

27 December 2026 · Proof for review · [Ordered twists](WILSON_ORDERED_CURVATURE_TWISTS.md) · [Actual links](WILSON_ACTUAL_TREE_TRANSPORT.md)

## 1. Statement

Use the multi-crossing setting of [the midpoint product](WILSON_MIDPOINT_JACOBIAN.md) with $b\ge1$. The spatial cuts on a step in temporal gauge are $X,Y$. For each transverse slot use
$$
      M=(X+Y)/2,\qquad \widehat M=M/|M|,\qquad F=\operatorname{Im}(Y X^{-1}).
$$
The link orientation may be chosen separately, with $X,Y$ inverted together for a reversal. Midpoints and curvatures use that orientation. Exact zero midpoints have probability zero.

On each marked step order the transverse slots. For slot $i$ use a deterministic path from the common root of that step to the tail of the slot with no link repetition, using only slots earlier on the same step. Inverses are allowed. Use the same transverse root site through the time interval. Write $D_i(\widehat M)$ for its product. Paths may overlap arbitrarily. Over a list of paths of lengths at most $L$ with $L\le C_0 b$, let $w_i$ be real deterministic weights. Use $\mathcal C$ for the cost from [the product calculation](WILSON_MIDPOINT_JACOBIAN.md#1-setting-and-trace-costs) with the single root exception. This is one in stationary time or for a single step. With the endpoint improvement it is at most $H^{(k-1)/p}$ for $k<p$ in periodic time. Then for each fixed $1\le q<\infty$,
$$
  \boxed{\displaystyle
    \left\|\sqrt b\sum_i w_i\,\operatorname{Ad}_{D_i(\widehat M)} F_i
                   \right\|_{L^q}
       \le C_{q,C_0}\left[
           (1+\sqrt{\log\mathcal C})\|w\|_2+
                                 e^{-c_q b}\|w\|_1\right].}           \tag{1}
$$
These transports are made entirely from the two original endpoint fields. When the number of terms is polynomial in $b$ the last term is absorbed into the first, with constants allowed to depend on that polynomial. A long product of separately averaged noisy directions could attenuate the signal. Here the cancellation of the attenuation is explicit.

## 2. A finite inverse for the adjoint entries

For a nonzero quaternion $z$ write $A(z)=\operatorname{Ad}_{z/|z|}$ on imaginary quaternions. Each entry is $P(z)/|z|^2$ with $P$ a homogeneous harmonic polynomial of degree two on $\mathbb R^4$. Indeed $P$ comes from $z u\bar z$ for an imaginary coordinate $u$. Its Laplacian is twice the sum of the conjugates by the four coordinate units, which vanishes. For any real $\alpha$ away from the origin,
$$
           \Delta(P(z)|z|^\alpha)=\alpha(\alpha+6)P(z)|z|^{\alpha-2}.
$$
Thus $\Delta A=-8 A/|z|^2$, $\Delta^2 A=64 A/|z|^4$ and $\Delta^3 A=0$ there.

Choose a smooth radial cutoff $\chi$ equal to zero for $|z|\le1/2$, equal to one for $|z|\ge5/8$, with values in $[0,1]$. Define
$$
       B_b(z)=\chi(z) A(z)
                    \left(1+\frac1{b|z|^2}+\frac1{2b^2|z|^4}\right)
$$
extended by zero at zero. Then
$$
  \sup_z\|B_b(z)\|\le e^{12/b},\qquad
  \left\|\mathbb E_\zeta B_b(M+\zeta/(2\sqrt b))-A(M)\right\|
                      \le C e^{-c b}\quad (|M|\ge3/4) .              \tag{2}
$$
The same holds for transposes used on reversed steps. To prove the second estimate use $\tau=1/(8b)$ and $D=\chi A$. The Gaussian expectation is convolution by $e^{\tau\Delta}$. Outside the cutoff annulus $B_b$ equals $(1-\tau\Delta+\frac12\tau^2\Delta^2)D$. Their difference is bounded uniformly and supported on that annulus. Moreover
$$
 \frac{d}{ds}\left[e^{s\Delta}
            (1-s\Delta+\tfrac12 s^2\Delta^2)D\right]
                      =\tfrac12 s^2 e^{s\Delta}\Delta^3 D .
$$
The third Laplacian of $D$ is bounded and supported on the same annulus. All differentiations are justified by the smooth bounded derivatives and the Gaussian integral. At $|M|\ge3/4$ the distance to its support is at least $1/8$, so both the integrated derivative and the annular error are bounded by $C e^{-c/\tau}$ by the Gaussian tail. This proves (2), including the sign of the first correction. All cutoffs and transposes preserve the requisite endpoint gauge covariance.

## 3. Joint estimate

Replace the adjoint matrix on each path by the product of these corrected matrices at the noisy $Z$, using a transpose at each reversal. Each product has norm at most $e^{12L/b}$. The weights for a fixed direction of the sum in (1) are therefore allowed by the ordered rule, with squared norm sum at most $b e^{24C_0}\|w\|_2^2$. Applying [the compensated bound (1)](WILSON_ORDERED_CURVATURE_TWISTS.md) for each real scalar parameter gives a tail at scale $C_{C_0}\|w\|_2$ with prefactor at most $6\sqrt{\mathcal C}$ by the two signs and three components. Integrate above $C_{C_0}(1+\sqrt{\log\mathcal C})\|w\|_2$, using the probability bound one below, to obtain the first term of (1). It still holds after conditional expectation over the auxiliary Gaussians given the original field.

Within each path the conditional expectation factors because it has no repeated slot. The different paths need no such independence. When every midpoint on a path has norm at least $3/4$, a telescoping product bound using (2) costs $C_{C_0} L e^{-cb}$. Also $|M|^2=(1+\operatorname{Re}(YX^{-1}))/2=1-S/2$ for the face price $S$. By [the one-face bound](WILSON_FACE_LAPLACE_ORDER.md) the complementary event has probability at most $C L e^{-c b}$. There the two path matrices are bounded by $1+e^{12C_0}$ in total. Use $|F_i|\le1$, absorb the factors polynomial in $b$ by decreasing $c_q$, and sum the errors by the triangle inequality. This proves (1).
