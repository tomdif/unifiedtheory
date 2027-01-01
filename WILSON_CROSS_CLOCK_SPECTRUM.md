# Comparing the spectral measures of two lattice directions

29 December 2026 · Proof for review · [Mixed moments](WILSON_SLIT_MOMENT.md) · [Iterated bound](WILSON_SPECTATOR_MASS.md) · [Application to Wilson theory](WILSON_LATTICE_DISPERSION.md)

## 1. Reflected spaces

Use a translation-invariant lattice probability law reflection positive and reflection invariant in all axial site and bond mirrors and all diagonal mirrors $x_i\pm x_j=k$ for integer $k$. Local observables can use bonds with both endpoints in the relevant closed half-space. The [periodic Gibbs state theorem](WILSON_PERIODIC_MIRRORS.md#1-claim-and-scope) gives these hypotheses for any periodic Gibbs state of the isotropic four-dimensional $SU(2)$ Wilson specification at positive coefficient, including every local limit of periodic cubes at a fixed coefficient. No limit of the mesh is used here.

For a primitive normal $c$ equal to an axial step or the sum or difference of two perpendicular axial steps, use its mirror $\theta_c$ through zero. For bounded local $F,G$ on the positive half-space write
$$
             \langle F,G\rangle_c=\mathbb E[\overline{\theta_c F}\,G].
$$
Complete after quotient by the null space. Translation by $c$ gives a positive self-adjoint contraction $T_c$. Wall translations by $y\cdot c=0$ give commuting unitaries $U_y$ commuting with $T_c$. Indeed symmetry uses reflection through zero, positivity uses the mirror halfway along $c$, and the squared norms of successive translates are bounded by the ordinary $L^2$ norm squared and log convex by Cauchy–Schwarz. This proves contractivity even before taking the quotient. The joint spectral theorem applies. Denote a spectral value by $q_c=e^{-E_c}$, allowing zero for infinite energy, and a wall character by $e^{ip(y)}$. Use the convention that positive shifts on functions move their support in the positive direction.

## 2. Two choices of coordinates

Write $t$ for a positive axial step and $x$ for a perpendicular positive axial step. The following table gives two applications of one identity. The active clock on the left is $c$, and $u$ is a direction in its wall. On the right the clock is $d$ and the wall direction is $w$. The equations $c+u=h d$ and $c-u=w$ define the conversion.

| $c$ | $u$ | $d$ | $h$ | $w$ |
|---|---|---|---|---|
| $t$ | $x$ | $t+x$ | 1 | $t-x$ |
| $t+x$ | $t-x$ | $t$ | 2 | $2x$ |

All translations $y$ on the spectator axes perpendicular to both $t$ and $x$ remain wall translations in both clocks. Define
$$
                      z=q_c e^{ip(u)} .
$$
Fix any bounded local positive-side mark $F$ in clock $c$. For a large fixed integer $L$ let $\mu$ be the positive joint spectral measure on $F$ multiplied by $q_c^L$, pushed onto $z$ and the spectator angles. For integers $m,n\ge0$,
$$
 \begin{aligned}
  \int z^m\bar z^{\,n} e^{ip(y)}\,d\mu
   &=\mathbb E\!\left[\overline{\theta_c F}\,
             \tau_{Lc+m(c+u)+n(c-u)+y}F\right]\\
   &=\int (q_d^h)^m e^{in p'(w)} e^{ip'(y)}\,d\sigma .            \tag{1}
 \end{aligned}
$$
Here $\sigma$ is a **single finite mixed spectral measure in the other clock**, independent of $m,n,y$. Its support is contained in the joint spectrum there. It can be complex.

To verify the second equality take $K$ large enough that $\tau_{-Kd}\theta_c F$ lies on the negative side of the $d$ mirror. Take $L$ sufficiently large that $\tau_{Lc-Kd}F$ is on its positive side, possible since $c\cdot d>0$. Simultaneously translate both marks by $-Kd$. In the $d$ Hilbert space the left vector is $\theta_d\tau_{-Kd}\theta_c F$ and the right vector is $\tau_{Lc-Kd}F$. Insert $T_d^{hm}U_w^n U_y$ between them. The remaining shifts are exactly those of (1), since $w,y$ are perpendicular to $d$. This proves (1) with the mixed measure of these two fixed vectors. The integers $K,L$ need not work for all $F$ at once. The factor $q_c^L$ preserves all null sets on the finite-energy part of the original measure. In particular no uniform lower bound on this damping factor or on the size of a matrix element is needed.

## 3. The transfer of a lower bound

Suppose in clock $d$ that, at spectator momenta in a Borel set $B$, the spectral projection of $E_d<a$ vanishes for some $a\ge0$. Then in clock $c$ at those same spectator momenta,
$$
           \boxed{\displaystyle
          \sinh^2(E_c/2)\ \ge\ \sin^2(p(u)/2)+2\sinh^2(h a/4).}     \tag{2}
$$
Indeed localize (1) to $B$ by [the spectator argument](WILSON_SLIT_MOMENT.md#5-a-localized-version) and apply (3) there with $r=e^{-h a}$. The absence of weight on the forbidden set holds on every bounded local $F$, so by density and boundedness of spectral projections it holds on the whole reflected space. The same reasoning applies for a continuous nonnegative lower bound depending on spectator angles by taking all its rational lower cuts. One may use essential spectral bounds throughout.

In particular taking $a=0$ gives the one-component dispersion inequality with coefficient one. For an ordinary time axis, the only possible wall character at zero energy is trivial. The second row applies to the actual diagonal clock with step $t+x$. The factor two and the use of the wall step $2x$ in that row are both necessary. We never infer the momentum of an ordinary lattice translation from that of its square.

## 4. Removing the invariant sector

Let $\mathcal I$ denote the full translation-invariant subspace of ordinary $L^2$. For any of the clocks the invariant subspace under the single translation $\tau_c$ already equals $\mathcal I$. We give details since a lower bound on **positive** energy will be used in (2).

Let $P_c$ be the ordinary mean ergodic projection for $\tau_c$. Reflection $\theta_c$ preserves its range and acts there as identity. Indeed approximate a vector in the range by local functions and translate these arbitrarily far along $c$ to put them in the positive side without changing the approximation error. Thus the unitary involution is nonnegative on this range by reflection positivity, and so equals identity. In particular the zero-energy projection in the reflected space satisfies, for local marks and all wall translations,
$$
  \langle F,\mathbf1_{\{T_c=1\}} U_y G\rangle_c
        =\langle P_c F,\tau_y P_c G\rangle_{L^2}.                   \tag{3}
$$
This follows by averaging positive powers of $T_c$ and using $\theta_c P_c=P_c$ in the ordinary space. For axial $c$, (2) at $a=0$ forces every wall shift to act trivially on the left. On the right the projections of positive-side local marks are dense in the ordinary invariant range by the same translation argument. It follows that $P_c$ projects onto $\mathcal I$.

For a diagonal $c=t+x$, (2) first gives invariance under $t-x$. Thus a $\tau_c$-invariant ordinary vector is invariant under $2t$. Invariance under $2t$ implies invariance under $t$. Indeed ordinary $\tau_t$ has no eigenvalue $-1$, since for all bounded local $F,G$ the matrix elements $\langle F,\tau_t^m G\rangle_{L^2}$ have limits as $m\to\infty$ by moving the two supports to opposite sides with fixed offsets and using powers of the positive contraction $T_t$. This extends by density to all $L^2$ vectors. Apply this to the two-periodic vector, or split it into its even and odd parts. This proves the claim for the diagonal too.

Put $P_{\mathcal I}$ for the common projection. For an invariant vector viewed from either side, the reflected norm is its ordinary norm. Thus it embeds isometrically in each reflected space by the translated local approximants. For local $F$ its orthogonal projection onto that image is $P_{\mathcal I}F$, by the inner product with invariant vectors. Formula (3) identifies the image with the whole zero-energy subspace. All the reflections in use act trivially there.

Consequently the same (1) holds on the two **complements** of the invariant subspaces. Replace $F$ by $F-P_{\mathcal I}F$ on the left and do the same for the two vectors on the right. The removed terms on both sides equal $\|P_{\mathcal I}F\|^2$ since the shifts and reflections fix invariant vectors. The remaining vectors are dense on the left as $F$ varies. Formula (2) therefore applies to positive energy alone, even in a nonergodic state.

