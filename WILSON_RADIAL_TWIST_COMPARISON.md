# Signed Wilson weights on the two time arcs

29 December 2026 (New York) · Proof for review · [Odd energy](WILSON_ODD_RADIAL_ENERGY.md) · [Returning sources](WILSON_RETURNING_SOURCES.md) · [Static twists](WILSON_MATCHING_TWISTS.md)

## 1. Coefficients

On the $x,t,y,z$ torus use a uniform reference $b\le1.07$, $b>0$. Read along $x$. Let every plaquette containing direction $x$ have an arbitrary real coefficient of absolute value at most $b$. On $yz$ plaquettes allow arbitrary real coefficients of absolute value at most $b$ independent of $x$. On $ty,tz$ keep $b$. Let $\mathcal Z(g)$ be this partition and $\mathcal Z_+$ the ordinary all-$b$ partition.

The coefficient patterns include magnetic signs on an arc in $t$. For the spatial magnetic background take the usual representatives, where a twist through $i,j\in\{x,y,z\}$ changes sign on all $ij$ plaquettes based at two fixed values of $i,j$. At the two slices where the ordinary and twisted arcs meet, average their spatial coefficients. Then every $yz$ coefficient is independent of $x$. Arbitrary further weakening of $x$ faces, including dependence on the position on the $x$ circle, is allowed.

## 2. A comparison with the all-positive reference

Write $g_p$ for the coefficients. Then
$$
      \frac{\mathcal Z(g)}{\mathcal Z_+}
       \le \prod_{p\ni x\ \mathrm{direction}} \frac{z(|g_p|)}{z(b)}.  \tag{1}
$$
The product uses each face with one axis along $x$ once. The comparison keeps the full price for weakening such faces.

In the $x$ reading let $M$ be the spatial half weight. It is constant in that clock and can include the $yz$ signs. The normalized convolution for a signed $x$ step is self-adjoint and commutes with the spatial gauge projection $P$. On any link the multiplier at $-g$, $g>0$, is $(-1)^j$ times the multiplier at $g$ in degree $j$. This follows by changing integration variable by the center. The nonnegative multipliers for $|g|\le b$ are ordered as in [the path estimate](WILSON_RADIAL_WALK.md#3-the-partition-ratio-for-diminished-temporal-faces).

In detail let $K_b$ be the product of normalized reference convolutions. Write $K_i=K_b^{1/2} C_i K_b^{1/2}$ for a possibly signed step, with $C_i$ a self-adjoint diagonal contraction commuting with $P$. Set $A=K_b^{1/2} P M$. In Schatten norms, for $L=L_x$,
$$
 \|M K_i P M\|_L=\|A^* C_i A\|_L
          \le\|A\|_{2L}^2=\|A^*A\|_L .
$$
Trace Hölder on the whole circle bounds the normalized trace by $\operatorname{Tr}(A^*A)^L$. Restoring the scalar sphere factors replaces the original integral by the one with all $x$ couplings equal to $b$, times the product in (1). Now only $yz$ coefficients can differ from $b$. Read in direction $y$ and repeat the same comparison. Its spatial half weights are the ordinary ones, and the additional scalar ratios are at most one. This proves (1). In particular it was unnecessary to assert monotonicity of the partition under general changes of signs.

## 3. The cost of integrating marked links

Equation (2) of [the pair calculation](WILSON_PAIR_TILT.md#1-two-uniform-integral-bounds) already allows any strength in $[0,b]$ on the shared face. A sign can be included in the orthogonal map there. All the external field bounds use absolute values. The pressure comparison also holds with arbitrary fixed signs. We spell out the extension because the larger coefficients used for that comparison need not have the pattern of §1.

Write each exponent as $r_p\,\tau(\epsilon_p U_p)$, with $0\le r_p\le A$ and $\epsilon_p=\pm1$ independent. Use the upper bound on $\mathbb E\,\tau(\epsilon_p U_p)$, the derivative with respect to $r_p$. In the equal-cap [field update](WILSON_BESSEL_FIELD_SCORE.md#2-an-upper-bound-that-uses-the-mean-strength-of-a-field), increase the target magnitude alone to the cap at fixed sign using the variance identity. On deletion the same four links are independent given the exterior. The normalized degree-$j$ character of the signed target differs by $\epsilon_p^j$, and the upper bound by a product of four operator norms holds unchanged. The signed staples on a link still have field length at most the sum of magnitudes. Its mean incident exponent is exactly the sum of adjacent magnitudes times their signed means. This proves the same first update.

In [the detour improvement](WILSON_ACTIVE_DETOURS.md#2-the-variance-that-survives-the-deletion) replace each link transport on an active detour by its signed orthogonal map. The conditional variance lower bound uses squares of the magnitudes, and the cap deficit is computed from those same magnitudes. The product estimate for the four three-link means still upper bounds the signed target. All numerical iterations used in [the pair calculation](WILSON_PAIR_TILT.md#3-paying-for-the-larger-fields) therefore apply, uniformly in the signs.

In (2) of [the restart calculation](WILSON_RETURNING_SOURCES.md#2-the-differentiated-identity) use absolute step coefficients. This preserves the powers of the draws. On an $x$ face the final magnitude is at most $b r_u r_v$ for the move draws at its endpoints, as contraction draws can only reduce it. The boosted fields are paid relative to this signed, weakened law before applying (1). Thus the same six values of $c$ and all the walk estimates apply to the signed version of the argument.

