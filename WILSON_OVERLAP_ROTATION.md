# Oscillation and first differences of overlapping Coulomb transformations

29 December 2026 · Deterministic proof for review · [Primitive calculation](WILSON_PRIMITIVE_GAUGE.md) · [Joining the frames](WILSON_COARSE_FRAMES.md)

## 1. The estimate

Take two rectangular open subboxes of a larger open grid whose intersection $I$ is a rectangle of sides comparable to $s\ge2$. The original two boxes may have very different sizes. Let $u,u'$ be **unscaled** Coulomb logs in the two gauges. In their respective boxes suppose
$$
   u=d^*\Theta,\quad u'=d^*\Theta',\quad
   \max(\|u\|_\infty,\|u'\|_\infty,\|\Theta\|_\infty,\|\Theta'\|_\infty)
              \le t,\qquad t\lambda\le c,\qquad \lambda=\log(2s)   \tag{1}
$$
with $c$ sufficiently small. The transition $h_y\in SU(2)$ on $I$ satisfies $h_y e^{u_e}=e^{u'_e}h_z$ on $e=yz$.

Call a wall of $I$ artificial if either of the two boxes extends through it. Let $\rho(e)$ be one plus distance to the nearest such wall, capped at $s$, using $\rho=s$ if there is none. Then
$$
 \boxed{\displaystyle
      \sup_e \rho(e)|D h_e|\le C t,\qquad
               \operatorname{osc}_I h\le C\lambda t.}             \tag{2}
$$
Oscillation uses quaternion chord length. In particular $|D h_e|\le C t/s$ on subregions with fixed fractional margins at artificial walls. A wall belonging to both boxes needs no margin. Constants depend on the aspect bounds. The hypothesis for (2) involves no product of $s$ with $t$.

## 2. Boundary kernels on the intersection

Use $J_I$ for the mean-zero inverse gradient in $I$. By the [reflected kernel proof](WILSON_COULOMB_PATCH_MOMENTS.md#2-open-grid-operators), also on rectangles of bounded aspect ratio, its entries are at most $C K_3$ and those of $D J_I$ at most $C K_4$. Write $B_0$ for a fixed thickness layer along the artificial walls. The required absolute estimates are
$$
 \begin{array}{ll}
 \displaystyle\sum_{l\in B_0}K_4(e,l)\le C/\rho(e),&
 \displaystyle\sum_{l\in B_0}K_3(y,l)\le C\lambda,\\[2mm]
 \displaystyle\sum_l K_4(e,l)/\rho(l)\le C\lambda/\rho(e),&
 \displaystyle\sum_l K_3(y,l)/\rho(l)\le C\lambda^2 .
 \end{array}                                                        \tag{3}
$$
The first line uses at most $C r^3$ points per radius-$r$ ball on each boundary layer, with distances at least a constant times $\rho(e)$ for the first sum when $\rho(e)$ is large. For the second line a box of radius $r$ has $\sum 1/\rho(l)\le C\lambda r^3$ by summing on the layers and including the capped region. Use this on dyadic annuli for the last estimate. In the third estimate first sum to distance $\rho(e)/2$ using comparable $\rho$ and the logarithmic row sum of $K_4$. In the more distant shells use $C\lambda r^3$ and sum $C\lambda/r$ over dyadic $r\gtrsim \rho(e)$.

## 3. Proof

By [the primitive proof (2)](WILSON_PRIMITIVE_GAUGE.md#2-uniqueness-without-diameter-times-the-link-norm),
$$
       D h_e=h_y u_e-u'_e h_y+E_e,\qquad |E_e|\le C t |D h_e|.
$$
Each of $u,u'$ restricted to $I$ is the adjoint curl of the restricted primitive plus terms in $B_0$ of magnitude $C t$. Those terms are precisely the missing face incidences. Faces missing through a wall of both boxes leave no such terms. Apply the [open product rule (1)](WILSON_PRIMITIVE_GAUGE.md#1-a-product-rule-on-an-open-cube) to the two principal terms with multipliers $h_y$ on their respective sides. Thus
$$
          D h=d_I^*\Xi+R+b_0,\qquad
 |R_e|\le C t\sum_{|l-e|\le C}|D h_l|,\qquad
 |(b_0)_e|\le C t\,{\bf1}_{B_0}(e).
$$
Only bounded shifts and bounded incidence occur. Since $J_I d_I^*=0$ exactly and $D J_I D h=D h$, the two $K_4$ estimates in (3) imply for $M=\sup_e\rho(e)|D h_e|$
$$
                              M\le C t+C t\lambda M .
$$
Bounded shifts change $\rho$ by at most a constant factor. Absorption proves the first assertion. Apply $J_I$ instead of $D J_I$ and use the two $K_3$ estimates to conclude
$$
    \sup_y|h_y-\bar h|\le C t\lambda+C t^2\lambda^2\le C' t\lambda,
$$
which gives the second assertion. This proof estimates transitions in each overlap before choosing any of the constant rotations on a covering.

