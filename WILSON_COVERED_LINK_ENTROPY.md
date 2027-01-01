# Poincaré and entropy bounds for the full Wilson measure from a six-staple cover

26 December 2026 (New York) · Proof for review · [Joint staple curvature](WILSON_STAPLE_CURVATURE.md) · [Single-link spectral gap, MH3G](mass_gap_swarm_20261221/route_c_crossover/MECHANISM_HUNT3G_DYNAMIC_H2_SLAB_AND_2STEP_EXTERIOR.md)

## 1. Results

Keep the original isotropic four-dimensional $SU(2)$ Wilson measure $\mu$ on every even rectangular torus with lengths at least four. Write $D(f)=\int|\nabla f|^2d\mu$ for the **full** product of unit-sphere metrics. For $0\le b<\sqrt{450/4804}$ put
$$
     K=2-\frac{4804}{225}b^2,\qquad
     L(c)=\frac1{4c}+\frac1{4K}\left(\sqrt3+b\sqrt{21/c}\right)^2 .
$$
Then
$$
 \boxed{\displaystyle
    \operatorname{Var}_\mu(f)\le L(3)D(f),\qquad
    \operatorname{Ent}_\mu(f^2)\le 2L(2-6b)D(f).}                   \tag{1}
$$
These bounds use neither gauge restriction of the readings nor truncation of the field values. Below we give a corresponding exponential covariance estimate in lattice units. This is a route using configuration-space functional inequalities. It does not reach the larger coupling intervals obtained separately by direct transfer analysis.

## 2. One cover and two gradient estimates

Fix a cover as in the first link. Denote the surviving variables by $X$ and the omitted variables by $Y$. The marginal of $X$ satisfies both inequalities with inverse constant $1/K$. Given $X$, the conditional law of $Y$ is a product. Each factor has density proportional to $\exp(b\,U\cdot H_e)$ on $S^3$ by orienting the staple sum consistently. Write $r=b|H_e|\le6b$. This product satisfies the logarithmic Sobolev inequality with constant $2/(2-6b)$ by the pointwise Bakry–Émery estimate, since the Hessian of the linear potential with negative sign is $r\cos\theta$ times the metric.

For the variance we use the one-factor Poincaré constant $1/3$ for every tilt from Route C. To recall the proof, in polar angle $\theta$ from the tilt, spherical harmonic degree $l$ in the two-sphere directions gives the positive-sign operator
$$
 L_l=-\partial_\theta^2-(2\cot\theta-r\sin\theta)\partial_\theta
                         +l(l+1)/\sin^2\theta .
$$
For $l\ge1$, use $L_l\ge L_1$ and test with $\phi=\sin\theta\, e^{-(r/5)\cos\theta}$. Then $L_1\phi/\phi=3+4r^2\sin^2\theta/25$. For a nonconstant radial eigenfunction its derivative solves the eigenvalue equation for $L_1+r\cos\theta$. Use instead $\phi=\sin\theta\,e^{-(2r/5)\cos\theta}$ to obtain $3+6r^2\sin^2\theta/25$. In both cases writing the test as $\phi$ times a quotient and integrating by parts leaves a nonnegative derivative square. Boundary terms vanish since the angular functions or the radial derivative vanish at the poles and the measure has factor $\sin^2\theta$. Tensorizing the variance inequality gives $1/3$ for the conditional law.

For a fixed $X$ and a unit velocity $\xi$ on its links let $S_\xi$ be the derivative of the conditional log density. We have the uniform bound
$$
         \log\mathbb E_{Y|X}\exp(t S_\xi)\le \frac{21 b^2}2\,t^2
                                  \qquad(t\in\mathbb R).             \tag{2}
$$
In fact $S_\xi=b\sum_e (U_e-\mathbb E_{Y|X}U_e)\cdot dH_e[\xi]$. The Hessian in the four external-field components of $\log Z_1(|h|)$ is at most $I_4/4$ everywhere by the series argument in the first link. Subtracting the first derivative therefore bounds the conditional log moment by $b^2t^2\sum_e|dH_e[\xi]|^2/8$. For the sum, use $|dH_e|^2\le6\sum_j|x_j+y_j+z_j|^2$ in the notation of that link. Sum using its corner inequality (6), with $A=B=\eta=6$ in (4). This costs $8\cdot6+2\cdot6+4\cdot6=84$ per unit norm squared. This proves (2), including a conditional variance bound of $21b^2$.

Write $E_X$ and $E_Y$ for the two parts of $D(f)$. For the conditional mean $h(X)=\mathbb E_{Y|X}f$, differentiation in direction $\xi$ gives
$$
       d h[\xi]=\mathbb E_{Y|X} d_Xf[\xi]+\mathbb E_{Y|X}f S_\xi.
$$
The second term is bounded by $\sqrt{21}b\sqrt{\operatorname{Var}_{Y|X}(f)}$ by (2). Take the supremum over the unit directions and use the triangle inequality in the marginal $L^2$. This proves
$$
      \|\nabla h\|_2\le\sqrt{E_X}+b\sqrt{21/3}\sqrt{E_Y}.             \tag{3}
$$

For $h_2=(\mathbb E_{Y|X} f^2)^{1/2}$ the first derivative term is bounded by $(\mathbb E_{Y|X}|d_X f|^2)^{1/2}$. The second term is $(2h_2)^{-1}\mathbb E_{Y|X}f^2 S_\xi$. Relative entropy against the product conditional, applied to density $f^2/h_2^2$ and to $t S_\xi$ with either sign, gives by (2)
$$
   |\mathbb E_{Y|X}f^2 S_\xi|\le
            h_2\sqrt{42 b^2 \operatorname{Ent}_{Y|X}(f^2)}.
$$
This follows by minimizing the sum of the entropy divided by $|t|$ and the moment bound divided by $|t|$. Use the conditional logarithmic Sobolev inequality and integrate to obtain
$$
         \|\nabla h_2\|_2\le\sqrt{E_X}
                    + b\sqrt{21/(2-6b)}\sqrt{E_Y}.                  \tag{4}
$$
One may use $f^2+\epsilon$ throughout to avoid division by zero and then pass to the limit.

## 3. Returning to the full measure

By the conditional variance identity and (3), or by the entropy chain rule and (4), the desired left side (variance, or entropy divided by two) is at most
$$
          E_Y/c+ K^{-1}
                       \big(\sqrt{E_X}+ b\sqrt{21/c}\sqrt{E_Y}\big)^2
$$
with the respective $c$. Average over all translations of the canonical cover. For each axis the two omitted lines in the period-two cell occupy four of sixteen positions. Each fixed directed positive link has probability $1/4$ of being omitted. Hence the averages of $E_X,E_Y$ are $3D(f)/4,D(f)/4$. Apply Cauchy–Schwarz to the average cross term. This gives (1).

## 4. A physical-time consequence

For completeness this configuration-space calculation gives a strictly positive common exponential rate for the ordinary local covariances in these even volumes. Put $\Lambda=1/L(3)$. For a time separation use the circle distance $d$ between **link midpoints** of the two time supports in lattice units. For any $\alpha>0$ set
$$
  B_\alpha=24b-2+
       b[2(\cosh\alpha-1)+4(\cosh(\alpha/2)-1)],\quad
  W_\alpha=\max(1,B_\alpha),\quad
  m_\alpha=\frac{\alpha\Lambda}{W_\alpha+\Lambda}.
$$
Then for smooth local functions
$$
  |\operatorname{Cov}_\mu(f,g)|
       \le (1/W_\alpha+1/\Lambda)\sqrt{D(f)D(g)}\,e^{-m_\alpha d}.    \tag{5}
$$
Here the exponent is only a convenient lower estimate.

Let $P_s$ denote the reversible heat flow of the **original** measure in auxiliary time $s$. The variance bound in (1) and self-adjointness give $D(P_sg)^{1/2}\le e^{-s\Lambda}D(g)^{1/2}$ by spectral expansion. For a second estimate, weight each link component of $dP_sg$ by $e^{\alpha \rho_e}$, where $\rho_e$ is the circle distance of the midpoint of link $e$ from the time support of $g$. The differentiated flow is the rough drift Laplacian on one-forms minus the Ricci term, plus the Hessian of the Wilson log density. The constant component weights commute with the rough drift Laplacian on the product manifold. That part is nonpositive in the squared-norm derivative after integration by parts. The symmetric part of the conjugated Hessian has each off-diagonal block multiplied by $\cosh(\alpha(\rho_e-\rho_{e'}))$, by self-adjointness before weighting.

For the unweighted Hessian use the crude norm $24b$. Each of the six incident plaquettes contributes at most $b$ to the diagonal block and at most $b$ per remaining edge block, by differentiating a product of unit quaternions along unit velocities. The operator norm is controlled by the maximum row sum of block norms since it is symmetric. For the **extra** cost, a spatial link has two opposite spatial neighbors at time distance one and four temporal neighbors at distance $1/2$. A temporal link has twelve spatial neighbors at distance $1/2$. Its cost is no larger because $2(\cosh\alpha-1)\ge8(\cosh(\alpha/2)-1)$. The Ricci contribution is $-2$. This proves that the weighted derivative norm grows by at most $e^{B_\alpha s}$.

Finally integrate $\langle df,dP_sg\rangle$ over $s\ge0$ to recover the covariance. The integrand divided by $\sqrt{D(f)D(g)}$ is bounded in absolute value by
$$
                 \min(e^{-\Lambda s},e^{W_\alpha s-\alpha d}).
$$
Split at $s=\alpha d/(W_\alpha+\Lambda)$ to obtain (5). These estimates use ordinary time distances only for the localization weight.

On an infinite-volume limit of even tori the bound passes to each fixed bounded smooth cylinder because the local gradient norms have bounds independent of the volume. For the ordinary positive transfer reconstruction take a cylinder in positive time and its centered reflected copy translated apart. The time separation differs from the translation by at most a fixed support constant. The spectral theorem for the resulting positive time contractions now excludes energies below $m_\alpha$ in the centered cylinder span. Density extends this to the centered local completion. This is a fixed-coupling statement in lattice units. In particular the hypothesis $b<\sqrt{450/4804}$ cannot be applied along a bare trajectory with $b\to\infty$.

