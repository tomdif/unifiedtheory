# Spectral consequences of the Wilson force identity

29 December 2026 · Proof for review · [Conditional identity](WILSON_CHARGED_FORCE_IDENTITY.md) · [Quaternion bound](WILSON_GLN_QUATERNIONS.md) · [Checks](scripts/wilson_charged_force_checks.py) · [Record](data/wilson_charged_force_checks.json)

## 1. Interacting transfers and the adjoint sector

Use the lattice of the [column calculation](WILSON_CHARGED_FORCE_IDENTITY.md) with $N$ spatial links. On the full product Haar space of a spatial cut set
$$
 K=\bigotimes_{e=1}^N K_b,\quad K_b(x,y)=e^{b x\cdot y},
 \quad M=e^{b A/2},\quad T=M K M,\quad S=K^{1/2} M^2 K^{1/2}.
$$
Here $A$ is the spatial half trace sum and $M$ acts by multiplication. $T$ is the transfer in temporal gauge. Write $P$ for averaging all spatial vertex gauges. Then $P$ commutes with all these operators and the ordinary partition at period $n$ is $\operatorname{Tr} P T^n$. $T$ is positive definite by expansion of the exponential and polynomial density. Its strictly positive kernel gives a simple largest eigenvalue $\rho>0$ with strictly positive normalized eigenfunction $\psi_0$, invariant by uniqueness.

Take a three-vector field $h(X)$ transforming under gauges at a vertex $v$ by the adjoint representation and invariant at the other vertices. Then
$$
                 |T h|(X)\le \alpha \, T |h|(X),
                 \qquad \alpha=\frac{12b}{12b+7}.                 \tag{1}
$$
In the integration over $Y$ insert the Haar average of a gauge rotation at $v$ of $Y$. The six kinetic factors at $v$ give an exponential tilt on that rotation with concentration at most $6b$. $M$ is unchanged. The adjoint expectation is bounded by $\alpha$ by [the charge computation](WILSON_CHARGED_FORCE_IDENTITY.md#2-the-charge-estimate). Taking the absolute value after that integration proves (1). In particular the operator norm on this equivariant vector space is at most $\alpha\rho$. The same bound holds for the scalar components by spectral decomposition, since a projection of $T$ applied componentwise preserves equivariance. The statement about scalar components refers to restriction to the closed span of all such components.

## 2. An exact sum rule at each physical eigenvalue

Use a real orthonormal eigenbasis $\psi_i$ of $T$ with $\lambda_i>0$, chosen to respect $P$. Put $\phi_i=K^{1/2}M\psi_i/\sqrt{\lambda_i}$. The $\phi_i$ form an orthonormal eigenbasis of $S$, by the dense range and injectivity of $K^{1/2}M$. All these functions are smooth. For $K^{1/2}$ this follows for example from factorial decay of the one-link multipliers by the power expansion, and polynomial growth of the harmonic multiplicities and derivatives.

Fix $i$ invariant. Take a single $e$ with left derivatives $D=(D_a)_{a=1}^3$, $B=(b/2)D A$ and $a_e$ the mean of the four incident spatial half traces. In the following $r$ ranges over the **full** basis. Put
$$
 d_r=\langle\psi_r,D\psi_i\rangle,\quad c_r=\langle\psi_r,B\psi_i\rangle,
 \quad u_r=\langle\phi_r,D\phi_i\rangle,\qquad x_r=\lambda_r/\lambda_i .
$$
The commutation of $D$ with $K$ gives $[D,T]=BT+TB$. Differentiating $K^{1/2}M\psi_i$ as well gives
$$
          c_r=\frac{1-x_r}{1+x_r}d_r,\quad
          u_r=\frac{2\sqrt{x_r}}{1+x_r} d_r,\quad
          |d_r|^2=|c_r|^2+|u_r|^2 .                             \tag{2}
$$
Both $D\psi_i$ and $B\psi_i$ transform as adjoint vectors at the tail of $e$. This follows by differentiating gauge invariance before and after left multiplication at $e$. Their nonzero coefficients require $\lambda_r\le\alpha\rho$.

Haar integration by parts and $D\cdot B=-6b a_e$ now imply
$$
 3b\langle\psi_i,a_e\psi_i\rangle
     =\langle D\psi_i,B\psi_i\rangle
     =\sum_r \frac{1-x_r}{1+x_r}|d_r|^2 .                         \tag{3}
$$
No nondegeneracy at $\lambda_i$ is required. When $\tau=\lambda_i/\rho>\alpha$, put $\eta=\alpha/\tau<1$. On this band the right side is nonnegative and equals
$$
 \sum_{s\ge0}(2-{\bf1}_{s=0})
       \langle B\psi_i,(T/\lambda_i)^s B\psi_i\rangle.             \tag{4}
$$
The relative loss on stopping at $s=k$ is at most $2\eta^{k+1}/(1+\eta)$, by summing the geometric series for each $r$. The bound also holds if the total vanishes. In the same band,
$$
 \|D\phi_i\|^2
     = 4\sum_{s\ge1}s\langle B\psi_i,(T/\lambda_i)^s B\psi_i\rangle,
 \quad
 D\phi_i=\frac{2}{\sqrt{\lambda_i}}K^{1/2}M
          \sum_{s\ge0}(T/\lambda_i)^s B\psi_i .                   \tag{5}
$$
The vector identity follows by pairing with $\phi_r$ and using (2). The scalar formula uses $x/(1-x)^2=\sum_{s\ge1}s x^s$. In particular the temporal Casimir samples a different moment of precisely the same positive measure.

## 3. Bounds independent of the spatial volume

Let $L_e=-\Delta_e$ denote the one-link round Casimir. The operator
$$
                    3b T-M L_e K M
$$
has nonnegative kernel. After division by the kernel of $T$ it is $3b(1-y)+b^2(1-y^2)$ where $y$ is the one-link inner product. It is bounded above by $3b T$ in quadratic form because $L_e K$ is positive. Testing on the absolute value of a vector therefore bounds the absolute quadratic form by $3b\rho$ times its squared norm. In particular
$$
       \|D\phi_i\|^2=\lambda_i^{-1}\langle\psi_i,M L_e K M\psi_i\rangle
               \le 3b(1+\tau^{-1}) .                             \tag{6}
$$
For the band $\tau>\alpha$, (3)–(4) give $\|B\psi_i\|^2\le3b$. Thus $\|D\psi_i\|^2\le3b(2+\tau^{-1})$ by (2). At the vacuum the right side of (6) can be reduced to $3b$, since the kernel in its proof has nonnegative pairing against $\psi_0$.

## 4. The kinetic score as a positive mixture

Let $w_l(b)>0$ be the eigenvalue of $K_b$ at degree $l$ and $m_l=\partial_b\log w_l(b)$. These are the unnormalized [quaternion coefficients](WILSON_GLN_QUATERNIONS.md#2-the-wilson-operator). On the degree-$l$ subspace,
$$
 m_l-m_0=l(l+2)q_l,\qquad
 q_l=\frac{\int_0^b t\,w_0(t)w_l(t)\,dt}{b^3w_0(b)w_l(b)}>0.      \tag{7}
$$
This is (5) of the [column calculation](WILSON_CHARGED_FORCE_IDENTITY.md#3-a-bounded-radial-inverse) on harmonics. Since $w_l/w_0$ is nondecreasing by (7), $q_l\le q_0$. For $b\ge1$ one has
$$
       \frac1{b(l+2b+2)}\le q_l\le q_0
                     =\frac{1}{2b^2}+O(b^{-3}).                  \tag{8}
$$
For the lower bound use $m_l(t)\le l/t+1$ from the [integral formula](WILSON_ROTATION_MOMENTS.md#1-the-operator) and $m_0(t)\le1$. The integrand ratio is then at least $(t/b)^l e^{-2(b-t)}\ge(t/b)^{l+2b}$. For the upper bound, the interval $t\le b/2$ in $q_0$ costs at most $O(e^{-b}/b)$ by monotonicity of $w_0$ and the estimate immediately before (6) in the column calculation. On $t\ge b/2$ put $s=b-t$. The integrand including the prefactor is bounded by $b^{-2}e^{-2s}(1-s/b)^{-2}$ and integrating gives the result, including the matching lower bound from $l=0$.

Write $q(L_e)$ for the multiplier $q_l$ at degree $l$. The logarithmic derivative in the state $i$ satisfies the exact identity
$$
 \begin{aligned}
 \mu_i&:=\lambda_i^{-1}\langle\psi_i,T'\psi_i\rangle\\
      &=N m_0+\sum_{e}
      \left(\langle\psi_i,a_e\psi_i\rangle+
                  \langle D_e\phi_i,q(L_e)D_e\phi_i\rangle\right).
 \end{aligned}                                                       \tag{9}
$$
Here $T'$ differentiates all spatial and temporal coefficients together. The two derivatives of $M$ give $A$, and $\sum_e a_e=A$. For $K'$ use (7) and commutation with the Casimir. In a multiple eigenspace the diagonal may be taken in any orthonormal basis, or one diagonalizing the compression of $T'$. This avoids differentiating eigenvectors.

For $\tau>\alpha$ both terms at each link in (9) are nonnegative, and the kinetic correction is bounded by $3b q_0(1+\tau^{-1})$. Equations (4)–(5) express both terms using forces propagated only through the adjoint sector. For example truncating the vector series in (5) changes the vector by at most $\eta^{k+1}\|D\phi_i\|$, since each coefficient is multiplied by $1-x_r^{k+1}$. Thus the additive error in the kinetic term is at most $2\eta^{k+1} q_0\|D\phi_i\|^2$. This uses operator norm, with no commutation of $q(L_e)$ with the interacting transfer assumed.

## 5. A volume-independent estimate for a projected gradient

Normalize the transfer by the vacuum to form the Markov kernel
$$
 \mathcal P(X,dY)=\frac{T(X,Y)\psi_0(Y)}{\rho\psi_0(X)}\,dY,
       \qquad \pi(dX)=\psi_0(X)^2\,dX .
$$
For smooth real $f$ the following holds with the gradient over **all** spatial links. Act on each component separately with $\mathcal P$. Then
$$
 \boxed{\quad
 \|\mathcal P\nabla f\|_{L^2(\pi)}^2\le
         18b\,\big(\|f\|^2_{L^2(\pi)}-\|\mathcal P f\|^2_{L^2(\pi)}\big) .
 \quad}                                                           \tag{10}
$$
Indeed the conditional log density of $Y$ given $X$ has Hessian bounded below by $-18b I$. To check this, each face second derivative along the product geodesic generated by $(v_e)$ has absolute value at most $(\sum_{e\in f}|v_e|)^2\le4\sum_{e\in f}|v_e|^2$, by the unit quaternion product rule. Thus $\log M$ costs $8b$ and $\log K(X,\cdot)$ costs $b$. By the eigenvalue equation $\log\psi_0$ is $\log M$ plus the log of an integral of kinetic factors with positive fixed weights, up to a constant. Its lower Hessian bound costs $9b$ because the additional covariance is positive. Adding gives $18b$.

For a fixed generator vector $v$ of norm one, possibly depending on $X$, integration by parts in $Y$ gives the second moment of the conditional log derivative as minus its mean second derivative, at most $18b$. That score has zero mean. Pair with $f$ minus its conditional mean, take the supremum over the unit generator vector and integrate in $X$. Invariance of $\pi$ gives (10). In particular for $f=\psi_i/\psi_0$ the right side is $18b(1-\tau^2)$.

There is a distinction between $\mathcal P\nabla f$ and $\nabla\mathcal P f$ here. The former involves the derivative at the **integrated** endpoint. Even on the adjoint sector there is no general positive lower bound for the eigenvalues of the compact operator used to average this derivative. Likewise positivity of the two corrections in (9) does not order them relative to their vacuum values. Neither calculation supplies a positive neutral gap in the refining limit.
