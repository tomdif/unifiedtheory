# Collective derivatives of the physical Wilson transfer

[Total gradient](WILSON_TOTAL_GRADIENT.md) · [One direction](WILSON_ROTATION_STABILITY.md) · [Physical transfer](WILSON_CUT_ROTATIONS.md)

A fixed number of orthogonal collective directions costs no factor of the volume, even if every direction moves all spatial links. More generally the cost of weighting the squared derivatives is controlled by the Hilbert–Schmidt norm of the weight matrix. For the **total** gradient this improves the coefficient on large cuts from order $b^{3/2}\sqrt n$ to order $b\sqrt n$ at the losses relevant to bounded physical energies. The remaining square root of the number of links and the absence of a collective lower bound matter for a gap proof.

## 1. The estimate

Use the [stationary physical Wilson transfer](WILSON_CUT_ROTATIONS.md#1-statement), with coefficient $b\ge1$, spatial periods at least three, $n$ spatial links, Perron-normalized temporal-gauge kernel $K$, Perron function $h$, $d\pi=h^2 dx$ and $P=h^{-1}Kh$. The full Haar operator has norm one. On gauge-invariant functions it gives the physical transfer. Fix a set of moving links, keep all other links as parameters, and use a product of left or right invariant orthonormal frames, one choice per moving link. In this note $D$ denotes the gradient in these frames on the moving subproduct. Let $A$ be a real positive semidefinite matrix on their tangent coefficients, measurable in the retained links only. Write
$$
 m=\operatorname*{ess\,sup}\|A\|_{\rm HS},\qquad
 r=\operatorname*{ess\,sup}\|A\|_{\rm op}.
$$
For $\|g\|_\pi=1$, $F=Pg$, $\Delta=1-\|F\|_\pi^2$, we prove with an absolute constant
$$
 \boxed{\displaystyle
     \int (DF)^* A DF\,d\pi
       \le C b\Delta\big(m+r\sqrt{1+\log(1/\Delta)}\big).}        \tag{1}
$$
The right side is zero at $\Delta=0$, when $g$ is constant. The star denotes complex conjugate transpose. In particular any rank-$k$ orthogonal projection gives $C b\Delta\sqrt{k+1+\log(1/\Delta)}$. Choosing the identity costs $k=3n$. No low-energy assumption is needed. For extremely tiny losses one can also take the minimum with [the original bound](WILSON_TOTAL_GRADIENT.md).

Let $G$ be the conditional mean of $\operatorname{Re}[(DF)(DF)^*]$ given the retained links. Taking $A=G/\|G\|_{\rm HS}$ where nonzero gives
$$
                  \mathbb E_\pi\|G\|_{\rm HS}
                    \le C b\Delta\sqrt{1+\log(1/\Delta)} .       \tag{2}
$$
Thus a matrix norm of the conditional mean is controlled independently of the total dimension. This does not bound the trace by the same quantity. A projection chosen using the derivatives at the **moving** links is outside (1).

## 2. Vector score tails

By scaling suppose $r=1$. Write $H=9b$, $U_y(x)=D_x\log K(x,y)$ and $P_x(dy)=K(x,y)h(y)dy/h(x)$. Independently sample $Y,Z$ from $P_x$ given $X=x\sim\pi$. At given endpoints the density of $X$ is proportional to $J(x)=K(x,y)K(x,z)$. On the moving product the Hessian of $\log K$ has operator norm at most $H$ by [the four-link calculation](WILSON_CUT_ROTATIONS.md#2-a-score-tail-weighted-by-the-physical-state). Each link gradient has norm at most $3b$, from one kinetic and four half spatial factors.

First take any orthogonal projection $Q$ depending only on retained links, with possibly varying rank $k=k(x)$. Put $u_y=Q U_y$. We claim
$$
 \begin{aligned}
  \left\| K(x,y)\exp\big(|u_y|^2/(32H)-k\big)\right\|_{2\to2}&\le1,\\
  \int J(x)\exp\big(|u_y+u_z|^2/(32H)-k\big)\,dx
       &\le\int J(x)\,dx .                                      \tag{3}
 \end{aligned}
$$
The first norm is that of the indicated integral kernel on Haar space. For a standard real Gaussian vector $Z_0$ in the moving frame set $v=Q Z_0/(4\sqrt H)$. For each fixed $Z_0$, shifting the moving links by the constant frame coefficients $v$ is Haar preserving even with the retained dependence. Call this map $R_v$. Use the Gaussian exponential moment and the lower Taylor inequality to bound the first kernel by
$$
   \mathbb E_{Z_0}\left[e^{-k+|Q Z_0|^2/32}K(R_v x,y)\right].
$$
When applied to $|f|$, square by Cauchy–Schwarz in the Gaussian. The mean square of the weight at each $x$ is $e^{-2k}(1-1/8)^{-k/2}\le1$. Each shifted operator has norm one. Integrating in $x$ proves the first line. For $J$ the Taylor cost doubles to $|Q Z_0|^2/16$. Change variables on the moving links, where $Q$ is fixed, and use $e^{-k}(1-1/8)^{-k/2}\le1$. This proves the second line, also conditionally on retained links.

For $s\ge1$ set $B(x)^2=2048H(k(x)+s)$. Denote the norm on the stationary space by $\|\cdot\|_\pi$. We need
$$
 \left\|\mathbb E_x\left[(g(Y)-F(x))\,e_x(u_Y)\right]\right\|_\pi^2
                       \le C H e^{-8s},                          \tag{4}
$$
for any measurable vector error satisfying $|e_x(u)|\le |u|1_{|u|>B(x)}$. This step prevents concentration of $g$ on rare cuts from invalidating truncation.

Indeed (3) implies for $j=1,2$ that the kernel
$K(x,y)|u_y|^j1_{|u_y|>B/2}$ has norm at most $C H^{j/2}e^{-8s}$. For $J$ the integral of $|u_y+u_z|^2$ on $|u_y+u_z|>B/2$ is at most $C H e^{-8s}\int J$. In both estimates use $t^j e^{-t^2/(64H)}\le C H^{j/2}$ and $B^2/(256H)=8(k+s)$. The kernel bound proves (4) for the part with $g(Y)$, after multiplying by $h(x)$.

For the other part write $\Phi=K(h|g|)$ and $T(x)=\mathbb E_x[|u_Y|^2 1_{|u_Y|>B}]$. By Jensen it suffices to bound $\int T\Phi^2 dx$. For each $y$ in $T$, split $\Phi/h=\mathbb E_x|g(Z)|$ according as $|u_z|\le |u_y|/2$ or larger, squaring with a factor two. On the smaller part use the partial second moment and
$$
               |g(z)|^2\le |g(y)-g(z)|^2+2|g(y)g(z)|.
$$
For the difference, $|u_y|\le2|u_y+u_z|$ and $|u_y+u_z|>B/2$. Apply the $J$ bound at fixed endpoints, since
$h(x)^2P_x(dy)P_x(dz)=J(x)h(y)h(z)dy\,dz$. The cost is at most $CH e^{-8s}\mathbb E|g(Y)-g(Z)|^2=2CH e^{-8s}\Delta$. The product term costs $CH e^{-8s}$ by the kernel estimate with $j=2$ paired with $\Phi$. On the larger part move $|u_y|\le2|u_z|$ inside the partial mean and use the squared kernel bound with $j=1$. This proves (4).

## 3. Clipping the matrix score

For $l=0,1,\ldots$ let $Q_l$ be the spectral projection of $A$ onto $(2^{-l-1},2^{-l}]$ with rank $k_l$. Use
$$
       L=1+\log(1/\Delta),\qquad B_l^2=2048H(k_l+L+l).
$$
Let $c_l$ denote orthogonal projection onto the Euclidean ball of radius $B_l$ in the corresponding subspace. Form
$$
       T_y=\sum_l A Q_l c_l(Q_l U_y),\qquad W=T_y-T_z .
$$
The radii and spectral data are fixed on the moving product. At each retained configuration only finitely many subspaces are nonzero. Differentiation of the posterior gives
$$
  A DF=\tfrac12\mathbb E_x[(g(Y)-g(Z))W]+R,\qquad
                   \|A^{-1/2}R\|_\pi^2\le C H e^{-8L}.            \tag{5}
$$
Use the inverse on the range and zero on the null space. Indeed the residual for subspace $l$ before multiplication by $A$ is (4) with $s=L+l$ and $e_x(u)=u-c_l(u)$. Orthogonality and the remaining factor $\|A Q_l\|\le2^{-l}$ in its squared norm prove the estimate. Clipping separately avoids an uncontrolled inverse at arbitrarily small eigenvalues.

The following bounds hold almost everywhere in the moving variables, with $W$ read as a vector field in the chosen frames,
$$
             |W|^2\le C H(m^2+L),\qquad
       \|\nabla W\|_{\rm HS}^2\le C b^2(m^2+L).                  \tag{6}
$$
For the first bound sum $4\sum_l 4^{-l}B_l^2$ and use $\sum_l4^{-l}k_l\le4m^2$. To differentiate the vector of frame coefficients of $U_y$, the Hessian contributes operator norm $H$. The frame corrections are block diagonal by link with bounded connection coefficients and gradient per link at most $3b$. Thus that full derivative has operator norm $C b$. The derivative of the vector of clipped coefficients is a contraction before multiplication by $A$, since the ball projections act on orthogonal summands. Multiplication by $A$ gives Hilbert–Schmidt norm at most $C b m$. Finally converting the coefficients of $W$ to the covariant derivative costs at most $C|W|$ in Hilbert–Schmidt norm, by the product frames on the unit spheres. This proves (6) since $b\ge1$.

## 4. Two endpoints and a divergence

Set $D_J W=\operatorname{div}W+W\cdot\nabla\log J$ on the moving product. The weighted divergence identity is
$$
 \int J (D_J W)^2
   =\int J\left[\operatorname{tr}((\nabla W)^2)
          +(\operatorname{Ric}-\operatorname{Hess}\log J)(W,W)\right].       \tag{7}
$$
For smooth fields integrate the left side once against $-W\cdot\nabla D_JW$, commute covariant derivatives in $\nabla\operatorname{div}W$ and integrate the resulting second derivatives once more. The derivatives of $J$ cancel the differentiated field in $\nabla(W\cdot\nabla\log J)$, leaving the displayed Hessian. Lipschitz fields follow by smooth approximation in the first Sobolev norm on this compact product at fixed retained links and endpoints. Equivalently one can smooth the ball projections before the calculation. The trace is bounded above by the squared Hilbert–Schmidt norm. Since $\operatorname{Ric}=2I$ and $\operatorname{Hess}\log J\ge-2H I$, (6) gives
$$
       \mathbb E[(D_J W)^2\mid y,z]\le C b^2(m^2+L).
$$
This bound first holds conditionally also on the retained links and then by averaging.

Pair (5) with $DF$ and integrate against $\pi$. The first term becomes
$$
 -\tfrac12\mathbb E\left[
      (g(Y)-g(Z))D_J W\,
       \overline{\left(F(X)-\tfrac12(g(Y)+g(Z))\right)}\right]
$$
by integration by parts, since the midpoint is constant in the moving variables. As in [the two-neighbor proof](WILSON_TOTAL_GRADIENT.md#1-two-neighbors-and-one-integration-by-parts) the midpoint residual has squared expectation $\Delta/2$ and the difference has squared expectation $2\Delta$. Keep the divergence with the endpoint difference in Cauchy–Schwarz. Thus for $E=\int(DF)^*A DF\,d\pi$,
$$
          E\le C b\sqrt{m^2+L}\,\Delta
                          +\sqrt E\,(C H e^{-8L})^{1/2}.
$$
Absorb half of $E$ and use $e^{-8L}\le\Delta$. Restoring the scale of $A$ proves (1).

## 5. Several ticks and bounded energies

For a unit input $u$ and an integer $T\ge1$ put
$\delta_j=\|P^j u\|_\pi^2-\|P^{j+1}u\|_\pi^2$ and $d=\sum_{j=0}^{T-1}\delta_j=1-\|P^T u\|_\pi^2$. Then
$$
  \sum_{j=0}^{T-1}\int (D P^{j+1}u)^* A_j D P^{j+1}u\,d\pi
       \le C b d\big(m+r\sqrt{1+\log(T/d)}\big) .               \tag{8}
$$
The families may change at each tick, using their own moving links and common upper bounds $m,r$. Apply (1) to each normalized intermediate state. The logarithm of $\|P^j u\|^2/\delta_j$ is at most $\log(1/\delta_j)$. Jensen with weights $\delta_j/d$ and entropy at most $\log T$ gives (8), with the usual zero convention. There is no independence assumption about successive derivative fields.

If $f$ is a unit state of physical energies at most $E_*$, put $\eta=2aE_*\le1$ for tick length $a$. Apply (1) with $g=P^{-1}f/\|P^{-1}f\|_\pi$ on the band and use $\Delta\le\eta$, $\|P^{-1}f\|_\pi^2\le e^\eta$. The right side for $f$ is at most $C b\eta(m+r\sqrt{1+\log(1/\eta)})$ by monotonicity. In particular on a definite momentum state, using translations as in [the total gradient argument](WILSON_TOTAL_GRADIENT.md#3-local-motions-on-a-momentum-eigenstate), a unit-speed motion on a specified set of $k$ links has
$$
    \|X f\|_\pi^2\le C b\eta\,\frac{k}{N}
                    \sqrt{3n+1+\log(1/\eta)},\qquad N=n/3.        \tag{9}
$$
Here pointwise Cauchy–Schwarz permits arbitrary velocities within the set. The translation average works for general band vectors.

For fixed $E_*>0$, $\log(1/a)/b\to\gamma>0$ and $N\gtrsim b$, the [finite-motion estimate (12)](WILSON_ROTATION_STABILITY.md#4-passing-to-accepted-finite-moves) at angle $d_0\le c/b$ gives for its allowed flows
$$
       \mathcal D_{M_{d_0}}(f)\le
           C\left(d_0^2 b a E_*\frac{k}{\sqrt N}
                   +e^{-K_0^2 b/144}\right),\qquad K_0>12\sqrt\gamma .
$$
Consequently the accepted form is $o(a/\sqrt b)$ for $k=o(\sqrt{bN})$ on such momentum states. The previously excluded size was $o(\sqrt N)$.

## 6. Scope

The Hilbert–Schmidt estimate controls collective directions and their sums on the original physical cut. The [companion Brownian bridge](external/yang_mills/WilsonBrownianBridgeAndSpatialSweep.txt) instead controls the full gradient integrated over auxiliary cuts inside a tick. Neither estimate gives a lower bound on the response of a centered state.

In particular for an eigenstate of eigenvalue $p\in(0,1)$ the sum in (8) with a fixed matrix is $p^2(1-p^{2T})/(1-p^2)$ times its own gradient form. The factor $1-p^{2T}$ cancels against $d$ on the right. Running for many ticks therefore does not force $1-p$ to be large. Even the matrix estimate can accommodate many small equal derivative eigenvalues with trace larger than Hilbert–Schmidt norm by the square root of their number. A Wilson lower estimate excluding such slow collective states, or a different dynamical input, is still needed for a positive physical gap.

## 7. Finite checks

Run `python3 -B scripts/wilson_gradient_further.py` to reproduce [the record](data/wilson_gradient_further.json). The [script](scripts/wilson_gradient_further.py) checks (7) by exact integration of polynomial moments on a quaternion sphere for three fields with a nonzero antisymmetric derivative. It checks the dyadic weight and threshold arithmetic on 15 profiles and the multi-tick cancellation on 16 rational examples. The score estimates, Wilson transfer argument and limiting statements use the analytical proof.
