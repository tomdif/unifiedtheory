# A bound on the sum of squared derivatives over a whole Wilson cut

[Progress](WILSON_MASS_GAP_PROGRESS.md) · [Directional stability](WILSON_ROTATION_STABILITY.md) · [Path signs](WILSON_PATH_SIGN.md) · [Checks](scripts/wilson_path_sign.py) · [Lean](UnifiedTheory/Audit/WilsonPathSign.lean)

On a stationary spatial cut of the ordinary isotropic $SU(2)$ Wilson transfer, let $N$ be the number of spatial sites, $n=3N$ the number of links and $b>0$ the Wilson coefficient. Use the unit round metric on each quaternion sphere and its product metric. For a unit input $g$ in the stationary law $\pi$, put $F=Pg$ and $\Delta=1-\|F\|_\pi^2$. Then
$$
 \boxed{\displaystyle
  \sum_{e=1}^{n}\int|\nabla_e F|^2\,d\pi
           \le b\sqrt{n(3+18b)}\,\Delta .}                        \tag{1}
$$
The sum includes all three tangent components on each link. The argument uses the exact dependence of the temporal kinetic factor on the two cuts. A bound on each direction separately would cost a full factor of $n$ on summing.

The [matrix estimate](WILSON_GRADIENT_FURTHER.md) improves (1) on large physical cuts and also controls weighted combinations of the derivatives.

## 1. Two neighbors and one integration by parts

Use [the physical cut kernel](WILSON_CUT_ROTATIONS.md#1-statement) with spatial periods at least three. Conditional on $X=x$ draw $Y=y,Z=z$ independently with law $P_x$, and write $\mathbb E$ for the joint stationary expectation. For fixed $y,z$ put
$$
       q_e=y_e-z_e,\quad s_e=x_e\cdot q_e,\quad
       V_e=q_e-s_ex_e,\quad J(x)=K(x,y)K(x,z).
$$
Thus $V$ is the product tangent projection of $q$. Use $X_V=V\cdot\nabla$ and $A=\operatorname{div} V+X_V\log J$. All divergences in this proof are with respect to product Haar. The conditional density of $X$ given the endpoints is proportional to $J$.

The output derivative is the posterior covariance of $g$ and the logarithmic derivative of $K$. Taking the difference of the two independent scores cancels the spatial action exactly. The kinetic score difference is $bV$, since the kinetic term is $b\sum_e x_e\cdot y_e$. Hence
$$
              \nabla F(x)=\frac b2\mathbb E[(g(y)-g(z))V\mid X=x].
$$
Pair with $\nabla\overline F$. At fixed endpoints, $\int JA\,dx=0$ by the divergence theorem. Integrating the derivative off $\overline F$ and subtracting the midpoint gives
$$
 \int|\nabla F|^2\,d\pi
   =-\frac b2\,\mathbb E\left[(g(y)-g(z))A
               \overline{\left(F(x)-\tfrac12(g(y)+g(z))\right)}\right]. \tag{2}
$$
The second factor inside the conjugate has mean square $\Delta/2$, by conditional independence given $X$. Also $\mathbb E|g(y)-g(z)|^2=2\Delta$. In the Cauchy–Schwarz bound on (2) keep $A$ with the endpoint difference. That difference is fixed when estimating the conditional second moment of $A$. These operations are valid for square-integrable $g$ by compactness and smooth positivity at the finite regulator.

## 2. Conditional second moment of the divergence

Write $\psi=\log J$. First integrate $JA^2$ by parts to get $-\int J X_V A$. On the sphere for one link,
$$
 \operatorname{div}_e V_e=-3s_e,\qquad
 X_V s_e=|V_e|^2,\qquad
 W_e=(\nabla_V V)_e=-s_eV_e .
$$
Indeed $s_e$ is a linear coordinate restricted to the sphere, with spherical Hessian $-s_e$ times the metric. Therefore
$$
    -X_V A=3\sum_e|V_e|^2-\operatorname{Hess}\psi(V,V)-W\cdot\nabla\psi.
$$
In the integral against $J$, the last term becomes $\operatorname{div}W=\sum_e(3s_e^2-|V_e|^2)$. The [geodesic curvature estimate](WILSON_CUT_ROTATIONS.md#2-a-score-tail-weighted-by-the-physical-state) for two copies of the kernel gives $\operatorname{Hess}\psi(V,V)\ge-18b\sum_e |V_e|^2$. This estimate uses the geodesic with initial velocity $V$ at the given point. The acceleration of the actual vector field has already been included in $W$. It follows that
$$
 \mathbb E[A^2\mid y,z]\le (3+18b)\sum_e|q_e|^2\le4n(3+18b).      \tag{3}
$$
Inserting (3) in (2) costs at most $(b/2)\sqrt{4n(3+18b)\cdot2\Delta\cdot\Delta/2}$. This proves (1).

## 3. Local motions on a momentum eigenstate

Take a unit vector $f$ in the band of physical energies at most $E_*$ at tick $a$, with a definite spatial translation character. Spatial translations commute with $P$, and the stationary law is translation invariant. Use $g=P^{-1}f/\|P^{-1}f\|_\pi$ on the band. Thus $F$ has the same character, $\Delta\le2aE_*$, and $f=\|P^{-1}f\|_\pi F$ with $\|P^{-1}f\|_\pi^2\le e^{2aE_*}$.

For each orientation the integrated squared link derivative of $F$ is the same at every one of the $N$ sites. A motion as in [the rotation estimate](WILSON_ROTATION_STABILITY.md#1-the-finite-regulator-theorem), with total squared speed at most one and moving links contained in a fixed set of size $k$, therefore satisfies
$$
    \|XF\|_\pi^2 \le \frac{k}{N}\int|\nabla F|^2\,d\pi
         \le b\sqrt{3(3+18b)}\,\frac{k}{\sqrt N}\,\Delta .          \tag{4}
$$
Cauchy–Schwarz is pointwise in the velocity, so the links need not have fixed generators independent of the configuration. The supporting set is fixed before the configuration is sampled. For a general band vector, (4) holds after averaging the left side over translations of the motion, by counting how often each link occurs.

Assume $\log(1/a)/b\to\gamma>0$, $d\le c/b$ and $E_*$ bounded. Apply [the finite-motion inequality (12)](WILSON_ROTATION_STABILITY.md#4-passing-to-accepted-finite-moves) with $B=K_0 b$, $K_0>12\sqrt\gamma$. The accepted lazy form now satisfies
$$
 \boxed{\displaystyle
  \mathcal D_{M_d}(f)\le C\left(
         d^2 b^{3/2} a E_*\,\frac{k}{\sqrt N}
                       + e^{-K_0^2 b/144}\right).}                \tag{5}
$$
This also holds in translation average for general band states. For $k=o(\sqrt N)$ the result is $o(a/\sqrt b)$, even at $d=c/b$. In a fixed positive physical three-volume $N$ is of order $a^{-3}$, so supports of order $1/a$ qualify. For the path flip itself, when $m$ is of order $1/a$, one has $d^2=\pi_{\rm math}^2/m$ and $k=m$. The form is $O(a b^{3/2}/\sqrt N)$ on these states by taking $K_0$ large enough.

In finite volume the low transfer eigenspaces admit a momentum eigenbasis. Thus a lower bound of order $a/\sqrt b$ on some accepted motion of size $c/b$ per centered low eigenstate cannot come from supports $o(\sqrt N)$ on a nonempty bounded band. A lower bound allowing larger supports remains unproved. The upper bound does not imply that a positive-energy band is present.

The [numerical checks](scripts/wilson_path_sign.py) test the conditional divergence identities on weighted quaternion spheres. The [Lean file](UnifiedTheory/Audit/WilsonPathSign.lean) checks scalar constants and midpoint algebra. The transfer and differential identities above are analytic.
