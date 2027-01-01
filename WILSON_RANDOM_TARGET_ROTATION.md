# A random circle through a fixed target in the Wilson block

27 December 2026 · Proof for review · [November argument](external/yang_mills/TotalAngularDegreeOnAnInteractingWilsonBlock.txt) · [Improved sparse bound](WILSON_SPARSE_POLYNOMIAL_COST.md)

## 1. Point evaluation

Take $k\ge1$ links $B$ in a spatial slice of the four-dimensional $SU(2)$ Wilson lattice as in [the one-slice estimate](WILSON_PREDICTABLE_SLICE_GRADIENTS.md). Keep every other spacetime link fixed, including the time links. Relative to normalized product Haar $dy$ the conditional probability is
$$
 \rho(y)\,dy=Z^{-1}\exp\left(b\sum_{p:p\cap B\ne\varnothing}
                                   \operatorname{Re}U_p\right)dy,\qquad b\ge0.
$$
The real part is half the trace, the plaquettes use each slot at most once, and at most six faces touch an individual slot. The same proof applies if the faces are charged separately with coefficients in $[-b,b]$. Let $p$ be a Hilbert-valued polynomial in the real quaternion entries of total degree at most $d\ge1$ restricted to these unit three-spheres. Only its finite-dimensional coefficient span is needed. Then
$$
 \sup_z |p(z)|^2\ \le\
       [C(1+(1+b)k/d)]^{2d}\int |p|^2\rho\,dy .                       \tag{1}
$$
Throughout, $C$ denotes a numerical constant which can change from line to line. This removes a step bounding the evaluation norm by the dimension of a polynomial space following comparison to Haar. For large $d/k$ one can alternatively use
$$
 \binom{4k+d}{d}\exp(12bk)
$$
as a multiplier in (1), by oscillation of the log density and the Haar reproducing kernel. Indeed the Haar subspace is translation invariant, hence the sum of squared basis values is constant with integral at most that dimension.

## 2. A circle with controlled change of measure

Fix $z$ on one sphere $S^3$. Given $y$, choose $w$ uniformly on the unit sphere of the real orthogonal complement of $\operatorname{span}(y,z)$. Put
$$
      R_t(y,w;z)=\frac{y+z}{2}+\frac{y-z}{2}\cos t+
                                   \frac{|y-z|}{2}\,w\sin t .          \tag{2}
$$
This is on the unit sphere, goes from $y$ at zero to $z$ at either $\pm\pi$, and has speed and acceleration of norm at most one. It works also at coincidence and antipodal points. If $y$ is Haar and $|t|<\pi$ then
$$
       \mathcal L(R_t)\le \cos(t/2)^{-3}\,dy.                          \tag{3}
$$
Indeed for $\theta=\arccos(y\cdot z)$ the radial variable $u=\sin(\theta/2)$ has density proportional to $u^2\sqrt{1-u^2}$ on $[0,1]$ since the angle density is proportional to $\sin^2\theta$. The new radial variable is $c u$ with $c=\cos(t/2)$. The remaining direction is uniform by orthogonal invariance about $z$. The density ratio at radius $v$ is zero for $v>c$ and is $c^{-3}\sqrt{1-v^2/c^2}/\sqrt{1-v^2}$ inside. This proves (3).

For independent conditional choices of $w_i$ and **fixed** times $t_i$, the product version of (3) costs at most $\exp(C\sum_i t_i^2)$ when $|t_i|\le1$. If times or their signs depend on $y,w$, this product estimate need not hold as stated. We remove that dependence before applying it.

For any fixed $y,w$ and times $t=(t_i)$ let $R_t$ denote the product configuration. Then
$$
 \log\rho(R_t)\ge\log\rho(y)+\sum_i l_i t_i-12b\sum_i t_i^2,\qquad
           l_i=\partial_{t_i}\log\rho(R_t)\big|_{t=0}.                \tag{4}
$$
Along $R_{s t}$, the norm of a twice differentiated four-factor word in the variable $s$ is at most $(\sum_{i\in p\cap B}|t_i|)^2\le4\sum_{i\in p\cap B}|t_i|^2$ by (2), including inverses by real-linear conjugation. Sum over the incident faces and use Taylor's formula.

## 3. Interpolation

For every trigonometric polynomial $q$ of degree at most $d\ge1$ and $0<\delta\le1$,
$$
         |q(\pi)|^2\le (C/\delta)^{4d}\delta^{-1}
                                     \int_0^\delta |q(t)|^2\,dt .    \tag{5}
$$
Here is the interpolation argument for completeness. Divide the interval into $2d+1$ bins. In each middle third choose one node with squared norm no larger than $3(2d+1)$ times the mean over the full interval. Multiply $q(t)$ by $e^{idt}$, interpolate in $e^{it}$ at those nodes and evaluate at $-1$. For node $j=0,\ldots,2d$ the denominator in the Lagrange coefficient has modulus at least
$$
            [c\delta/(2d+1)]^{2d} j!(2d-j)!
$$
by the chord bound. The numerator is at most $2^{2d}$. Sum using $\sum_j 1/[j!(2d-j)!]=2^{2d}/(2d)!$ and $(2d)!\ge(2d/e)^{2d}$. Squaring gives (5).

## 4. Proof of (1)

Take $\delta=\min(1,\sqrt{d/((1+b)k)})$. For each $y,w$ choose a **single** sign $\sigma$ with $\sigma\sum_i l_i\ge0$. Apply (5) to $q(t)=p(R_{\sigma t\mathbf1})$. Its degree is at most $d$ and $q(\pi)=p(z)$. For $0\le t\le\delta$,
$$
          \rho(y)\le e^{12b k\delta^2}\rho(R_{\sigma t\mathbf1}) .
$$
Multiply the interpolation bound by $\rho(y)$ and make that substitution inside the integral. Enlarge the integrand to the sum over both signs before integrating over Haar $y$ and the conditional choices of $w$. By (3) each summand at fixed $t$ is bounded after integration by
$$
                 e^{C k\delta^2}\int |p|^2\rho\,dy .
$$
This is valid even for interacting adjacent links. Both exponential costs are absorbed in $C^d$. Since $\delta^{-4d}\le[1+(1+b)k/d]^{2d}$, the claim follows. In the [sparse proof](WILSON_SPARSE_POLYNOMIAL_COST.md) we will choose signs separately and rotate a smaller list of slots.
