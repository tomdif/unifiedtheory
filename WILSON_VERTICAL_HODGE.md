# A variance bound and a sharp lattice exponent from scalar spectral data

24 December 2026 AST · Proof for review · [Angular argument](WILSON_SCALAR_FLOW.md) · [Finite application with two choices of wiring](WILSON_TWO_WIRINGS.md)

## 1. Estimate

On a finite product of compact connected Riemannian manifolds without boundary take a smooth positive probability density proportional to $e^{-S}$. Write $L_0=d^*d$ in the weighted space. Assign each factor a real position $r_i\in[0,D]$ for an integer $D\ge2$. Let $M_{ij}$ be the mixed action Hessian block from the $j$-th to the $i$-th factor. Suppose
$$
 \begin{split}
 &|r_i-r_j|\le1\qquad\text{when }M_{ij}\ne0,\\
 &\max_i\sum_{j\ne i}\|M_{ij}\|_\infty |r_i-r_j|\le J,\quad J>0.     \tag{1}
 \end{split}
$$
In particular all interactions within an equal-position set have **zero** cost in (1). Let $F,G$ be real centered square-integrable readings of the factors at positions $D,0$ respectively. Use $\nu_{FG}(dx)=\langle F,E_{L_0}(dx)G\rangle$. Fix $\lambda>0$ and an integer $1\le p\le D-1$. Put
$$
   w_*=1+\lambda/J,\qquad
   P(w)=w^p T_{D-p-1}(w),\qquad
   A_{D,p}=\frac{4(1+3D)}{\pi 2^p},
$$
where $T_j(\cos\theta)=\cos(j\theta)$. Then
$$
 \boxed{\displaystyle
 \left|P(w_*){\bf E}(FG)
          -\int_{[0,\lambda+J]}P(w_*-x/J)\,d\nu_{FG}(x)\right|
                 \le A_{D,p}\|F\|_2\|G\|_2 .}                      \tag{2}
$$

In particular, on separating off just the part $0<x<\lambda$, the error after dividing by $P(w_*)$ is at most
$$
      B_{D,p}\|F\|_2\|G\|_2,\qquad
         B_{D,p}=\frac{1+A_{D,p}}{w_*^p
                  \cosh((D-p-1)\operatorname{arcosh}w_*)}.          \tag{3}
$$
The low-interval multiplier $P(w_*-x/J)/P(w_*)$ belongs to $[0,1]$. Neither a gradient nor a pointwise bound on the readings is required. This permits conditional expectations taken on thick slabs, even if their endpoint derivatives grow rapidly. For $p=\lceil2\log_2 D\rceil$ and $D$ large, the limiting exponential rate at fixed $\lambda$ is $\operatorname{arcosh}(1+\lambda/J)$.

The linear weight in (1) differs from the quadratic small-distance weight in [the angular estimate (2)](WILSON_SCALAR_FLOW.md#2-a-weighted-resolvent-estimate-without-a-one-form-gap). It is especially useful when all jumps are of size one or zero, as they are in the temporal gauge applications. Section 5 gives a variance-only version for the original angular estimate as well.

## 2. A resolvent estimate on one vertical line

First use smooth readings. On weighted one-forms write
$$
      A=dd^*+d^*d=\nabla^*\nabla+\operatorname{Ric}
                       +\operatorname{Hess} S,\qquad
       A\,d=d L_0 .
$$
The rough Laplacian and the Ricci terms are block diagonal in the factor index. This identity follows by differentiating the scalar operator, commuting the covariant derivatives and using the weighted adjoints. It gives $A\ge dd^*$ on the whole space of one-forms, including any harmonic forms. For $\operatorname{Im}w\ne0$ define
$$
    h(w)=\langle dF,(A+J(w-w_*))^{-1}dG\rangle
               =\int\frac{x}{x+J(w-w_*)}\,d\nu_{FG}(x).              \tag{4}
$$
We use $w=iy$ with $y>0$, and conjugation below. Choose $a\ge0$ and $u,v>0$ with
$$
       \sinh a=(1-1/D)y,\qquad
       u^2+v^2=1,\qquad \frac uv=\frac{y}{D(w_*+y)} .
$$
Let $W$ act by $e^{a r_i}$ on factor $i$. The Hermitian part of
$(u-iv)W(A+J(iy-w_*))W^{-1}$ is at least **$u A$**. Indeed the added off-diagonal block multiplier compared with $u A$ is
$$
       u(\cosh(a\Delta)-1)-iv\sinh(a\Delta),\qquad
                             \Delta=r_i-r_j .
$$
Its modulus is at most $|\Delta|[u(\cosh a-1)+v\sinh a]$ by convexity. The symmetric block row and column bounds in (1) give the corresponding operator cost with factor $J$. The added scalar term is $J(vy-u w_*)$. There is enough for the cost since $\cosh a-1\le\sinh a\le y$ and $v(y-\sinh a)=u(w_*+y)$. The diagonal unbounded terms cancel in this comparison. The inverse exists since $y\ne0$ and the weights on the finite product preserve its domain.

Set $z=W(A+J(iy-w_*))^{-1}W^{-1}dG$. From the preceding form bound,
$$
        u\|d^*z\|_2^2\le u\langle z,Az\rangle
              \le |\langle z,dG\rangle|\le\|d^*z\|_2\|G\|_2 .
$$
Pairing once more against $dF$ gives
$$
                    |h(iy)|\le u^{-1}e^{-Da}\|F\|_2\|G\|_2 .        \tag{5}
$$
The end factors come out exactly because $W$ is constant on each gradient support. This is the step allowing variance norms in (2).

## 3. Polynomial closure and the line integral

Integrate $P(w)h(w)/(w-w_*)$ around the positively oriented right half-disk of radius $R>2w_*$, dividing by $2\pi i$. The letter $R$ here is a contour radius. For any scalar spectral point $x>0$ the residues are $P(w_*)$ and, when inside, $-P(w_*-x/J)$. At $x=0$ these cancel, and at $x=Jw_*$ the would-be boundary pole at zero is canceled by $P(0)=0$. The scalar integrands are uniformly integrable with respect to the finite spectral measure on each contour. On the imaginary line use
$$
 \left|\frac{x}{x+J(iy-w_*)}\right|\le 1+w_*/|y|.
$$
On the outer arc use the lower bound $|x/J+w-w_*|\ge R-w_*$ and the representation $1-(w-w_*)/(x/J+w-w_*)$. Thus one can evaluate by the scalar residues, even if the resolvent itself is singular at zero on the line.

The outer arc integral tends to zero. The key point is finite range in the **one-form index**. Applying $A$ once to a smooth section enlarges the set of possible nonzero components by at most one position unit. Differentiating the dependence of those components on other coordinates does not create a new component in the rough Laplacian. Thus
$$
                       \langle dF,A^j dG\rangle=0 \quad(j<D).
$$
The finite resolvent expansion on the smooth vector $dG$, with remainder $(-1)^D[J(w-w_*)]^{-D}(A+J(w-w_*))^{-1}A^D dG$, gives $h(w)=O_{F,G,D}(R^{-D-1})$ on that arc. The polynomial degree is $D-1$. No uniform bound on the norm of $A^D dG$ is used after taking the radius to infinity on this finite system.

On the line write $Y=\operatorname{arsinh} y$. Since the derivative of $\operatorname{arsinh} y$ in $\log y$ is at most one,
$$
              e^{D(Y-a)}\le (1-1/D)^{-D}\le4,\qquad
              u^{-1}\le 1+D+D w_*/y .
$$
The Chebyshev formula gives $|T_n(iy)|\le e^{nY}$. The absolute value of the integral on the line is bounded, by (5), by $\|F\|_2\|G\|_2$ times
$$
 \frac4\pi\int_0^\infty
   (1+D+D w_*/y)\,(y e^{-Y})^p e^{-Y}
                             \frac{dy}{\sqrt{w_*^2+y^2}} .
$$
Use $y e^{-Y}=(1-e^{-2Y})/2$ and $dy=\cosh Y\,dY$. For $1+D$ use $dy/\sqrt{w_*^2+y^2}\le dY$. For the other part use $w_*/\sqrt{w_*^2+y^2}\le1$ and $(1-e^{-2Y})\coth Y=1+e^{-2Y}$. The bounds are $4(1+D)/(\pi 2^p)$ and $8D/(\pi 2^p)$, proving (2). On $0\le w\le1$, $|P(w)|\le1$. On $1\le w\le w_*$ it is positive and nondecreasing. This proves (3), since the total variation of $\nu_{FG}$ is at most $\|F\|_2\|G\|_2$. For general $L^2$ readings of the indicated factors, approximate by smooth functions of the same factors. All terms of (2) are continuous in these two norms.


## 4. The exact square-root scale at finite lattice spacing

Use a finite spatial torus and the infinite-time stationary Wilson chain in temporal gauge. The unprojected transfer has a unique positive top vector by the strictly positive kernel, and it is invariant under simultaneous spatial site gauges. Restriction to their invariant space is the physical transfer, since the temporal-link average is the commuting gauge projection. Thus physical one-cut eigenfunction ratios have the same stationary correlations in this chain. On cylinders invariant under the simultaneous spatial site gauges suppose
$$
      \lambda\operatorname{Var} F
                    \le {\bf E}\sum_{e,t} |\nabla_{e,t} F|^2 .        \tag{6}
$$
Write $b$ for the temporal Wilson coefficient. The spatial coefficient can be different. Then the full physical log gap obeys
$$
         \boxed{\displaystyle \gamma\ge
                      \operatorname{arcosh}(1+\lambda/(2b)).}         \tag{7}
$$
This is an implication from (6) at that spacing. In temporal gauge the only cross-time interactions are $b\,x_e\cdot y_e$ between neighboring copies of the same spatial link. Their mixed derivative norms are at most $b$, so (1) holds with $J=2b$. To compare cuts at distance $D$, clip the time coordinate to $[0,D]$.

For completeness, restrict the scalar generator to an interval of free times between two fixed exterior slices and integrate the conditional result over the exterior. On all finite intervals the argument above holds conditionally, including for noncentered readings if the zero spectral mass is kept in (2). Take fixed smooth cylinder readings of global mean zero from (6). The conditional scalar spectral weights on $[0,\lambda-\epsilon]$ tend to zero for each such reading as the free interval exhausts time. Here are the details to avoid assuming a uniform scalar gap for arbitrary boundary conditions. Write $F_t$ for the finite-interval heat flow of one such reading. It remains an invariant smooth cylinder, with only one boundary layer added. For each fixed $T$ the exterior gradients tend to zero uniformly for $0\le t\le T$. Indeed, with weights $e^{r_j}$ for distance $r_j$ from the initial support, the real part of the conjugated conditional one-form generator is at least $-2b(\cosh 1-1)$ by the same block computation. Intertwining gives
$$
              \|e^r d_{\rm int} F_t\|_2
                     \le e^{2b(\cosh 1-1)t}\|dF\|_2 .
$$
Differentiating the scalar equation in an exterior variable produces only the mixed boundary Hessian applied to the interior gradient on the end slices. The initial exterior derivative is zero. Time integration and scalar contraction bound the resulting norm by $C_b T e^{C_b T-N}$ times the initial gradient norm, where $N$ is distance to those slices. These operations are on smooth conditional heat equations on compact products, with the exterior parameters held fixed when solving each equation.

Now $\partial_t\|F_t\|^2\le-2\lambda\|F_t\|^2+2\|d_{\rm ext}F_t\|^2$ by (6), since the global mean stays zero. At fixed $T$ the limiting upper bound is $e^{-2\lambda T}\|F\|^2$. The limiting upper bound on the spectral mass through $\lambda-\epsilon$ is therefore $e^{-2\epsilon T}\|F\|^2$ for every $T$. This proves the claim. Use (2) at $\lambda-\epsilon$ for the two readings, then let the interval exhaust time and $\epsilon\downarrow0$. This gives (3) with the low contribution absent.

For a real normalized first excited physical eigenfunction ratio used at both ends, the covariance is $e^{-\gamma D}$ and both norms equal one. Smoothness follows from the finite-lattice kernel and positive minimum of the Perron vector. Take $p=\lceil2\log_2 D\rceil$ and let $D$ grow to prove (7). For the scalar Gaussian chain with action
$$
           \tfrac12\sum_t [b(x_{t+1}-x_t)^2+\lambda x_t^2]
$$
the covariance recurrence gives $\cosh\gamma=1+\lambda/(2b)$ exactly. Its scalar Poincaré constant is $\lambda$ by the Gaussian covariance norm and long constant test vectors. This illustrates sharpness of the dependence for nearest-neighbor chains, without asserting equality for a non-Gaussian Wilson chain. The continuous-time normalization with temporal coefficient $1/\epsilon$ and tick gap input $\epsilon\lambda_{\rm phys}$ gives the square-root limit in [Route C Wave 32, §3](mass_gap_swarm_20261221/route_c_crossover/WAVE32_3D_EVEN_STAR_LSI_FEYNMAN_KAC_AND_TEMPORAL_GAUGE_BRIDGE.md).

## 5. A variance version for the full Wilson link metric

For the estimates using **all** temporal links, the original [angular hypothesis (2)](WILSON_SCALAR_FLOW.md#2-a-weighted-resolvent-estimate-without-a-one-form-gap) with $J=3b$ is preferable to replacing half steps by whole steps in (1) in the small-gap regime. The key estimate on readings applies there too. Require the positions to be constant on each gradient support, with difference $D$. Use $Q>\lambda$, $\mu=\operatorname{arcosh}(1+(Q-\lambda)/J)$ and $\Phi(z)=(1+z/Q)\cosh(\mu D\sqrt{z/Q})$. In the angular proof take $\delta=0$ and keep the full lower term $u U A U^*$ in the Hermitian part. Here $W_i=e^{u\mu r_i}$, $U_i=e^{-iv\mu r_i}$, $z=Qe^{2i\theta}$, $u=\cos\theta>0$, $v=\sin\theta$. The formula there gives the bound for the multiplier against $U A U^*$, including at half steps. The form estimate now controls $u\|d^*U^*z_1\|^2$ on the solution $z_1$ of the weighted equation with source $dG$. Since $U$ acts by a constant phase on each of $dG,dF$, both pairings are bounded by the corresponding scalar norm times $\|d^*U^* z_1\|$. Thus the new resolvent bound in that notation is
$$
       |\langle dF,(A-\lambda+z)^{-1}dG\rangle|
                          \le u^{-1}e^{-u\mu D}\|F\|_2\|G\|_2 .
$$
For the circle in [the scalar residue calculation (5)](WILSON_SCALAR_FLOW.md#3-a-contour-that-sees-just-the-scalar-modes), $|1+z/Q|=2u$. Bounding $|\cosh(\mu D e^{i\theta})|\le e^{u\mu D}$ gives an arc cost $2Q/(Q-\lambda)$ times the product of scalar norms. Including the high interval, the counterpart of (3) is
$$
    B^{\rm ang}=
      \frac{1+2Q/(Q-\lambda)}
       {(1+\lambda/Q)\cosh(\mu D\sqrt{\lambda/Q})}.                 \tag{8}
$$
The low multiplier is $\Phi(\lambda-x)/\Phi(\lambda)$ on $0<x<\lambda$. The possible boundary pole is canceled as in the scalar proof. The same density argument treats square-integrable readings. Taking the positions clipped to the intervening distances gives the required plateaus.

Nothing here verifies (6) at a new coupling. The [two-wiring application](WILSON_TWO_WIRINGS.md) instead tests a specific low projection on a single periodic system.


## 6. Finite checks

The [arithmetic replay](scripts/wilson_vertical_hodge.py) tests 15 stationary covariance inversions, 25 complex resolvent evaluations and 68 polynomial residue bounds on finite tridiagonal Gaussian models. It uses an independent sine decomposition and determinant recurrence. The [record](data/wilson_vertical_hodge.json) agrees at 192 and 320 bits. The [Lean file](UnifiedTheory/Audit/WilsonVerticalHodge.lean) with [axiom checks](scripts/CheckWilsonVerticalHodge.lean) treats 26 algebraic steps shared with the [wiring](WILSON_TWO_WIRINGS.md) and [winding](WILSON_SEAM_WINDINGS.md) notes. These checks do not formalize the operator or probability arguments.
