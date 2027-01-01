# Predicting the energy of a Wilson face from distant links

29 December 2026 · Proof for review · [Linear approximation](WILSON_COULOMB_FORCE_SQUARE.md) · [Path family](WILSON_DIFFUSE_TRANSPORT.md) · [Earlier quadratic estimate](WILSON_LONG_WARD.md) · [Record application](WILSON_WEIGHTED_RECORD_GRAPHS.md)

## 1. A fourth-power error with distance

Consider the ordinary isotropic $SU(2)$ Wilson torus, $B=\sqrt b$ sufficiently large. Let $R$ be dyadic with $1\le R\le\sqrt B$, and all periods even and at least $C_* R\log(2b)$. For any positive plaquette $f$ let $\mathcal E$ use any information in all links at minimum vertex sup distance at least $C_1 R$ from $f$, with sufficiently large absolute constants. For each fixed $1\le p<\infty$,
$$
 \boxed{\displaystyle
     \left\|\mathbb E[b(1-\operatorname{Re}U_f)\mid\mathcal E]
                                  -\tfrac34\right\|_p\le C_p R^{-4}.} \tag{1}
$$
In particular at the largest such dyadic on sufficiently large periods the upper bound is $C'_p/b$. This removes the squared logarithm in the interior single-plaquette case of [the earlier Ward argument](WILSON_LONG_WARD.md#1-boundary-replacement-and-purity). The argument below uses the local Coulomb chart and the earlier transfer estimates through [the force approximation](WILSON_COULOMB_FORCE_SQUARE.md). It does not cover the weakened boundary result of that earlier argument.

If two faces have separation larger than $C_2 R$, then
$$
 \left|\operatorname{Cov}\big(b(1-\operatorname{Re}U_f),
                      b(1-\operatorname{Re}U_{f'})\big)\right|
                      \le C R^{-8}.                                 \tag{2}
$$
To see this, enclose their supports in two disjoint cubes with the margins of (1) and an extra layer so no plaquette can use a free link from each cube. Condition on all links except the two interiors. The interiors are now independent. Apply (1) in $L^2$ to each conditional expectation and use Cauchy–Schwarz. Thus for separations up to order $b^{1/4}$ there is an inverse eighth power bound on this covariance. At larger separations with these period hypotheses the estimate stops improving at order $b^{-2}$. The calculation does not assert exponential decay or a mass gap.

## 2. Squaring a local adjoint

Recall $D=B^{-1}\nabla$ for the round metric on each $S^3$, $\delta=D^*$ for the density proportional to $\exp(-b S)$ with $S=\sum_q (1-\operatorname{Re} U_q)$. For a smooth vector field $V$ supported and depending only on links strictly inside a patch, integration by parts gives, conditional on the remote exterior,
$$
 \begin{split}
     \mathbb E[(\delta V)^2\mid\mathcal E]
       =\mathbb E\!\left[
              \nabla^2 S(V,V)+ B^{-2}\left(
                  2|V|^2+\operatorname{Tr}[(\nabla V)^2]\right)
                        \mid\mathcal E\right].                      \tag{3}
 \end{split}
$$
Use the Riemannian covariant derivative in (3). For a derivation, apply the adjoint once and expand the derivative of $-\operatorname{div} V+b\langle\nabla S,V\rangle$. Commute the two derivatives in the divergence to obtain the Ricci term and integrate its other derivative against the weight. The resulting derivative of the weight cancels the term involving $\nabla S$ and $\nabla V$, leaving the contraction $\sum_{i,j}\nabla_i V^j\nabla_j V^i$. The product of unit three-spheres has Ricci tensor twice its metric. Both integrations are in internal variables with any exterior test held fixed. The vector field need not be a gradient, and the trace in (3) can have either sign.

Use the chart and smooth cutoff $\psi$ in [the linear calculation](WILSON_COULOMB_FORCE_SQUARE.md#1-a-single-linear-vector-suffices), with the gauge transformation fixed to identity at the base of $f$. Take one imaginary unit $u$, and put
$$
     Y=\psi B\,u\cdot\operatorname{Im} U_f,\qquad
     V(e)=\psi\,\beta_f(e) r_e^{-1}u .
$$
Components of $V$ refer to left multiplication on the raw links. All chart functions extend by zero with this cutoff. Let $\epsilon=Y-\delta V$. Then $\|\epsilon\|_{2p}\le C_p R^{-2}$ by (1) there. The square identity is
$$
         \mathbb E[Y^2\mid\mathcal E]=
             \mathbb E[2\langle DY,V\rangle-(\delta V)^2+
                                        \epsilon^2\mid\mathcal E].  \tag{4}
$$
This follows by expanding the last square and applying the adjoint to the mixed term. The last term costs $C_p R^{-4}$ in $L^p$. In particular there is no loss from a product of a residual with a quantity of order one.

## 3. The first corrections cancel

Uniformly in $R$, $\||V|^2+|\nabla V|_{\rm HS}^2\|_p\le C_p$. Indeed $\sum_e |\beta_f(e)|^2\le C$, and for each $e$ the squared unscaled derivatives of $r_e$ sum to a bounded number by (2) of the linear proof, using $\sum_l K_3(e,l)^2+\sum_l K_3(o,l)^2\le C$. The connection from the left multiplication basis adds a bounded contribution per squared coefficient. Cutoff derivatives are negligible in all the indicated moments. Hence the second term in (3) costs $O_p(B^{-2})$, writing $O_p$ for an $L^p$ bound.

For the other two expressions in (3)–(4),
$$
          \langle DY,V\rangle=(d\beta_f)_f+O_p(B^{-2}),\qquad
          \nabla^2 S(V,V)=\|d\beta_f\|_2^2+O_p(B^{-2}).              \tag{5}
$$
We give details of the cancellation as the exponent in (1) needs it. Evaluate the derivatives at a fixed field, freezing the gauge rotation used to put it into the small representative and keeping the directions fixed in the derivative evaluation. For $\nabla^2 S$ use the product geodesic with velocity $V$ at that point. In the rotated variables this multiplies each relevant forward link by $\exp(t\psi\,\beta_f(e)u)$ on the left. Reverse occurrences have negative velocity on the other side. At identity the second derivative of the face price is the squared oriented sum of velocities. Every contribution has two copies of $u$ in its real quaternion product. Its first variation in an imaginary link increment vanishes since $\operatorname{Re}$ is cyclic and $u^2=-1$. More explicitly, a product with two $u$'s and one imaginary increment has zero real part irrespective of order. The real part of each link increment from identity is quadratic in its chord. Consequently the absolute error per face is bounded by
$$
           C\left(\sum_{e\in\partial q}\beta_f(e)^2\right)
                    \left(\sum_{l\in\partial q}|1-U_l^C|^2\right)
$$
on the chart, apart from the cutoff multiplier. Each chord costs $O_{2p}(B^{-1})$, and the squared weights sum to a constant including face multiplicities. For the first derivative of $Y$ use $u\cdot\operatorname{Im} q=-\operatorname{Re}(u q)$. This inserts the second copy of the same axis, and the gauge transformation at the base is identity. The $B$ and $B^{-1}$ factors cancel. The same proof now applies on the four boundary links with first powers of the coefficients. Removing the deterministic leading terms' cutoffs costs less than any power. This proves (5). See also the [same-color calculation](WILSON_SPECTRAL_UPPER.md#3-compact-variations-in-a-transported-frame).

## 4. Projection and normalization

Let $\Pi$ be the infinite lattice orthogonal projection on the closed span of ordinary curls. For the face unit vector $e_f$ its Fourier multiplier is $dd^*/\Delta$ away from zero. Its diagonal value is $1/2$ by translation and axis symmetry and rank three out of six at nonzero frequency. Moreover
$$
         \|\Pi e_f-d\beta_f\|_2^2\le C R^{-4}.
$$
Indeed the uncut Green function gives $\Pi e_f$. The second differences agree in the inner region, the difference is $O(R^{-4})$ on an annulus of volume $O(R^4)$ and the tail has entries $O((1+|x|)^{-4})$ by the Green bounds of the linear proof. Since $d\beta_f$ is a curl,
$$
       2(d\beta_f)_f-\|d\beta_f\|_2^2
                   =\tfrac12-\|\Pi e_f-d\beta_f\|_2^2 .
$$
Inserting into (3)–(5) gives $\mathbb E[Y^2\mid\mathcal E]=1/2+O_p(R^{-4})$, since $B^{-2}\le R^{-4}$. Sum over three axes and remove $\psi$ at negligible cost. With $X_f=b(1-\operatorname{Re}U_f)$ the exact identity is
$$
                    X_f=\tfrac b2|\operatorname{Im}U_f|^2+
                                           X_f^2/(2b).
$$
The last term has norm $O_p(b^{-1})$ by [the face moment bound](WILSON_FACE_LAPLACE_ORDER.md#1-bound). Conditional expectation is an $L^p$ contraction. This finishes (1), with bounded $R$ also covered by those moments.
