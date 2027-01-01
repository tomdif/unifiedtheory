# Transporting the prescribed root response to a distant force

28 December 2026 · Analytic argument for review · [Transport estimates](WILSON_TUBE_RESPONSE.md) · [Original residual test](WILSON_PAIRED_FORCE_ROTATION.md#3-a-concrete-residual-test) · [Finite controls](scripts/wilson_endpoint_response_checks.py) · [Scalar deductions](UnifiedTheory/Audit/WilsonEndpointResponseBounds.lean)

## 1. A necessary identity even for rough coefficients

Use the assumptions, selected average $\mathbb E_*$, box $[m,2m]^4$ and smooth $Q_y$ of [the transport construction](WILSON_TUBE_RESPONSE.md#1-a-smooth-transport-and-three-costs). Thus $m\asymp\beta^{11/10}=o(R)$. Fix a prescribed unit root axis $e$. Suppose $Z_i,B$ satisfy the [skew integration formula and entrywise decay](WILSON_LOCAL_FORCE_COMPATIBILITY.md#1-sampling-many-remote-sites) there, including the support restriction. Use the same normalized residual
$$
 \mathcal D=\frac1F\sum_i\mathbb E |f_i|^2
          \inf_{b_0=e}\sum_{k=(v,w)}
                    \frac{|b_v U_k-U_k b_w-(Z_i)_k|^2}{w_k}.
$$
For every fixed link offset $l$ from $y$ let $O_l$ be the rotation from its tail to $y$ by a fixed short connector, and use left multiplication slots. Write $B^y_{lk}=O_l B_{lk} O_k^\top$ for entries in the common frame, with translation by $y$ implicit. Define the deterministic array
$$
                H_{lk}=\mathbb E_* Q_y B^y_{lk} Q_y^\top .
$$
If along a subsequence $\mathcal D\log\beta\to0$, then along it, for **every** pair of fixed offsets,
$$
                \boxed{(K H K)_{lq}\to K_{lq}\operatorname{ad}_e ,}
                 \qquad K=d^*d.                                   \tag{1}
$$
If the blocks of $B$ vanish between different link orientations, this implies
$$
 \boxed{H_{(x,\mu),(z,\nu)}\ \longrightarrow\
                  \delta_{\mu\nu}G_\infty(x-z)\operatorname{ad}_e .} \tag{2}
$$
No derivative of $B$, continuity of its individual entries, or replacement by a smooth proxy is required here. The root condition on the gauge velocity fixes the normalization on the right of (1).

## 2. The error when replacing the gauge velocity

Use the endpoint variables $X_l=O_l\sqrt\beta\,D_l S$ and $X_q$ in the frame at $y$. Let $Y_l=Q_y X_l$ and similarly for $q$. For basis components $a,b$, take
$$
         L=(Y_l)_a,\qquad A=\chi_T(X_l,X_q)(Y_q)_b ,
$$
with a smooth radial cutoff one to radius $T\ge1$, zero past $2T$, derivative at most $C/T$. Denote a gauge velocity with $b_0=e$ by $V$. Equivariance gives the exact derivative
$$
                    dL[V]=(\operatorname{ad}_e Y_l)_a .
$$
This uses the covariance of the entire ordered product and the endpoint force, also on exceptional configurations and if a tested link occurs on the path.

On the cutoff support the derivative of $L$ costs at most $C_T\sqrt\beta$ on the fixed endpoint stencil and $C_T p_{yk}$ on the route. The same bounds hold for $D A$. Average the absolute error for $A\,dL[Z_i-V]$ over $y$ **before** applying the inverse-weight distance. At fixed field and root the derivative bounds after averaging are at most
$$
       C_T\left(\sqrt\beta\,m^{-4}\mathbf1_{k\text{ near the box}}
                                                        +\bar p_k\right).
$$
Here the fixed-neighborhood stencils give bounded multiplicity. Their squared weighted cost is $O(\beta/m^2)$. The remaining cost is $O(\log(2+m))$ by [the third transport bound](WILSON_TUBE_RESPONSE.md#1-a-smooth-transport-and-three-costs). One common velocity works in the comparison across all samples for the given field and root. Infimize and apply Cauchy–Schwarz to obtain
$$
    \left|\mathbb E_* A\{dL[Z_i]-(\operatorname{ad}_eY_l)_a\}\right|
       \le C_T\sqrt{\mathcal D(\log(2+m)+\beta/m^2)}=o(1).           \tag{3}
$$

## 3. The skew integration formula

Apply the formula to $L$ and $|f_i|^2A$, with the derivative on the second input on the right of $B$. The term differentiating the squared weight costs at most
$$
  \frac{C_T}{\beta}\left(\sqrt\beta+\log^{3/2}(2+m)\right)
         \left(F^{-1}\sum_{i,k}w_k\|D_k f_i\|_2^2\right)^{1/2}=o(1).
$$
Indeed by [the Green row estimate](WILSON_GREEN_KERNEL_BOUNDS.md#2-energy-of-the-commutator), the norm of a row at radius $s$ against inverse weights is at most $C\sqrt{\log(2+s)}/(1+s)$. For fixed endpoint rows one may simply use the uniform bound. For the other rows sum this norm with coefficients $p_{yk}$ by dyadic radius, since every concatenation has $O(1+s)$ traversals within radius $s$.

In $\beta^{-1}(D L)^\top B D A$ the terms with one path derivative and one stencil derivative cost $O_T(1/\sqrt\beta)$ by the first line of [the transport estimates](WILSON_TUBE_RESPONSE.md#1-a-smooth-transport-and-three-costs), and those with two path derivatives cost $O_T((h+J\log(2+t))/\beta)=o(1)$ by the second. All estimates are uniform at fixed $T$. The selecting weight can again be treated by fixed-mesh Sobolev approximation.

In the remaining terms all derivatives are on fixed endpoint variables, rotated to the common frame. Their values after division by $\sqrt\beta$ are uniformly bounded and agree in probability with the stencils of $K$ by [the local force argument](WILSON_LOCAL_FORCE_COMPATIBILITY.md#2-flat-patches-and-force-statistics-in-the-selecting-law). It applies with $N\asymp m^4$ sampled sites. Derivatives of $Q_y$ in a single slot are bounded, so in every joint subsequential limit the forces $X_l,X_q$ are Gaussian with covariance $K\otimes I_3$ on their list and independent of the limiting $Q_y$, which is a rotation. This includes $l=q$ by using a single force twice. No Gaussian independence of the matrix $B$ is used.

The terms where the cutoff is differentiated are bounded by $C$ times the indicator of the annulus $T\le|(X_l,X_q)|\le2T$, using the $1/T$ derivative and bounded normalized stencils. Deleting the cutoff in the undifferentiated leading contraction costs at most $C$ times the probability of the outer tail from $T$ on. Both errors vanish on sending $T$ to infinity **after** the mesh limit, by tightness. Thus the integrated force contraction on the right equals $(K H K)_{lq,ab}$ up to errors vanishing in this order. On the gauge side in (3), first taking the bounded-cutoff Gaussian limit and then removing the cutoff gives $K_{lq}(\operatorname{ad}_e)_{ab}$. This proves (1) without a moment assertion for the untruncated prelimit forces.

Under orientation diagonality, take any entrywise subsequential limit of $H$ by diagonal compactness. It has inverse-square decay. Subtract the right side of (2). Its double contraction with $K$ vanishes by (1) and $K G_\infty K=K$. The [two-curl uniqueness proof](WILSON_TRANSVERSE_KERNEL_RIGIDITY.md#1-recovering-the-color-kernel-from-two-curls) shows that the difference is zero. Every such limit agrees, proving (2).

## 4. An obstruction for arbitrary convex path prescriptions

Suppose $B$ is orientation diagonal. Each of the following conditions **separately** forces
$$
                  \boxed{\liminf(\log\beta)\mathcal D>0 .}          \tag{4}
$$
Conditions need only hold on the indicated single pair of offsets in the sampling box. Use the positive $G=G_\infty(x-z)$ at that displacement, and allow an additive error tending to zero in selected mean norm in the normalized block. All path mixtures below can depend on the marked link, sample site, tested slots and mesh, but their probabilities and paths are deterministic given those indices. Paths go from the root to either fixed offset and then back to $y$ by its fixed connector. Fixed-size detours close to the endpoints are allowed. In the formulas $R,S$ denote their adjoint transports, so they map from the common frame to the root.

* **One off-diagonal pair** of the same orientation. Suppose $B^y_{lk}/G$ is a convex combination of $R^\top\operatorname{ad}_e S$ with coefficients of total mass at most one. The choices of $R,S$ can be correlated arbitrarily in the mixture. Then
$$
          \limsup\frac{\langle\operatorname{ad}_e,H_{lk}\rangle_{\rm HS}}
                                    {8G}\le\frac34.                \tag{5}
$$
  Even signed combinations of total absolute mass at most one work.
* **One diagonal slot**. Suppose $B^y_{ll}/G$ is a convex combination with mass at most one of $\operatorname{ad}_{\operatorname{cof}(T)^\top e}$, where $T$ is any convex average of the specified rotations. Then
$$
         \limsup\frac{\langle\operatorname{ad}_e,H_{ll}\rangle_{\rm HS}}
                                    {8G}\le\frac13.                \tag{6}
$$
  For a convex combination of the unmodified axes $\operatorname{ad}_{R^\top e}$ the corresponding limit is zero.

In each case (2) would require the ratio to converge to **one**, since $\|\operatorname{ad}_e\|_{\rm HS}^2=8$. This contradicts the existence of any subsequence with $\mathcal D\log\beta\to0$. In particular this argument does not require the same path in two different blocks. The obstruction includes the usual scalar factors tending to a number in $[0,1]$ and changes vanishing in selected mean such as local slot detours and the pole-coordinate error on the diagonal by [local flatness](WILSON_SINGLE_PATH_OBSTRUCTION.md#2-proof).

For (5), replace $Q_y$ by $\widetilde Q_y$ from [the Haar comparison](WILSON_TUBE_RESPONSE.md#6-in-fact-the-relative-rotation-becomes-haar), at vanishing cost by boundedness. In oriented coordinates with third axis $e$ write $J_e=\operatorname{ad}_e/2$, $U=\widetilde Q_y R^\top$, $V=\widetilde Q_y S^\top$. The ratio for one term is
$$
                  \tfrac12\langle J_e,U J_e V^\top\rangle_{\rm HS}.
$$
Its absolute value is at most $(1+|U_{33}|)/2$. Indeed $J_e^\top U J_e$ has nonzero singular values at most $1,|U_{33}|$ in descending order. The upper left two-by-two block of $U$ has squared Gram matrix $I-vv^\top$ for $v=(U_{31},U_{32})^\top$, and multiplication by the planar quarter turn preserves these singular values. Pair with $V$ of operator norm one. The mean of $|U_{33}|$ tends to $1/2$ uniformly by the Haar comparison. This proves (5) without a joint independence assumption.

For (6) put $M=T\widetilde Q_y^\top$. By the cofactor product rule the ratio is the determinant of the upper left two-by-two block of $M$. For a planar block with entries $a,b,c,d$ in row order,
$$
        ad-bc=\frac{(a+d)^2+(c-b)^2}{4}
                           -\frac{(a-d)^2+(c+b)^2}{4}.
$$
Drop the second square pair and apply Jensen to the first. For a rotation $W=R\widetilde Q_y^\top$, the first pair divided by four equals $(1+W_{33})^2/4$, by the planar squared norm $1+W_{33}^2$ and determinant $W_{33}$. Its expectation tends to $(1+1/3)/4=1/3$ by the same Haar comparison. The unmodified axis uses just $W_{33}$, whose mean tends to zero. This proves (6).

## 5. What remains possible

The obstruction applies to the **absolute squared distance** sufficient test. It does not bound signed pairings against derivatives of a specific critical vector from below. Nor does it exclude the smooth block-normalized transport in [the construction](WILSON_TUBE_RESPONSE.md) as a new ingredient. Normalization changes the effective coefficients and is essential to its separation from the convex prescriptions. Agreement between transports built with different blocks and control of the residual up to exponentially many lattice spacings have not been proved. The non-strict physical response estimate, zero-atom and reconstruction inputs in [the critical reduction](WILSON_CRITICAL_MODE_EXCLUSION.md#1-the-open-inputs) remain separate.

