# Conditional correlations and the normalized pin score

27 December 2026 · Proof for review · [Block gap](WILSON_PINNED_RELAXATION.md) · [Local moment estimates](WILSON_BLOCK_BURN_IN.md) · [Posterior expansions](WILSON_POSTERIOR_JETS.md)

## 1. Arbitrary sets in the posterior

Use the full stack of [the pinned energy theorem](WILSON_PINNED_ENERGY.md) with $J$ levels, $N=2^J$, $\delta(V)\le P^{-1}$ and $b\ge P$ for a sufficiently large polynomial $P=P(N)$, at prescribed output $V$. Take any two sets of final cells $A,B$, and square-integrable functions $f,g$ of the variables in those sets. Then
$$
 |\operatorname{Cov}_\nu(f,g)|
       \le C e^{-d(A,B)/P}
                    \sqrt{\operatorname{Var}_\nu(f)\operatorname{Var}_\nu(g)}. \tag{1}
$$
Here $C$ is absolute. There is no factor for the cardinalities of the sets. In particular products on arbitrary scattered lists are allowed. The result applies on the simultaneous section and on the original fields. All estimates in this note are conditional on **the specific value** of the output meeting the curvature constraint.

Indeed use centered functions and the operator $K$ of [the block theorem](WILSON_PINNED_RELAXATION.md#1-theorem). For a fixed packing, conditional on its exterior, the sampled blocks are independent. If no selected block meets both $A$ and $B$, the conditional covariance is zero. Thus $\langle f,g\rangle=\langle K f,g\rangle$ when the distance exceeds the maximum diameter $2L$. Applying $K$ enlarges a support by at most $2L+R$, because block kernels use only their own outside layers. This remains true after averaging over translations, which are independent of the field. Iterate until the supports can meet a common block and apply the contraction on the centered subspace, proving (1). On the original links, restoring the independent vertex rotations needs only the two endpoints of each link. For separated supports the rotations used in the two functions are disjoint. Integrate them out separately and use variance contraction, allowing a constant enlargement of the supports. For closer sets use Cauchy.

## 2. The score covariance is at most linear in $b$

Let $S_v$ be the gradient of the log observation density in the observed link $v$, in an orthonormal left tangent frame. In ambient tangent coordinates before the change of frame this is
$$
                 S_v=b\alpha(I-V_v V_v^{\mathsf T})M_v/D(t_v).
$$
Only the last pins enter. For a deterministic collection of vectors $a_v$ the block theorem implies
$$
   \operatorname{Var}_\nu\!\left(\sum_v a_v\cdot S_v\right)
                          \le P b\sum_v |a_v|^2,\qquad
   \sum_w e^{d(v,w)/P}\|\operatorname{Cov}_\nu(S_v,S_w)\|\le P b.        \tag{2}
$$
The first bound also follows from the second. To prove it, a single score is globally $Cb$-Lipschitz on its bounded stencil since $c>0$. Subtraction of its stationary value and [the sub-Gaussian bound](WILSON_BLOCK_BURN_IN.md#2-stationary-sub-gaussian-tails) give, for each fixed finite $p$,
$$
                   \|S_v-S_v(U_*)\|_{L^p(\nu)}\le P_p\sqrt b .
$$
Use (1) for components, decrease the exponential rate by a factor of two, and sum over four-dimensional shells. This also gives the norm bound on the block matrix by symmetry and the row estimate. No conditioning on the absence of rough integrated plaquettes was used.

For a differentiable output-independent reading $F$ it follows that
$$
            |\nabla_V\mathbb E_\nu F|^2\le Pb\operatorname{Var}_\nu F, \tag{3}
$$
where the left is the total squared norm over all output links. Indeed pair with a unit vector of coefficients, differentiate the normalized integral to obtain the covariance, and use (2). For bounded measurable $F$ on original variables the same proof works by dominated differentiation at fixed finite volume. The simultaneous section may be chosen independently of $V$.

## 3. A derivative estimate at every fixed order

Let
$$
 I_b(V)=\int e^{-bS_W}\prod_h k_b(Q_h\mid M_h)\,dU,\qquad
 \mathcal A_b=-\log I_b .
$$
Use ordinary derivatives in left exponential coordinates about the prescribed output. For any $p\ge1$ fixed and any $p$ marked unit directions at individual links $v_1,\ldots,v_p$,
$$
 |\partial_{v_1}\cdots\partial_{v_p}\mathcal A_b(V)|
                  \le P_p b^{\max(1,p/2)}
                           \exp[-\operatorname{diam}(v_1,\ldots,v_p)/P_p].
                                                                       \tag{4}
$$
The implicit polynomial can depend on $p$. Repeated links are permitted.

To prove this, write $L=\log(e^{-bS_W}\prod k_b)$. Differentiating the log integral gives a sum over set partitions $\mathcal P$ of the labels,
$$
 \partial_{v_1}\cdots\partial_{v_p}\log I_b
                =\sum_{\mathcal P}\operatorname{cum}_\nu
                   \big(\partial_{v_C}L:C\in\mathcal P\big).
$$
This identity follows by taking the coefficient of the product of $p$ distinct square-zero indeterminates in the log of the normalized moment generating function. A nonzero block uses only one observed link since the observed links occur in separate factors. Each derivative in that block is bounded by $C_p b$, and after subtracting its stationary value has $L^q$ norm at most $P_{p,q}\sqrt b$ for fixed finite $q$, by the same argument as in §2. A one-block term can occur only at diameter zero.

In a term with at least two arguments subtract the stationary values, which does not change the cumulant, and divide each argument by $\sqrt b$. Separate the distinct marked sites in two groups at distance at least the diameter divided by $p-1$, if it is positive. Indeed the graph joining pairs at strictly smaller distances cannot connect a pair at full diameter. The mixed cumulant of the two groups made independent vanishes. In the partition formula for the difference, telescope the products of moments. A moment using both groups differs from its independent counterpart by the covariance of the two products. Bound it by (1) and Hölder using the fixed higher moment estimates. All other moments have polynomial bounds. Absorb the bounded stencil radii into the prefactor. For diameter zero apply Hölder alone. This proves (4).

The powers of $b$ in (4) need not be optimal at higher orders. Its important feature is the spatial exponential independent of $b$ at fixed $N$. Combining this with local asymptotics gives [bounds on differentiated remainders](WILSON_COARSE_DERIVATIVES.md).

## 4. Separation from a landing estimate

Equations (1)–(3) are estimates on the fine-given-coarse system. To apply (3) in a two-scale argument for the original Wilson law, one would still need a bound for the *law of the observations* and control of outputs not covered by the curvature condition. A per-site upper bound on the frequency of exceptional outputs would not imply simultaneous admissibility on an arbitrarily large torus. None of these claims uses an identification with a specific continuum reconstruction or imports a uniform spectral bound on the coarse law.

