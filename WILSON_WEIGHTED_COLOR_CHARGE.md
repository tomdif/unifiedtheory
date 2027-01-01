# A weighted lower bound for an adjoint charge in the Wilson update process

28 December 2026 · Analytic proof for review · [Critical color vectors](WILSON_CRITICAL_LINK_COLOR.md) · [Local resolvent comparison](WILSON_LINK_RESOLVENT_COMPARISON.md)

## 1. A necessary intermediate rate

On full four-dimensional Wilson tori take triples $c_i$ transforming by $\operatorname{Ad}$ at the starting vertex of $i$ and invariant under all other vertex gauges. For $R\to\infty$ with periods greater than $4R+8$, use midpoint distances in ticks and put
$$
 w_{ik}=1+\min(|x_i-x_k|^2,R^2),\quad
 C=\sum_i\|c_i\|^2>0,\quad
 \mathcal A=\frac1C\sum_{i,k}w_{ik}\|Q_k c_i\|^2 .
$$
Assume $\beta\to\infty$ and that for every fixed $m$,
$$
     \frac1C\sum_i\mathbb E |c_i|^2\!
                \sum_{p:\operatorname{dist}(p,i)\le m} S_p\to0 .    \tag{1}
$$
Then
$$
                          \boxed{\beta\mathcal A\to\infty.}           \tag{2}
$$
For the coefficients of a gauge-invariant critical reading satisfying [the growth condition](WILSON_CRITICAL_WILSON_FLATNESS.md#1-a-wilson-specific-conclusion-on-large-tori), both (1) and $\mathcal A\to0$ hold. Hence a possible critical mode must have a weighted color update cost tending to zero **more slowly than $1/\beta$**. The single-vertex estimate by itself allowed a bounded value of $\beta\mathcal A$.

## 2. A weighted smoothing inequality at arbitrary coupling

Let $D_k$ be the link gradient in unit $S^3$ metric and $L_k=D_k^*D_k$ with the adjoint in Wilson probability. Write $L=\sum L_k$ and $L_w=\sum w_k L_k$. Suppose $w_k\ge1$ with the ratio of any two cofacial weights at most 3, as for a row of $w_{ik}$ by the triangle inequality. For any scalar or vector $c$ use **one unweighted resolvent**
$$
          t=72\beta,\qquad f=t(L+t)^{-1}c.
$$
Then
$$
    \boxed{\displaystyle
     \|c-f\|^2\le\sum_k w_k\|Q_k c\|^2,\qquad
     \sum_k w_k\|D_k f\|^2\le t\sum_k w_k\|Q_k c\|^2.}              \tag{3}
$$
In particular there is no factor involving the largest weight on the right beyond the actual weighted update costs.

The first estimate follows by spectral calculus from the [unit-mobility comparison](WILSON_LINK_RESOLVENT_COMPARISON.md#1-statement), since $(x/(x+t))^2\le x/(x+14\beta)$. For the second, the mixed integration formula in [the local comparison](WILSON_LINK_RESOLVENT_COMPARISON.md#4-distributing-the-diffusion-over-the-links) gives
$$
        \langle L f,L_w f\rangle\ge
          \sum_k w_k\|L_k f\|^2-36\beta\langle f,L_w f\rangle .
$$
Indeed each ordered cross derivative square has positive weight. The mixed action Hessian costs at most $\beta$ on 18 cofacial neighbors per link and vanishes on the others. Apply $2ab\le a^2+b^2$ with ordered weight $w_k$ and the ratio bound to pay $18(1+3)\beta/2$. Now $Q_k L_k f=L_k f$. Expand the sum of $w_k\|Q_k c-L_k f/t\|^2$ and substitute $c=f+Lf/t$. It gives
$$
 t^2\sum_k w_k\|Q_k c\|^2
       \ge(2t-72\beta)\langle f,L_w f\rangle+\sum_k w_k\|L_k f\|^2 ,
$$
as claimed. Work first on smooth inputs and then by approximation at each finite mesh. The resolvent preserves gauge covariance since $L$ commutes with the isometric action preserving the measure.

## 3. A gauge transformation on many radii

Normalize $C=1$ and suppose along a subsequence that $\beta\mathcal A$ stays bounded. Apply (3) to each $c_i$ with its own row of weights, writing $f_i$ for the result. Then
$$
 \sum_i\|c_i-f_i\|^2\to0,\qquad
 \sum_{i,k}w_{ik}\|D_k f_i\|^2=O(1).
$$
In particular (1) holds also for $f_i$ by boundedness of the fixed sum of prices, and $\sum_i\|f_i\|^2\to1$.

Fix $M>4$ and root at the initial vertex $x$ of $i$. Inside radius $M+2$ use deterministic coordinate paths from $x$ to $y$ with products $P_y$, $P_x=1$. Let $\phi(y)$ equal one within distance one, zero at distance at least $M$ and interpolate linearly in the logarithm of distance. For an orthonormal imaginary quaternion basis vector $e$ use the infinitesimal vertex gauges
$$
                   b_y=\phi(y)\operatorname{Ad}_{P_y^{-1}} e,
$$
zero beyond the support. The corresponding link velocity on $k=(y,z)$ in the initial frame is $v_k=b_y-\operatorname{Ad}_{U_k}b_z$. The derivative of $f_i$ on this velocity equals $[e,f_i]$. Indeed the identity holds for every fixed choice of gauge parameters, and at each field one substitutes the displayed parameters into the linear identity. There is no derivative of the paths in this step. This holds also for the Sobolev representatives by the finitely many generator identities at each mesh.

For fixed $M$ and large $R$, there are constants $C_0$ absolute and $C_M$ depending only on $M$ such that
$$
       \sum_k |v_k|^2/w_{ik}\le C_0/\log M+
                    C_M\sum_{p:\operatorname{dist}(p,i)\le C_M} S_p . \tag{4}
$$
In the common frames the error from a constant color direction along $k$ is at most $2|1-P_y U_k P_z^{-1}|$. Each loop has a fixed finite filling on the cover, so the chord triangle inequality and $|1-U_p|^2=2S_p$ bound the squared errors by the last term. For the scalar cutoff, on shells of integer radius $j$ the number of links is at most $C(1+j)^3$, the difference is at most $C/((1+j)\log M)$ and $w_{ik}\ge c(1+j)^2$. Summing the resulting harmonic series proves (4).

Sum over the three basis vectors, using $\sum_e|[e,f_i]|^2=8|f_i|^2$. Pointwise weighted Cauchy–Schwarz gives
$$
   8|f_i|^2\le
       3\left(C_0/\log M+C_M\sum_{p:\operatorname{dist}(p,i)\le C_M}S_p\right)
                                      \sum_k w_{ik}|D_k f_i|^2.
$$
Restrict to the event that the second term in parentheses is at most $C_0/\log M$. For each fixed $M$ the excluded squared mass summed over $i$ tends to zero by (1) for $f_i$. Thus the lower limit of the summed weighted gradient energy is at least $4\log M/(3C_0)$. This contradicts its common bound as $M\to\infty$ and proves (2). The argument restricts the squared mass before integration and never multiplies an uncontrolled gradient by a small exceptional probability.

## 4. Applying the result to the critical coefficients

For [the coefficient $c_i=P_i(\xi_i a_i)$](WILSON_CRITICAL_LINK_COLOR.md#1-necessary-form-of-the-response), $|c_i|^2\le P_i a_i^2$ by conditional orthogonality. This transfers (1) directly for faces not containing $i$. For incident faces fix small $\epsilon>0$. Mark an exterior of $i$ bad if there exists **no** value of that link making all six incident chords at most $\epsilon$. Since this mark omits $i$, the total squared coefficient on it is $o_\epsilon(E)$ by [energy-weighted flatness](WILSON_CRITICAL_WILSON_FLATNESS.md#1-a-wilson-specific-conclusion-on-large-tori). Otherwise all six unit staples are within $\epsilon$ of one common unit quaternion. Their sum has length at least $6(1-\epsilon)$ and the normalized sum lies within $2\epsilon$ of that quaternion. Sampling $i$ about this pole puts conditional expected price at most $O(\epsilon^2+1/\beta)$ on each incident face. The coefficient is independent of this coordinate. Send $\epsilon$ to zero after refinement and use $C/E\to1$. This proves (1), while [weighted stability (3)](WILSON_CRITICAL_LINK_COLOR.md#3-stability-under-resampling) gives $\mathcal A\to0$.

Taking $M$ comparable to a physical radius without controlling the curvature error in (4) would be unjustified. In particular (2) is compatible with $\mathcal A=\beta^{-1/2}$. A uniform positive lower bound on $\mathcal A$ has not been proved.
