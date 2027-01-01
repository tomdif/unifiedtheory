# Testing a force correction at two separated endpoints

28 December 2026 · Analytic argument for review · [One-patch test](WILSON_LOCAL_FORCE_COMPATIBILITY.md) · [Anchor application](WILSON_ANCHOR_OBSTRUCTION.md)

## 1. A necessary transport equation

Use the link frames, skew matrix $B$ and integration formula (1) of [the local test](WILSON_LOCAL_FORCE_COMPATIBILITY.md#1-sampling-many-remote-sites), in particular $\|B_{kl}\|\le C(1+|x_k-x_l|)^{-2}$ and both slots supported inside the working ball. Fix a unit axis at the marked root. Use the same selecting weights $|f_i|^2/F$ satisfying (2) there. Write $\mathcal D$ for the normalized expected squared distance of the proposed velocity $Z$ to the affine set of gauge velocities with this prescribed root axis.

For each marked link let there be $N\to\infty$ deterministic paths in the working ball, sampled uniformly after sampling root and field. Use $\mathbb E_*$ for this joint expectation. Their positive constants below are uniform. Assume the following.

* All paths have length at most $m=o(\beta)$ and their endpoint separations tend uniformly to infinity. They lie at distances between $c r$ and $C r$ from the root, with $r\ge\beta$. Each path has at most $C(1+d)$ traversals in any ball of radius $d$. Shortest paths on the cover have this property.
* The two endpoint lists separately have bounded multiplicity. Each link occurs at most $C m$ times among all paths, counting traversals.
* The proposed squared distance satisfies
$$
                       (\beta+m^2)r^2\mathcal D/N\longrightarrow0.  \tag{1}
$$

At either endpoint $u$ choose a positive link based there. Use the **same** convention as in the local test to express the one-plaquette stencil around this slot in the common frame at $u$, via fixed short paths. Let $K=d^*d$ be the scalar curl Hessian in link slots. Define $D_u$ as the diagonal three-by-three block of $K B K$ for this slot in that common frame. Only the local stencil of $B$ enters. Suppose $D_u$ admits a uniformly bounded smooth skew proxy $A_u$ with $D_u-A_u\to0$ in selected probability at both ends. Assume
$$
      \sup_{U,j}\sum_k(1+|x_j-x_k|)^{-2}|D_k A_u|\le C              \tag{2}
$$
for either proxy. In (2) $D_k$ denotes a configuration derivative. This is a restriction on the proxy, not on the full correction. Products of rotations along boundedly many shortest paths with bounded smooth outer functions satisfy (2).

For a sampled path from $u$ to $v$, write $Q$ for the adjoint of its ordered link product, mapping from the final color frame to the initial one. Then
$$
             \boxed{\displaystyle
                 \mathbb E_*\|A_u-Q A_v Q^\top\|_{\rm HS}^2\to0 .}   \tag{3}
$$
In particular when $A_u=6\operatorname{ad}_{a_u}$ the two effective axes must agree after transport up to a vanishing mean-square error. This comparison uses no estimates on the derivatives of any optimizing gauge parameters.

## 2. A gauge-invariant scalar on the path

Let $X=\sqrt\beta D_l S$ and $X'=\sqrt\beta D_{l'} S$ be the two Wilson forces in the tail frames at the two ends. Set
$$
       Y=Q X',\qquad L=X^\top Y,\qquad
       a=\chi_T(X,Y) X^\top M Y,\qquad M=Q A_v Q^\top-A_u,
$$
where $\chi_T$ is a smooth radial cutoff on the pair of colors, one through radius $T\ge1$ and zero beyond $2T$. The scalar $L$ is exactly gauge invariant even when a tested slot lies on the path. Thus $dL$ annihilates all gauge velocities pointwise. On the support of the cutoff its component derivatives are bounded by $C_T\sqrt\beta$ on the endpoint stencils plus $C_T$ per traversal along the path.

Subtract the same gauge velocity on all $N$ paths for a given field and root. The mean absolute contribution of the two endpoint stencils is at most $C_T\sqrt{\beta r^2\mathcal D/N}$ by their bounded multiplicity and Cauchy–Schwarz. The path terms cost at most $C_T\sqrt{m^2 r^2\mathcal D/N}$, using up to $m$ traversals per path and at most $Cm$ per link over the list. These estimates use the infimum in the distance after summing over paths. It follows that
$$
                        \mathbb E_* a\,dL[Z]=o(1).                 \tag{4}
$$

## 3. The terms that vanish under integration

The endpoint patches are flat in probability. The proof of [local flatness](WILSON_LOCAL_FORCE_COMPATIBILITY.md#2-flat-patches-and-force-statistics-in-the-selecting-law) applies using bounded multiplicity separately at each end. The two normalized endpoint forces $X,X'$ have independent centered Gaussian limits of covariance $6I_3$, independent of the limiting matrices $Q,A_u,A_v$ in every joint subsequential limit. This is the characteristic-function argument of that proof with two stencils. Mixed endpoint derivatives vanish by separation. A derivative of $Q$ in one slot is bounded since each slot is used at most a bounded number of times, and (2) bounds each individual derivative of a proxy. Differentiating any polynomial in the matrices therefore costs $O(1/\sqrt\beta)$ after scaling. In particular $X,Y$ have the same independent Gaussian law conditionally on the limiting matrices.

Apply the exact integration formula to $|f_i|^2a$ and $L$. The derivatives on the selecting density have total contribution bounded by
$$
 \frac{C_T}\beta(\sqrt\beta+m)\frac{\sqrt{\log(2+r)}}r
            \left(\frac1F\sum_{i,k}w_k\|D_k f_i\|^2\right)^{1/2}
                                     =o(1).
$$
In fact each needed row of $B$ has squared sum against $1/w_k$ at most $C\log(2+r)/r^2$ by [the inverse-fourth-power summation](WILSON_GREEN_KERNEL_BOUNDS.md#2-energy-of-the-commutator). Use the triangle inequality on the rows in $D L$, then Cauchy–Schwarz on the derivative of $|f_i|^2$. This bound is uniform even for the longer paths allowed here.

In $\beta^{-1}(D L)^\top B D a$, the parts where both derivatives hit the forces are the main terms. A derivative of $M$ or a transport $Q$ has total norm against each absolute row of $B$ bounded by $C_T$, by (2) and the dyadic inverse-square sum along the path. Thus pairing such a derivative with a force derivative costs $O_T(\beta^{-1/2})$. When neither derivative hits a force, the derivative on $L$ is supported on the path and costs $O_T(m/\beta)$ after the row estimate. Both errors vanish. The terms between the two force stencils themselves vanish by the decay of $B$ and the endpoint separation. These estimates use the cutoff throughout, including its differentiated terms. Fixed-mesh Sobolev approximation is sufficient for the weight.

## 4. Evaluation at the two ends

In the surviving terms use the local derivative limit (6) of [the one-patch test](WILSON_LOCAL_FORCE_COMPATIBILITY.md#2-flat-patches-and-force-statistics-in-the-selecting-law). The two stencil contractions reduce to $D_u$ and $Q D_v Q^\top$. Boundedness for each fixed $T$ allows replacement by the proxies. Along each joint subsequential limit, (4) now gives
$$
    0=\mathbb E_{\rm lim}\big[
       Y^\top A_u\nabla_X a+ X^\top Q A_v Q^\top\nabla_Y a\big] .
$$
Let $T\to\infty$ in the Gaussian limit. The right side becomes
$$
 \begin{aligned}
   &6\,\mathbb E_{\rm lim}
           \operatorname{tr}(A_u M +Q A_v Q^\top M^\top)\\
   &\qquad=6\,\mathbb E_{\rm lim}
             \langle Q A_v Q^\top-A_u,M\rangle_{\rm HS}
            =6\,\mathbb E_{\rm lim}\|M\|_{\rm HS}^2.
 \end{aligned}
$$
This uses skewness and the sign in the original paired-force identity. Since the matrices are bounded, every subsequence has a further limit yielding (3). The transport comparison is proved. At path length comparable to $\beta$, the path-to-path term above is only bounded. No such comparison at that scale follows from the estimates here.
