# Testing a critical Wilson reading against a sparse family of spatial marks

29 December 2026 · Proposed proof for review · [Stress tensor](WILSON_CRITICAL_STRESS_TENSOR.md) · [Potential](WILSON_SCREENED_RIESZ_FIELD.md) · [Application](WILSON_SELECTED_WILSON_APPROXIMATION.md)

## 1. A criterion for avoiding the marks

Use the [critical assumptions](WILSON_CRITICAL_STRESS_TENSOR.md#1-hypotheses-and-formula) on ordinary Wilson tori, with $b=B^2,\ t_B=B^{1/100000},\ S=e^{t_B}$. Suppose the radius of the critical ball satisfies $R\ge S^{200000}$. Its surrounding periods exceed $4R+8$. We use the simultaneous assumptions from that argument, in particular $\log(16V/E)=O(b)$, where $V$ counts sites. Let $K=\lfloor S^{80000}\rfloor$.

Partition the torus by axis-parallel blocks of side lengths between $K$ and $2K$ (independent lengths on each axis). On each block $P$ take finitely many marked centers $y$ with lengths $B^{1/4}\le D_y\le S^{3/2}$ and strengths $q_y\in[0,1]$ depending only on the links in the block. Use the following assumptions with constants uniform over the blocks and other parameters.

* For the vector-valued map $Q_P=(D_y q_y)_{y\in P}$, use Euclidean output norm and the product round metric on all input links. Its Lipschitz constant is at most $B^{91/100}$. Its oscillation and Lipschitz constant on changing **any single** link are at most $B^{-1/10}$.
* For each prescribed block, except on a set of ordinary probability at most $e^{-C_1 b}$,
$$
                      \sum_{y\in P}D_y q_y^2\le S^{70000}.           \tag{1}
$$
Here $C_1$ exceeds the implicit bound on $b^{-1}\log(16V/E)$ by a fixed positive margin. Nothing is assumed about simultaneous independence.

Call the inner half of each block its core. For a link $i$ with tail $x$ in the core, set $m_i$ equal to the maximum of $q_y^2$ over marks in its block with $|x-y|\le D_y$. Else set $m_i=0$, also using zero at an empty maximum. We claim
$$
             \boxed{\displaystyle
             \sum_i\mathbb E\,(a_i^2+|c_i|^2)m_i=o(E).}             \tag{2}
$$
No polynomial rate in the critical spectral and overlap hypotheses is required.

## 2. The spatial vector

On each block use the [simultaneous potential (6)–(7)](WILSON_SCREENED_RIESZ_FIELD.md#3-many-lengths-in-a-single-test) with $L=2K$ and $d=B^{1/4}$. Denote its scalar, vector and symmetric gradient by $H_P,V_P,J_P$. Take a smooth $0\le\zeta_P\le1$ supported inside the block, one on its inner two thirds, with spatial derivatives bounded by $C/K$ and $C/K^2$ through order two. Use
$$
          v(x)=\sum_P\zeta_P(x)V_P(x),\qquad
          J(x)=\sum_P\zeta_P(x)J_P(x) .
$$
Then $|v|\le C K$, $v$ is uniformly Lipschitz in space, $|J|\le C$, and $J$ has spatial derivative bounded by $C/d$. At each position the Lipschitz constants in the **full configuration** of $v$ and $J$ are at most $C\sqrt{\log(2K)} B^{91/100}$ and $C B^{91/100}/d$, respectively. On changing any one link these constants are at most $C\sqrt{\log(2K)} B^{-1/10}=o(1)$ for $v$ and $C B^{-1/10}/d=o(1)$ for $J$. All follow directly from (7) there. The true spatial derivative of $v$ differs from $J$ by $\sum_P V_P(\nabla\zeta_P)^t$. This correction is bounded everywhere and $o(1)$ on the block event (1).

For $x_i$ the midpoint define $v_i$ to be $v(x_i)$ with coordinate $i$ replaced by the identity. This changes the value by $o(1)$ uniformly and ensures it omits that link. For $\delta_{ij}=\min(|x_i-x_j|,R)$ and distinct links, $|v_i-v_j|\le C\delta_{ij}$, since distinct midpoints are uniformly separated and $K\le R$. Its size and $K^2=o(R)$ meet the hypotheses of [the growing moment test](WILSON_GROWING_MOMENT_TEST.md#1-the-estimate) once its conditional variance cost is proved.

## 3. Conditional variance cost

Let $\mathcal P$ denote the distinct noncofacial ordered pairs, including consecutive collinear links. We use
$$
             N=\sum_{\mathcal P}\delta_{ij}^2\|Q_j a_i\|^2=o(E)
$$
by [the critical moment identities](WILSON_CRITICAL_LINK_MOMENTS.md#1-hypotheses-and-conclusion). In particular $\sum_{\mathcal P}\|Q_j a_i\|^2=o(E)$. We show
$$
                \sum_{\mathcal P}\mathbb E\,a_i^2
                              \operatorname{Var}_j v_i=O(E).        \tag{3}
$$
Use the conditional squared Euclidean deviation from the mean for a vector. Only $|x_i-x_j|\le C K$ need be considered, since $v_i$ uses at most one block. For distances bounded by four, use the uniform bound on single-link oscillations and bounded degree.

For the remaining pairs write $r_j=b|\Sigma_j|$ for the conditional tilt from the six staples. We have
$$
  \sum_{4<|x_i-x_j|\le C K}\mathbb E\, a_i^2
                              {\bf1}_{r_j\le B^{19/10}}=o(E).       \tag{4}
$$
Here is the [third-link argument](WILSON_GROWING_ROOT_FLATNESS.md#3-weak-conditional-fields-away-from-the-marked-link) with the required exponents. Take $k$ parallel to $j$ shifted one transverse unit, distinct and noncofacial with $i$, with bounded multiplicity. Set $\tau=B^{-39/40}$ and $G_k=\{|\operatorname{proj}_{U_k^\perp}\Sigma_k|\le\tau\}$. Always $P_k{\bf1}_{G_k^c}\le C B^C e^{-c B^{1/20}}$ by the cap estimate, since $b\tau^2=B^{1/20}$. Also on $r_j\le B^{19/10}$,
$$
                    P_j{\bf1}_{G_k}\le C(1+B^{19/10})\tau^2=o(1).
$$
Indeed one staple at $k$ is an orthogonal image of $U_j$, and the other summands and the projection are fixed given the exterior of $j$. In $U_k^\perp$ take a two-plane perpendicular also to the image of the conditional pole of $U_j$. The image of a round three-sphere coordinate on this disk has uniform density. At radius $s$ in the disk the additional tilt averages on the fiber circle to
$$
           (2\pi)^{-1}\int_0^{2\pi}
                           e^{r_j\sqrt{1-s^2}\cos\theta}\,d\theta
                              \le C e^{r_j}/\sqrt{1+r_j} .
$$
The fiber average is increasing in the nonnegative tilt by the even-power series, and the bound at the maximum follows by a Gaussian length estimate. The normalization on the full sphere is at least $c e^{r_j}(1+r_j)^{-3/2}$ by a spherical cap. Thus the projected density is at most $C(1+r_j)$ and the tested disk radius is $\tau$. Choosing the plane to exclude the tilted axis avoids a power loss.

Split the mass in (4) on $G_k$ and its complement. On $G_k$ use $a_i=P_j a_i+Q_j a_i$ with the squared triangle bound and the small conditional disk probability. The low-tilt event omits $j$, so the first term can be absorbed into the left side. On $G_k^c$ drop the low-tilt requirement and use the same split at $k$. The residuals cost $O(N)$ by bounded multiplicity. The conditional cap error costs $C K^4 B^C e^{-c B^{1/20}}E=o(E)$ since $\log K=O(t_B)$. This proves (4), which pays for the weak tilts in (3) by the uniform single-link oscillation bound.

For the strong tilts use the [one-link tilted estimate](WILSON_LINK_RESOLVENT_COMPARISON.md#2-sharp-tilted-spin-estimate):
$$
      \operatorname{Var}_j v_i\le B^{-19/10} P_j|D_j v_i|^2 .
$$
Here the estimates only concern Lipschitz functions on finite products of spheres, so almost-everywhere derivatives and the Sobolev inequality follow by local smoothing in finitely many charts. To use the full Lipschitz bound at a common field, put $w=|D_j v_i|^2$. We have
$$
       \mathbb E\,a_i^2 P_j w
          \le 2\mathbb E\, a_i^2 w + 3\|w\|_\infty\|Q_j a_i\|^2.
$$
Indeed $P_j a_i^2=(P_j a_i)^2+P_j|Q_j a_i|^2$ and $(P_j a_i)^2\le2a_i^2+2|Q_j a_i|^2$. The single-link derivative is bounded uniformly. For the first term sum the squares in $j$ at the **same** configuration, giving at most $C\log(2K)B^{182/100}$ for each $i$ by the full product Lipschitz bound and the four output components. Since $B^{-19/10}\log(2K) B^{182/100}\to0$, the strong tilts cost $o(E)$. This proves (3).

## 4. Testing the sign

By [the growing moment identity (3)](WILSON_GROWING_MOMENT_TEST.md#1-the-estimate), applied in the four components,
$$
             \sum_{i,j\sim i}\mathbb E\,
                    d_{ij}\cdot(v_j-v_i)\,a_i a_j=o(E).
$$
Undo the replacements of the individual links in $v_i,v_j$ at uniform $o(1)$ cost per multiplier. Integrate the spatial derivative between midpoints. The $\nabla\zeta_P$ term has integrated cost $o(E)$ by (1), since $|a_i|\le2$ and the sum of masses over exceptional blocks at the relevant endpoints costs at most $C V e^{-C_1 b}=o(E)$. A segment meets at most a fixed number of blocks. The remaining derivative can be evaluated at $x_i$ with $O(1/d)$ error by spatial regularity. Hence the left side of [the stress formula (1)](WILSON_CRITICAL_STRESS_TENSOR.md#1-hypotheses-and-formula) is $o(E)$ for the indicated $J$.

Use (7) of the potential construction on its right side with the positive semidefinite matrix $G(x)$ from that formula. This gives
$$
             \sum_{P,x}\mathbb E\,\zeta_P(x)H_P(x)
                                       \operatorname{tr}G(x)=o(E).
$$
Each summand is nonnegative. On the core, $\zeta_P=1$ and $H_P$ dominates a fixed multiple of $m_i$ at the starting vertex. The trace contains half of each squared outgoing color. Thus the $c$ part of (2) follows. For the $a$ part replace $a_i$ by $c_i\cdot\xi_i$ at total squared cost $o(E)$. The multiplier $m_i$ changes by $o(1)$ uniformly on changing link $i$, since the strengths have the stated Lipschitz bound. Freeze its $i$ coordinate, use conditional orthogonality of $\xi_i$, then restore the multiplier. This proves (2).

