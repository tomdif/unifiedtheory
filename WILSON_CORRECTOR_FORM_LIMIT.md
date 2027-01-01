# Convergence of the spin forms with finite divergence penalty

27 December 2026 · Proof for review · [Spin cell problem](WILSON_SPIN_CELL_PROBLEM.md) · [Coefficients](WILSON_SPIN_COEFFICIENTS.md) · [Exact constraint](WILSON_HORIZONTAL_RECOVERY.md)

## 1. Statement

Use the conventions of [the expansion §1](WILSON_SPIN_EXPANSION.md#1-ordinary-finite-differences-and-scaling), with $mh\to L>0$, $h=b^{-1/2}$, the same periods and surrounding gauge, in $d=3$ or $4$. Let $\Omega=(0,L)^d$ with normalized measure $dz/L^d$. Along a selected deterministic sequence with the empirical limits, view $f_i(x)$ as a cell constant on the initial cell, zero when the bond is missing. Put $q_{\ell i}=\delta_\ell f_i/h$ on the zero extension, including all bonds touching its support. Let $1\le\tau<\infty$ be fixed.

Fields with $\|f\|^2$ bounded and $bH_{\tau,U}(f)$ bounded above are precompact in $L^2$ in these frames. For any converging subsequence with limit $v$ one has $v\in H^1_0(\Omega;(\mathbb R^3)^d)$ and
$$
 \boxed{\displaystyle
    \liminf bH_{\tau,U}(f)\ge
        \mathcal H_\tau(v)=
      \int_\Omega\big[|\nabla v|^2+(\tau-1)|\operatorname{div}v|^2
                                     +\mu_\tau |v|^2\big]\,\frac{dz}{L^d}.} \tag{1}
$$
The divergence is taken in the $d$ directions for each color. There are converging fields with equality in the limit for every domain element. Recovery is linear on any fixed finite-dimensional space of smooth compactly supported tests. All statements hold with the same sample subsequence for any fixed finite penalty.

## 2. Orthogonal decomposition for ordinary differences

Work with the ordinary infinite-lattice gradient projection $P$ from [the cell problem §1](WILSON_SPIN_CELL_PROBLEM.md#1-fields-linear-in-the-limiting-gaussian), acting on square-summable arrays, retaining the weight $m^{-d}$. Use zero extension outside the lifted region and identify the whole lattice with cells of side $L/m$. For the link field $f$ let
$$
       Y=W f,\qquad
       U_b=P Y,\qquad r_b=R f-J U_b,\qquad V_b=P J^* r_b .
$$
Here the coefficients $W,R$ are the actual ones in [the expansion](WILSON_SPIN_EXPANSION.md#2-coefficients), and $JY=-\sum_i S_i^*Y_{ii}$. Thus $Pq=q$ and $Jq=q_0$. These are exact identities on the lifted lattice. The subscript $b$ on $U_b$ here denotes a projected coefficient applied to a field, distinct from the underlying link configuration $U$.

By [the lower control (4)](WILSON_SPIN_EXPANSION.md#4-uniform-lower-control) the field $q$ is bounded in norm. The compactness assertion follows by (3) there and the zero extension. Indeed $q\rightharpoonup-\nabla v$ by summation by parts and $(L/m)/h\to1$, so the extended limit is $H^1$ with support in the closed cube. This gives the zero trace. Also $f\to v$ strongly in every $L^p$, $2\le p<4$.

We will use
$$
 \begin{aligned}
    U_b,\ r_b,\ V_b &\rightharpoonup0 \quad\text{in }L^2,\\
    \|U_b\|^2&\longrightarrow\int_\Omega
                     \mathbb E |(U v(z))(0)|^2\,dz/L^d,\\
    \|r_b\|^2&\longrightarrow\int_\Omega
                     \mathbb E |(r v(z))(0)|^2\,dz/L^d .               \tag{2}
 \end{aligned}
$$
On the right $U,r$ are the **Gaussian maps** in the cell problem. Likewise the average of $C_x(f_x)$ tends to $\int \bar C(v)$ with the same normalization. This last assertion follows by the weak $L^{16}$ convergence of quadratic coefficients and strong $L^{32/15}$ convergence of $f$.

## 3. Justifying the projections without a low-frequency assumption

For a fixed finite convolution $T$, its action on $Y$ has the same limiting norm as applying $T$ to the Gaussian coefficients and freezing $v$ at each continuum point before integrating. Its weak limit is zero. This holds jointly for finite sums involving $R f$ as well. To see it, first use $f_x$ equal to the center samples of a smooth compactly supported deterministic test, so each fixed shift changes the test by $O(h)$. Then apply [the empirical linear and quadratic laws](WILSON_TRANSVERSE_APPROXIMATION.md#3-deterministic-consequences-on-selected-samples). Approximate the general limiting $v$ by these tests in $L^{32/15}$ and use the strong convergence to $v$. The operator norms of the fixed convolution are finite and the coefficient $L^{32}$ norms bounded. Pairing against smooth tests proves the weak claim, extended by the norm bound. This also handles all fixed shifts of sites near the support boundary.

For $P$ itself use
$$
        \|(P-P_k)Y\|\le\|(I-\Delta/16)^k Y\| .
$$
This is immediate on Fourier fibers from $P_k=p_k P$. The right side is a **fixed finite convolution** for each $k$. Its limiting squared norm vanishes as $k\to\infty$ by dominated convergence on the spectral density of the centered linear Gaussian coefficients, which has no atom at zero. Hence $P_kY$ approximates $U_b$ in the iterated limit in norm. The same is true for $r_b$ with $P$ so replaced. For $V_b$ first approximate the inner $r_b$ by such a fixed convolution expression at fixed tolerance. The exterior $P J^*$ is bounded, and the same tail estimate applies to $J^*$ times the fixed expression. This proves (2) and the weak limits, with no restriction on how $f$ was chosen from the sample. In particular the estimates control possible contributions from the part of a projected list lying outside the cube.

## 4. Lower bound

With $\alpha=1-\tau^{-1}$ write $q'=q+U_b+\alpha V_b$. The same complete square as in [the cell identity §2](WILSON_SPIN_CELL_PROBLEM.md#2-completing-the-square) applies **exactly to the array terms** of [the expansion (2)](WILSON_SPIN_EXPANSION.md#3-expansion-with-a-relative-error), since $JPJ^*=I$, $Jq=q_0$ and $Pq=q$. It gives
$$
 bH_{\tau,U}(f)=
   \|q'\|^2+(\tau-1)\|Jq'\|^2+
     m^{-d}\sum_x C_x(f_x)-\|U_b\|^2+\alpha\|r_b\|^2+o(1).
$$
By (2) the last three main terms tend to $\mu_\tau\int_\Omega |v|^2\,dz/L^d$. The first two are weakly lower semicontinuous with limits of the arrays equal to $-\nabla v$ and $\operatorname{div}v$, respectively. For the latter use the formula for $J$ and translation continuity of fixed tests. This proves (1).

## 5. Recovery including an approximately horizontal trial

Take $v$ smooth and compactly supported and put
$$
                  f_x=v(z_x)+h(l_k)_x v(z_x) .                       \tag{3}
$$
Here $l_k$ is the [local trial filter §3](WILSON_SPIN_CELL_PROBLEM.md#3-local-trial-functions) evaluated with the actual coefficients and fixed $k$. The same construction applies for $\tau=\infty$ with $\alpha=1$. For sufficiently large $b$ all these fields are internal. The sampled $l_k$ have bounded $L^{32}$ norm at fixed $k$, so the trials converge in $L^2$ to $v$. Their $q$ is the ordinary scaled difference of the sampled $v$ plus $(\delta l_k)_x v(z_x)$ up to a norm error $O_k(h)$ by the product rule. Likewise $q_0$ is the ordinary scaled divergence of the sampled $v$ plus $(J\delta l_k)_x v(z_x)$ with an $O_k(h)$ error. In $W f$ and $R f$ one may use the sampled $v$ at the same cost in norm.

All the cross terms between smooth derivatives and centered linear coefficients therefore vanish in the limit, while products of two such coefficients give their Gaussian expectations by §3. The limiting energy at fixed $k$ for finite $\tau$ equals the two continuum derivative costs plus the integral of [the cell objective (4)](WILSON_SPIN_CELL_PROBLEM.md#2-completing-the-square) at $Y=(\delta l_k)v(z)$. Let $k$ increase to infinity. The approximation property in the cell problem gives exactly $\mathcal H_\tau(v)$. Choose a sufficiently slow diagonal and use polarization on any fixed smooth span. Density and diagonals give recovery on the domain.

For $\alpha=1$ and $\operatorname{div}v=0$ the same calculation with $H_{1,U}$ and the squared norm of $h^{-1}B_U f$ gives along a diagonal
$$
 \begin{aligned}
       b H_{1,U}(f)&\longrightarrow
              \int_\Omega(|\nabla v|^2+\mu_\infty |v|^2)\,dz/L^d,\\
                         \|h^{-1} B_U f\|&\longrightarrow0 .           \tag{4}
 \end{aligned}
$$
Indeed $J\delta l_k+R\to0$ in Gaussian mean square and the minimizing cell field now obeys the zero-divergence constraint. The sequence has bounded ordinary scaled differences by (4) of the expansion. These limits are again simultaneous on any fixed finite-dimensional span. Formula (4) is the starting point for the [exact recovery construction](WILSON_HORIZONTAL_RECOVERY.md).
