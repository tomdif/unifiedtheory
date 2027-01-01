# Paths of the relative Wilson coordinates under conditional diffusion

28 December 2026 (New York) · Proof for review · [Mode comparison](WILSON_CONDITIONAL_GAUSSIAN_DYNAMICS.md) · [Field limit](WILSON_CONDITIONAL_DYNAMIC_LIMIT.md)

## 1. A stationary increment estimate

Use the compact conditional product of free unit three-spheres at any good exterior, with the stationary diffusion $V_t$ of positive generator $\mathfrak L=(m^2/b)L_F$ and gradient form $\Gamma$ of [the smooth readings](WILSON_CONDITIONAL_SLOW_READINGS.md). On this fiber all metric and drift coefficients are smooth and the conditional probability is reversible. For any smooth real $u$ and even integer $p\ge2$,
$$
      \|u(V_t)-u(V_s)\|_{L^p}
          \le C_p |t-s|^{1/2}
                  \|\sqrt{\Gamma(u,u)}\|_{L^p_F}.                   \tag{1}
$$
For clarity, forward on $[s,t]$,
$$
     M_r=u(V_r)-u(V_s)+\int_s^r \mathfrak L u(V_a)\,da
$$
is a martingale with bracket $2\int_s^r \Gamma(u,u)(V_a)\,da$ by the diffusion chain rule. Itô's formula and Hölder give for $a(r)=\mathbb E|M_r|^p$
$$
     a'(r)\le p(p-1) a(r)^{1-2/p}
                       \|\sqrt{\Gamma(u,u)}\|_{L^p_F}^{\,2}.
$$
Integrate after regularizing $a$ by a positive constant and then decreasing the constant to zero. This bounds $\|M_t\|_p$ by the right side of (1). For the reversed stationary path on the same interval the same estimate holds and the terminal expression has the opposite increment with the same drift integral. Subtract and divide by two to prove (1). In particular no bound on the drift norm, which could grow with the lattice dimension, is required.

We also use an elementary continuity estimate on $[0,T_0]$, $T_0<\infty$. For continuous scalar paths satisfying $\|Y_0\|_p\le D$ and $\|Y_t-Y_s\|_p\le D|t-s|^\alpha$, $\alpha>1/p$,
$$
                  \big\|\sup_{0\le t\le T_0}|Y_t|\big\|_p
                                         \le C_{\alpha,p,T_0}D .     \tag{2}
$$
Indeed the norm of the largest dyadic mesh increment at level $j$ is at most $D T_0^\alpha 2^{-j(\alpha-1/p)}$ by bounding the maximum power by the sum. Sum over $j$ and use continuity. The tails of this sum also give a uniform modulus of continuity in probability for a family with bounded $D$ and fixed exponents.

## 2. Persistence of the section for the trajectory

Choose an inner smooth cutoff $\chi_0$ equal to one at $[X]_\beta\le M/2$, zero at $[X]_\beta\ge 2M/3$, and extended by zero off the section as in [the smooth reading construction](WILSON_CONDITIONAL_SLOW_READINGS.md#1-definition). The posterior tail proof at [the mean comparison (2)](WILSON_PINNED_WILSON_MOMENTS.md#2-the-mean-stays-away-from-the-boundary-of-the-section) gives arbitrarily high power decay also at $M/2$ since the final means have segment norm at most $M/4$. Use (1) of [the exterior selection](WILSON_POSTERIOR_MEAN_RESPONSE.md#1-exteriors-and-a-restricted-joint-law) to remove the observation restriction. Consequently both $1-\chi_0$ and $\sqrt{\Gamma(\chi_0,\chi_0)}$ have $O(B^{-\infty})$ norm for every fixed finite $p$. For the latter use that its support is inside the exceptional region and that all gradient bounds of this cutoff are polynomial in $B$. Applying (1) and (2) to $1-\chi_0$ gives
$$
         \Pr\left(\exists t\in[0,T_0]:\chi_0(V_t)\le1/2\right)
                                                    =O(B^{-\infty}).   \tag{3}
$$
On the complementary event the trajectory stays in the chart and the outer cutoff $\chi$ of the mode construction is one at all times. In particular smooth cutoff paths may be used to define the observables on exceptional trajectories while agreeing throughout the interval on all the other trajectories.

## 3. Moments of mode readings

For a unit list $a\in\mathcal H$, the projection $\langle a,\Delta^{1/2}(X-\mathbb E_F X)\rangle$ has bounded $L^p_F$ norm for every fixed $p\ge2$, uniformly in the mode and the good exterior. To see this use the [decomposition (2)](WILSON_POSTERIOR_MEAN_RESPONSE.md#2-response-estimate) in the restricted law. Each centered scalar linear projection of $T$ at fixed $z$, and each centered linear projection of $Z$ in a unit direction, has Gaussian tails by [the convex concentration estimate](WILSON_CONVEX_QUADRATIC_SCORES.md#2-linear-and-quadratic-tests). A centered component of $R_0$ in a unit direction has $L^p$ norm at most $C_p\delta$ by the Lipschitz estimate and Poincaré. In fact for a centered $K$-Lipschitz variable $u$ under Poincaré constant $C$, use
$$
        \mathbb E|u|^{2q}
            \le(\mathbb E|u|^q)^2+C q^2 K^2\mathbb E|u|^{2q-2}
$$
for integer $q\ge2$ and induct from the second moment. The same argument applies to the linear variables. Remove all restrictions with negligible moment errors by polynomial bounds and [the selection estimate](WILSON_POSTERIOR_MEAN_RESPONSE.md#1-exteriors-and-a-restricted-joint-law).

Now use a [discrete normalized mode](WILSON_CONDITIONAL_MAXWELL_MODES.md) of frequency $q$ and any unit transverse polarization $a$, including the single-zero case. Set $u_q=\chi l^{-1}\langle a,X-\mathbb E_F X\rangle$, $l=m+1$. Then uniformly for **all** allowed frequencies,
$$
      \|u_q\|_{L^p_F}\le C_p/|q|,\qquad
         \|\sqrt{\Gamma(u_q,u_q)}\|_{L^p_F}\le C_p (1+|q|).            \tag{4}
$$
Use $l^2 w_q\asymp |q|^2$ for the first. For the second, the proof of [the coordinate derivative bound (2)](WILSON_RELATIVE_GAUGE_RESPONSE.md#2-low-direction-estimate) has at most linear dependence on $m|a|_1$ through the bound on the curl of the product. Before absorbing powers the cost on a unit list relative to $B$ is bounded by $C(1+hM N(1+m |a|_1)+hMm N^{-3/16})$. Here $m |a|_1\le C |q|$. Insert the factor $1/l$, multiply by $m/B$, and use the negligible moment contribution from differentiating the cutoff. These estimates hold also for each direction component in the full component basis by bounded orthogonal combinations of the transverse modes.

