# A chart cutoff with a loss depending on the ratio of two lengths

29 December 2026 · Proposed proof for review · [Bounded oscillations](WILSON_BOUNDED_CURL_TAILS.md) · [Use in finite boxes](WILSON_FINITE_WILSON_CHARTS.md)

## 1. Estimate

Use $B=\sqrt b$, $t_B=B^{1/100000}$, $N=\lceil t_B^4\rceil$, $S=e^{t_B}$ and the [growing-order iteration](WILSON_UNIFORM_JOINT_ITERATION.md#1-setup) on an open cube of side $L\le S^3$. Take the ordinary Wilson law on its internal links, with arbitrary exterior pins. On a rooted Coulomb chart with scaled logs $a$ use a smooth cutoff $0\le\chi\le1$ supported where the scaled sup norms of $a$ and the canonical primitive $T_{\rm op}^*a$ are both at most $A\le B^{1/10}$. Require
$$
          |\partial_v\chi|\le C L\|v\|_\infty {\bf1}_{\chi<1}
                                                                     \tag{1}
$$
in linear log coordinates for ambient vector $v$. This is possible with thresholds separated by a fixed sufficiently large constant. Use the maximum of the absolute scalar components smoothed by $\kappa^{-1}\log\sum_i e^{\kappa z_i}$ including both signs of every component, with $\kappa=C\log(2L)$. It differs from the maximum by at most one for suitable $C$. Its directional derivative is a convex combination, and the absolute row sums of $T_{\rm op}^*$ are at most $C L$ by [the open kernel estimates](WILSON_COULOMB_PATCH_MOMENTS.md#2-open-grid-operators). Fixed factors comparing scalar and color norms can be included in the threshold gaps. The cutoffs used below have power-separated thresholds and are extended by zero beyond the smooth chart.

Write $H=2^T\ge r=2^t\ge1$ with the usual $C(N+1)^2 H$ margins, and assume $A(r/H)^3\le C$. Consider two faces $f,f'$ of the same orientation with displacement of length at most $C r$. Put
$$
               Z(x)=r^2((d M_t x)_f-(d M_t x)_{f'})
$$
in an individual color. For $1\le z\le B^{1/4}$ we claim
$$
       \boxed{\displaystyle
        \Pr(\chi=1,\ |Z(a)|\ge z)
            \le C e^{-c z^2}+e^{-t_B^3/2}
                    + C B^2(L/r)\Pr(\chi<1).}                      \tag{2}
$$
In particular if $L/r$ is bounded by a fixed power of $B$, there is no factor $e^{C t_B}$ on the prior failure probability. No bound on that probability is assumed at this step.

## 2. The differentiated cutoff term

Use the [logistic heat test](WILSON_BOUNDED_CURL_TAILS.md) at time $s\in[0,T]$, $u=2^s$, with $\alpha=\epsilon z$ in its definition. The only change needed in that proof is the cost of one cutoff derivative, both for the direct term and in every earlier force iteration. The test row is $h_s'(Z(Y_s)) Z\dot C_s$ with $|h_s'|\le\alpha$. For a deterministic spatial vector $v$ write
$$
           A_u(v)=\max_{0\le j\le2} u^j\|\nabla^j v\|_\infty .
$$
Then
$$
       A_u((Z\dot C_s)^t)\le
         C\begin{cases}
            u^2 r^{-3},& u\le r,\\
            r^2 u^{-3},& u\ge r.
           \end{cases}                                             \tag{3}
$$
For the first bound put the differences on $r^2 d M_t$, with entries $O(r^{-3-j})$, and use the $C u^2$ absolute row sum of $\dot C_s$. For the second put the curl and all the differences on $\dot C_s$ using its $C u^{-3-j}$ entry bound, and use the bounded absolute row sum of $M_t$. These are [the compact filter estimates](WILSON_SMOOTH_LINK_SHELLS.md#2-bounds). Each separate face row satisfies (3), without using the difference between the two faces.

At each differentiated cutoff termination the initial row in (3) passes through a decreasing sequence of the matrices $C'$ of [the earlier transport argument](WILSON_PAST_DERIVATIVE_TRANSPORT.md#2-linear-transport-on-a-path-of-fields). Indeed the force error paired with a test at its own time has no earlier test derivative in (4) of that argument, and neither do the successive inserted matrices. The scalar $h_s'$ is fixed at the latest time and has no spatial label in this product. Thus for this estimate use it only by its bound. After the ordinary substitutions for each pairing and the signs fixed by species, the matrices carry an input of amplitude $A_u$ to an output of at most the same amplitude apart from order costs, by [the tangent estimates (3)](WILSON_TRANSPORTED_ROTATION_BOUNDS.md#2-tangent-estimates). The proof there uses only the smooth input bounds on the chart. It applies uniformly given $a$, with no dependence on the probability of $\chi<1$.

In more detail, for a given input coefficient of the force of order $n$ the shell times its first derivative has output amplitude at length $v\le u$ bounded by
$$
       C v^2 (C(2+n+T))^{256n} v^{-3}(n+1) v A_u(\text{input})
$$
times the product of the remaining slot multipliers, before $B^{-n}$. The $v$ powers cancel. In a chain use the time of the preceding output for $u$ each time. Integrated over all earlier ordered times, the positive orders $m$ have total cost bounded by $B^{-3m/5}$ at each $m$, as in [the uniform count (4)](WILSON_TRANSPORTED_ROTATION_BOUNDS.md#3-uniformity-in-the-degree-and-in-the-number-of-times). There is no end force on these branches. Apply (1) after transport. The direct term obeys the same estimate at order zero.

Consequently the sum of all cutoff derivative terms is bounded in absolute value at each $s$ by
$$
                 C\alpha L A_u((Z\dot C_s)^t)\Pr(\chi<1).
$$
Integrating (3) in $s$ costs $C/r$. In particular it is important here to estimate the cutoff gradient **on the smoothed vector**, rather than by the sum of the absolute entries of the initial row.

## 3. Finishing the tail

For all branches without a cutoff derivative use the unchanged estimates of [the bounded test argument](WILSON_BOUNDED_CURL_TAILS.md). The coefficient of $m(s)=\mathbb E[\chi h_s(Z(Y_s))]$ in the differential bound integrates to at most $C\alpha B^{-1/2}$. The sum of the remaining absolute errors apart from the cutoff costs at most $e^{-t_B^3}$ times a fixed polynomial in $B$ and $L$ by the growing-order iteration. This fits inside $e^{-t_B^3/2}$ after integration and the fixed multiplicative costs. At time $T$ the deterministic argument on the support of $\chi$ is bounded by $C A(r/H)^3$ and the two Gaussian noises have bounded variance. The exponential estimate of that argument gives the first term in (2), for both signs. This proves the claim. All integration by parts uses only transverse interior columns. In particular arbitrary pinned data do not have to be differentiated.

