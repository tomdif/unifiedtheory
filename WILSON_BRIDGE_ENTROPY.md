# An entropy estimate for the Wilson bridge and the short-clock test

[Ambient Wilson interpolation](external/yang_mills/WilsonBrownianBridgeAndSpatialSweep.txt) · [Gemini compact pin](mass_gap_swarm_20261221/route_c_crossover/WAVE4_GAUGE_BRIDGE_AND_CLUSTER.md) · [Sharpened pin](WILSON_SHARP_PIN.md) · [One-cube criterion](WILSON_THIN_CLOCK.md) · [Checks](scripts/wilson_bridge_entropy.py)

The trace can be estimated directly on the interpolated Wilson step. An observation may retain a **bounded amount** of information, even if that part of the field never relaxes. Only the information remaining after the observation needs a derivative estimate. The exact statements are (3) and (6). The scale-dependent bounds proposed in §4 remain open.

## 1. Square a propagated kernel

Use $b>0$, a periodic spatial cube with $V=n^3$ sites and $3V$ spatial links, and the ordinary time transfer. In temporal gauge let $P$ be the unprojected Doob transition on $\pi=h^2dU$, with the positive Perron vector $h$ normalized in Haar $L^2$. Let $\Pi$ average local vertex gauges. Then $Q=\Pi P=P\Pi$ is the Markov transfer for the ordinary trace, including **all** electric sectors. Write
$$
 z(t)=\operatorname{Tr}Q^t,\qquad y_k=\log z(2k),\qquad k\ge1 .
$$
The temporal Gaussian on quaternions gives the Wilson temporal weight up to a scalar. The projection is required on the periodic trace. The unprojected kernel is used only inside the following interpolation.

For a stationary one-step pair $U_0,U_1$ of $P$ and independent standard Gaussian $G$ in $4\cdot3V$ real coordinates let
$$
 X_s=(1-s)U_0+sU_1+\sqrt{s(1-s)/b}\,G,\qquad p_s=\operatorname{Law}(X_s).
$$
Use the [Brownian bridge coupling in $s$](external/yang_mills/WilsonBrownianBridgeAndSpatialSweep.txt) for differentiation. With kernels relative to $\pi$, put
$$
 g_y(U)=Q^k(U,y),\qquad u_s(x,y)=\mathbb E[g_y(U_1)\mid X_s=x],\qquad
 A_s=\int u_s^2\,dp_s\,d\pi .
$$
The operator $u_s:L^2(\pi)\to L^2(p_s)$ is a composition of contractions preserving constants. Its norm is one, it has nonnegative kernel and $A_s\ge1$. By the endpoint identities, $P Q^k=Q^{k+1}$ and the bridge martingale isometry,
$$
 A_0=z(2k+2),\qquad A_1=z(2k),\qquad
 b A'_s=\int|\nabla_x u_s|^2\,dp_s\,d\pi .                       \tag{1}
$$
Indeed, conditionally on the inserted coordinate, the two path segments are independent. The conditional mean solves the backward equation with diffusivity $1/b$, so its mean square increases at the rate on the right divided by $b$. Integrate the isometry over $y$ by nonnegativity. The endpoint kernels at finite volume are bounded and continuous. At the midpoint the endpoints are conditionally independent copies, hence $A_{1/2}=\operatorname{Tr}(Q^k P Q^k)=z(2k+1)$.

## 2. Information under the squared kernel

Define the probability law
$$
             dq_s(x,y)=A_s^{-1}u_s(x,y)^2\,p_s(dx)\pi(dy).
$$
All information quantities below use this law, in nats. Its marginals generally differ from the reference measures. The square root of the joint density has operator norm $1/\sqrt{A_s}$. Testing on the square roots of the two marginal densities and applying Jensen under $q_s$ gives
$$
             e^{-I_{q_s}(X;Y)/2}
       \le \int \sqrt{dq_s\,d(q_{s,X}\otimes q_{s,Y})}
       \le A_s^{-1/2}.                                           \tag{2}
$$
In fact $A_s^{-1/2}$ is the maximum affinity against **any** product law, attained by $p_s\otimes\pi$. A singular part cannot increase the supremum.

Choose any observation $W$ sampled from $T_s(dw\mid x)$ independently of $Y$ conditionally on $X$. It can depend on $k$. Write $\omega_s(dx,dw)=p_s(dx)T_s(dw\mid x)$, and $\operatorname{Ent}_{\nu} f=\int f\log(f/\int f\,d\nu)\,d\nu$. Then
$$
 \boxed{\displaystyle
   \log A_s\le I_{q_s}(W;Y)+ I_{q_s}(X;Y\mid W)
   \le I_{q_s}(W;Y)+
    \frac{\int\operatorname{Ent}_{\omega_s(dx\mid w)}(u_s(x,y)^2)
                       \,\omega_s(dw)\pi(dy)}{A_s}.}             \tag{3}
$$
The first sum equals $I_{q_s}(X;Y)$. The fraction is the mean divergence of $q_s(dx\mid w,y)$ from $\omega_s(dx\mid w)$. Splitting the density ratio through $q_s(dx\mid w)$ gives the conditional mutual information plus a nonnegative mean divergence. This explains which measure enters each term.

For a finite code the first term costs at most the log of its cardinality. For the [compact pin](WILSON_SHARP_PIN.md#1-exact-kernel-and-statement) with $m$ edges and $|h_j|\le K$ it costs at most
$$
                     m\left[C+\tfrac32\log(1+K)\right].          \tag{4}
$$
Indeed the normalizer for $e^{h\cdot v}$ on the unit three-sphere is at least $c\,e^{|h|}(1+|h|)^{-3/2}$ by integrating the cap of radius $(1+|h|)^{-1/2}$ about its maximizer. Bound $I(W;Y)$ by $I(W;X)$ and then by the mean divergence of the channel from product Haar. The actual information can be much smaller. No Poincaré constant of the observation marginal enters (3).

## 3. Exact one-step estimate

For each $k$ fix a positive-length interval $J\subset(0,1)$ and write $\langle\cdot\rangle_J$ for the uniform average. A sufficient input with $D_k,d_k\ge0$ is
$$
 \left\langle I_{q_s}(X;Y\mid W)\right\rangle_J
 \le d_k+D_k\left\langle
     A_s^{-1}\int|\nabla_x u_s|^2\,dp_s\,d\pi\right\rangle_J .     \tag{5}
$$
One may use the upper bound in (3) on the left, for example by a defective logarithmic Sobolev inequality only for these columns and averaged over the observations. No supremum over pinned configurations is needed. Define
$$
 B_k=d_k+\langle I_{q_s}(W;Y)\rangle_J,\qquad \tau_k=bD_k/|J|.
$$
Integrate (3), use $\log A_s\ge y_{k+1}$ and integrate $(\log A_s)'$ in (1). This gives
$$
 \boxed{\displaystyle
   (1+\tau_k)y_{k+1}\le B_k+\tau_k y_k .}                       \tag{6}
$$
The difference $\log A_{\sup J}-\log A_{\inf J}$ is bounded by $y_k-y_{k+1}$. In particular $B_k$ is an additive allowance for persistent information. This differs from forcing all coarse fluctuations to relax.

There is also an estimate requiring only conditional **variance** when the observation has at most $N_k$ values. Put
$$
 R_s=A_s^{-1}\int\operatorname{Var}_{\omega_s(dx\mid w)}
                  (u_s(x,y))\,\omega_s(dw)\pi(dy).
$$
The operator obtained by conditional expectation of $u_s$ on $W$ has rank at most $N_k$ and norm at most one. Its squared Hilbert–Schmidt norm is $(1-R_s)A_s$. Hence
$$
                      y_{k+1}\le\log N_k-\log(1-R_s).            \tag{7}
$$
A positive retained fraction at one time suffices when $N_k$ is bounded. If $\langle R_s\rangle_J\le\tau_k(y_k-y_{k+1})$, averaging the inequality $1-N_k e^{-y_{k+1}}\le R_s$ gives a second test. Replacing (5) by a variance estimate in (6) without the logarithmic correction is unjustified.

## 4. A scale-dependent sufficient estimate

There is an elementary starting bound $y_1\le12 bV$ for $n\ge4$. After dropping a scalar the temporal-gauge kernel with half the spatial price on each end lies in $[0,1]$, also after gauge averaging. Its squared Hilbert–Schmidt norm in Haar is at most one. The $3V$ temporal and $3V$ spatial plaquettes (counting the half weights) each have mean price $b$ under independent Haar endpoints. Jensen on the constant test therefore gives Perron eigenvalue at least $e^{-6bV}$. Dividing the squared norm by its square proves the bound.

Suppose for $1\le k<k_0$ that (5) holds with
$$
  \tau_k\le k/16,\qquad B_k\le B+ M V/(k+1)^3.
$$
Then
$$
            y_{k_0}\le B+\frac{16 M V}{9 k_0^3}
                             +\frac{12 b V}{k_0^4}.              \tag{8}
$$
Indeed insert the same upper bound at $k$ into (6). For $p=3,4$,
$k[(1+1/k)^p-1]\le2^p-1$ by binomial expansion. The slack for the $k^{-3}$ term is at least $1-7/16=9/16$ and that for $k^{-4}$ at least $1-15/16$. This proves the induction including the initial term.

For $k_0\le k<r$ suppose instead $B_k\le B'$ and $\tau_k\le T$. Iterating the positive part of $y_k-B'$ gives
$$
 y_r\le B'+\left(B+\frac{16M V}{9 k_0^3}+\frac{12 bV}{k_0^4}\right)
                              e^{-(r-k_0)/(1+T)}.               \tag{9}
$$
For example choose $k_0=\lceil D\rceil$, $n/D\to L_j\to\infty$, $r=\lfloor n/(2\sqrt{L_j})\rfloor$. If $b=O(D)$, the constants $B,M,B'$ are uniform and $(r-k_0)/(1+T)\ge3\log(n/k_0)$, then (9) is bounded uniformly. The clock $s=2r$ satisfies the [one-cube test](WILSON_THIN_CLOCK.md#1-the-test) since $s/n\to0$ as $j\to\infty$. The interval after $k_0$ thus allows $T$ to grow with the physical size.

A weaker qualitative alternative retains $\tau_k\le k/16$ for all $k$ and takes $B_k\le B+M(k/D)V/(k+1)^3$ with $M$ bounded, nonnegative and tending to zero at infinity. For any $R>1$ split at $k_0=\lceil RD\rceil$. Apply (8) with $\sup M$ up to $k_0$. Restart the induction there with $\sup_{u\ge R}M(u)$ and initial remainder $(y_{k_0}-B)_+(k_0/r)^4$. For $r=\lfloor S D\rfloor$, $S>2R$, this gives
$$
       (y_r-B)_+\frac{r^3}{V}
   \le \frac{16}{9}\sup_{u\ge R}M(u)
      +\frac{16\sup M}{9}\frac{k_0}{r}+\frac{12b}{r}.             \tag{10}
$$
Assume $b=O(D)$ and the estimates uniform in the larger spatial cubes. Take $S$ large after $R$, then let $n/r$ grow sufficiently slowly that the right side times $(n/r)^3$ stays bounded. This supplies (2) of the one-cube test with $s=2r$. All physical lengths can be fixed before refinement at each index.

The bounds (5) with these budgets are the missing input. The [local description of a cut](WILSON_CUT_LOCALITY.md) controls small boxes under the original Wilson law. Its error grows with the number of patches, and it cannot simply be transferred to the tilted law $q_s$. The [long-path bound](WILSON_BRIDGE_PATHS.md#4-removing-the-observation-cost-from-the-trace-recurrence) can remove the observation count from this recurrence. The [nine-path obstruction](WILSON_SYM9_ATTENUATION.md) cautions against using a nearly uninformative observation to claim a small residual in (5).

Run `python3 -B scripts/wilson_bridge_entropy.py` for the [record](data/wilson_bridge_entropy.json). The checks use discrete Markov kernels and exact recurrence algebra. They do not sample Wilson fields or verify (5) along refinement.
