# A logarithmic test for posterior samples on spatial patches

31 December 2026 (New York) · Conditional reduction for review · [Observation](WILSON_POSTERIOR_RESPONSE.md) · [Initial interval](WILSON_POSTERIOR_WINDOW.md) · [Finite checks](scripts/check_wilson_posterior_patches.py) · [Record](data/wilson_posterior_patches.json)

## 1. A necessary obstruction if the trace stays above one

Take the periodic four-dimensional Wilson model and ordinary observation $O_s=\sqrt{s}\, Z+G$ of the [response calculation](WILSON_POSTERIOR_RESPONSE.md#1-what-the-response-measures). Use the same $Q,z,v,\nu$, $Z=X+Y$, $S=(2N)^3$ and unit feature $\Psi$ there. Assume $z(N/4)=O(1)$ at each fixed physical reference. Write $X_j$ for the spatial cut at time $j$, with the original untransported links. Choose any integer $8\le L\le N/4$. Set
$$
     \tau=L/N,\qquad \Phi=\Psi(X_L),\qquad
     D(s)=\mathbb E\|\Phi-\mathbb E[\Phi\mid O_s]\|^2 .
$$
Use the spatial patch readings $M_i(s)$ in §2 below and stack them in edge order as $M(s)$. Define
$$
 \begin{aligned}
   K_s(h)&=\operatorname{Cov}(M(s)\mid O_s=h),\\
   k_s(h)&=\|K_s(h)\|_{\rm op},\\
   T_\tau(k_s)&=\inf_{a\ge0}
                  \left[a+\tau^{-1}\mathbb E(k_s(O_s)-a)_+\right].
 \end{aligned}
$$
The last quantity averages the largest $\tau$ fraction of the values, with fractional atoms allowed. This uses the true output law at each strength. For $0\le u\le b$ the following bound holds with a constant independent of $L$ and the partition,
$$
 \boxed{\displaystyle
 \frac{z(N)-1}{z(N)}
 \le V_\Phi(u)+C\tau\exp\left(\int_u^b T_\tau(k_s)\,ds\right),}
                                                                    \tag{1}
$$
where $V_\Phi(u)=\mathbb E\|\mathbb E[\Phi\mid O_u]-\mathbb E\Phi\|^2$. This term vanishes at $u=0$. Under the additional [window hypotheses](WILSON_POSTERIOR_WINDOW.md#1-a-power-bound-on-the-response), it is $o(1)$ for $u=\tfrac12 N^{-.734}$.

Thus along any subsequence with $z(N)-1$ bounded below by a positive number, and either of these choices of $u$ with its stated inputs, **every** such patch test satisfies
$$
             \int_u^b T_{L/N}(k_s)\,ds
                         \ge \log(N/L)-O(1).                       \tag{2}
$$
For $L=o(N)$ an upper bound by $(1-\delta)\log(N/L)$ with fixed $\delta>0$ would imply $z(N)-1=o(1)$. Even a divergent integral can meet that sufficient condition. This criterion is stronger than the desired trace allowance. The [inverse bound](WILSON_PATCH_NECESSITY.md#1-the-logarithmic-deficit-would-force-triviality) shows why it would preclude nontriviality at a fixed positive physical size under the stated extraction hypotheses. A fixed additive saving can remain possible. See also the [ordinary shared walls](WILSON_POSTERIOR_WALLS.md) and the [open strip test](WILSON_MIDPOINT_TRACE.md), which retains a fixed trace allowance with a different prior.

## 2. What is measured on a patch

Partition the $3S$ positively oriented spatial edge slots into disjoint cores $E_i$ by root position, for example cubes of side $\lfloor L/8\rfloor$ with shorter terminal pieces. In the full space-time lattice take a patch of free links around each core. One choice is all links with both endpoints in the spatial enlargement by $\lfloor L/4\rfloor$ sites in maximum distance and in times $[-\lfloor L/2\rfloor,\lfloor L/2\rfloor]$. This includes the links in $Z_{E_i}$ and leaves $X_L$ outside. Different patches can overlap.

At fixed observation $h$ the posterior density relative to the Wilson law is proportional to
$$
  \prod_e\exp\{\sqrt{s}\,h_e\cdot Z_e-s|Z_e|^2/2\}.
$$
Each factor uses just its two spatial and two temporal links. Thus the conditional law on the free links given the exterior and $h$ uses only Wilson plaquettes and observation factors meeting the patch. Write $B_i$ for the exterior links in these factors and plaquettes. Define $M_i(s)$ to be the mean of $Z_{E_i}$ in this local conditional integral with wall $B_i$ and observation $h$. When evaluating $K_s(h)$, draw all walls from **one common posterior sample**. Equivalently for two independent full posterior samples at $h$,
$$
       K_s(h)=\tfrac12\mathbb E[(M-M')(M-M')^\top\mid h].
$$
The cross terms between patches are part of the test. One upper bound on $k_s$ is $\max_i\sum_j\|(K_s)_{ij}\|_{\rm op}$ in the core blocks, by the symmetric matrix row sum bound. Moreover replacing $M$ by its conditional mean given $(O_s,X_L)$ only reduces $K_s$ in operator order and preserves the proof below.

The important identity is
$$
  \operatorname{Cov}(\Phi,Z\mid O_s)=\operatorname{Cov}(\Phi,M\mid O_s).
                                                                    \tag{3}
$$
Condition separately for each core on all its exterior links and $O_s$. The exterior includes $\Phi$ and the conditional mean of the core is $M_i$. This proves each column of (3) even with overlapping patch interiors. The test measures dependence on the random walls. Small variance inside each fixed-wall patch by itself gives no upper bound in (2).

## 3. Lag error and the logarithm

First $D(b)\le C L/N$. To check the lag contribution let $P_L$ be the ring law of $(X_0,X_L)$ and let $R_L$ have density $v(x)Q^L(x,y)v(y)$ relative to cut Haar. The same [diagonal and entropy comparison](WILSON_INTERIOR_CONTINUATION.md#3-entropy-of-the-marked-pair-relative-to-a-one-step-measure) gives
$$
 \begin{aligned}
 D_{\rm KL}(P_L\Vert R_L)&\le\log z(N-L)-\log z(N),\\
 \int (1-J)dR_L&\le 1-z(N+L)/z(N),
 \quad J(x,y)=\langle\Psi(x),\Psi(y)\rangle .
 \end{aligned}
$$
Indeed the likelihood ratio is $Q^{N-L}(x,y)/(z(N)v(x)v(y))$, controlled by the geometric mean of its diagonal values and Jensen in either marginal. The second formula follows by the trace identity for $J$. Both upper bounds are at most $2(L/N)(\log z(N/2)-\log z(N))$ by convexity of $\log z$ and $1-e^{-x}\le x$. Since $R_L(1)\le1$, the entropy inequality at unit strength for $0\le1-J\le1$ now gives
$$
  \mathbb E\|\Psi(X_L)-\Psi(X_0)\|^2
     \le 4e(L/N)(\log z(N/2)-\log z(N)).
$$
Use the predictor of $\Psi(X_0)$ from $O_b$ with error $O(1/N)$ in [the endpoint estimate](WILSON_POSTERIOR_RESPONSE.md#4-recovering-the-bounded-feature-under-the-ordinary-law). The squared triangle inequality yields the asserted bound for $D(b)$.

At each $h$ put $d_s(h)=1-\|\mathbb E[\Phi\mid h]\|^2\in[0,1]$, with mean $D(s)$. By conditional Cauchy–Schwarz on each Hilbert coordinate, maximizing over a unit direction on the $M$ side for each coordinate separately,
$$
 \|\operatorname{Cov}(\Phi,M\mid h)\|_{\rm HS}^2\le d_s(h) k_s(h).
$$
The [Gaussian differentiation identity](WILSON_POSTERIOR_RESPONSE.md#2-a-fixed-prior-identity) and (3) therefore give, whenever $D(s)\ge\tau$,
$$
  -D'(s)\le\mathbb E[d_s k_s]
           \le a D(s)+\mathbb E(k_s-a)_+
           \le D(s)\big[a+\tau^{-1}\mathbb E(k_s-a)_+\big].
$$
Take the infimum in $a$. Integrating the resulting inequality for $\log\max(D(s),\tau)$ yields
$$
        D(u)\le \max(D(b),\tau)\exp\left(\int_u^b T_\tau(k_s)\,ds\right).
$$
Finally $D(u)+V_\Phi(u)=1-\langle v,Q^Nv\rangle/z(N)$ by stationarity, and $\langle v,Q^Nv\rangle\le1$. This proves (1).

## 4. A finite check

~~~sh
OPENBLAS_NUM_THREADS=1 VECLIB_MAXIMUM_THREADS=1 python3 -B -W error scripts/check_wilson_posterior_patches.py | diff -u data/wilson_posterior_patches.json -
~~~

The script uses a finite sign chain with overlapping conditional patches and a scalar-valued hidden signal. It tests the columnwise identity, the operator estimate, the upper-tail average with fractional atoms, and the convex trace estimate. It gives no Wilson upper bound.
