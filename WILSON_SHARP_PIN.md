# A sharpened compact pin for the Wilson bridge

[Gemini Route C, Wave 4, §1](mass_gap_swarm_20261221/route_c_crossover/WAVE4_GAUGE_BRIDGE_AND_CLUSTER.md) · [Original ambient bridge](external/yang_mills/WilsonBrownianBridgeAndSpatialSweep.txt) · [Neutral dynamical target](../yang_mills_mass_gap/circle/plaquette_gap_20261211/physical/neutral/target.md)

For the compact pin of Route C, an auxiliary observation gives a two-scale variance comparison without estimating the posterior score covariance or the derivative of the blocking map. The cost is a Poincaré inequality for a **different coarse marginal**. Section 6 gives the resulting finite transfer estimate. Section 7 shows why direct products of many bounded radial factors can make the remaining conditional estimate as difficult as the original one.

## 1. Exact kernel and statement

Let $X$ have a probability law $p$, let $m$ be the number of coarse edges and take $h_j=h_j(X)\in\mathbb R^4$ with $|h_j|\le K$ almost surely for every $j$. On the round unit three-sphere use probability Haar $dv$, the product metric on its powers and the Laplacian $\Delta=\operatorname{div}\nabla$ with nonpositive spectrum. Write
$$
 k_h(v)=\frac{e^{h\cdot v}}{Z_1(|h|)},\qquad
 Z_1(r)=\int e^{r v_1}\,dv=\frac{2 I_1(r)}r,\qquad Z_1(0)=1.
$$
The normalizer follows by expanding the integral against the density $(2/\pi)\sqrt{1-v_1^2}$ on $[-1,1]$. The original conditional law is $\prod_j k_{h_j(X)}(v_j)\,dv_j$. In [Route C (1.1a)–(1.1b)](mass_gap_swarm_20261221/route_c_crossover/WAVE4_GAUGE_BRIDGE_AND_CLUSTER.md) this means
$$
 h_j(X)=\kappa\sum_{\gamma\in\Gamma_j} w_\gamma
         \prod_{e\in\gamma}\chi_c(X_e),\qquad
 \chi_c(x)=\frac{x}{\sqrt{1+c|x|^2}},\qquad c>0 .
$$
Products are ordered quaternions with conjugation for reverse links. One valid bound is
$$
                 K_*=\max_j\kappa\sum_{\gamma\in\Gamma_j}
                                      |w_\gamma|c^{-|\gamma|/2}.    \tag{1}
$$
It need not be uniform in the blocking length.

Fix $\tau>0$ and define a second observation $W$ given $X$ by independent coordinates with densities
$$
               s_h=(1-\tau\Delta)^2 k_h,\qquad
               0<\tau\le\frac{1}{2(1+K)^2}.
$$
Let $\mu$ be the resulting marginal of $W$. Let $\Lambda$ bound its Poincaré constant on the applicable invariant functions, in the convention
$$
                  \operatorname{Var}_\mu u\le
                          \Lambda\int\sum_j|\nabla_j u|^2\,d\mu .
$$
The required symmetry compatibility is stated in §4. With no symmetry imposed use the full Poincaré inequality. For every square-integrable $f(X)$ in the specified class,
$$
 \boxed{\displaystyle
      \operatorname{Var}_p f
       \le \left(1+\frac{\Lambda}{2\tau}\right)
                          \mathbb E\operatorname{Var}(f(X)\mid V).} \tag{2}
$$
The conditional law on the right uses the original normalized kernel $k$. In particular the largest displayed choice of $\tau$ gives $1+(1+K)^2\Lambda$. The smaller choice $\tau=1/[64(1+K)^2]$ gives $1+32(1+K)^2\Lambda$ with its own marginal $\mu$. Changing $\tau$ can also change $\Lambda$.

## 2. Positivity and exact recovery

Put $H=|h|$, $z=h\cdot v$, $u=H^2-z^2$ and $a=u-3z$. On the unit sphere $\Delta z=-3z$ and $|\nabla z|^2=u$ by tangential projection. Hence
$$
 \frac{\Delta k_h}{k_h}=a,\qquad
 \frac{\Delta^2 k_h}{k_h}=a^2+\Delta a+2\nabla a\cdot\nabla z
                         =a^2+6z^2+9z-(4z+8)u .
$$
Thus $s_h/(\tau^2 k_h)=(\tau^{-1}-a)^2+6z^2+9z-(4z+8)u$. Since $a\le K^2+3K<2(1+K)^2$, it suffices to lower-bound this expression at $\tau^{-1}=2(1+K)^2$. For $z\ge0$ it is at least
$$
 (K^2+4K+2)^2-(4K+8)K^2
                        =K^4+4K^3+12K^2+16K+4 .
$$
For $z<0$ use $6z^2+9z\ge-27/8$ to get the lower bound
$$
 (K^2+K+2)^2-27/8-8K^2
                         =K^4+K(2K^2-3K+4)+5/8>0 .
$$
Each density is therefore strictly positive. Its integral is one since the integral of a Laplacian is zero. These formulas have no singularity at $h=0$.

Use the heat operators $P_t=e^{t\Delta}$ and the Markov operator
$$
 Q_1 g=\int_0^\infty P_t g\,\frac{t e^{-t/\tau}}{\tau^2}\,dt,
 \qquad Q=Q_1^{\otimes m}.
$$
One can construct all the required heat operators first on restrictions of real polynomials. Spaces of bounded degree are stable under $\Delta$, which is the sum of the squares of the three infinitesimal left multiplications by imaginary quaternion units. Those vector fields form an orthonormal frame and their individual flows are unit-speed geodesics. The matrix exponential preserves constants and positivity by the minimum principle on the sphere. Indeed adding $\epsilon(1+t)$ to a solution starting nonnegative precludes a first zero, by the sign of $\partial_t-\Delta$ there. This yields contractions on continuous functions by uniform polynomial approximation, with probability kernels by positive representation. Integration by parts gives self-adjointness on Haar and the heat operators commute with isometries.

On a polynomial eigenfunction with $\Delta g=-\lambda g$ the Gamma integral gives $Q_1g=(1+\tau\lambda)^{-2}g$. Orthogonal diagonalization on each finite polynomial space and integration by parts twice therefore give
$$
                  \int s_h Q_1g\,dv=\int k_h g\,dv .
$$
Uniform approximation proves the identity for continuous tests and hence equality of the probability laws. So one may sample $X\to W\to V$, evolving each coordinate of $W$ for an **independent** Gamma time of shape two and scale $\tau$. This exactly recovers the conditional law of $V$ given $X$.

## 3. A gradient bound without an edge count

First take real polynomial tests. Write $\operatorname{Var}_{Q_w}g=Q(g^2)(w)-(Qg(w))^2$. We will use
$$
              \sum_j|\nabla_j Qg(w)|^2
                         \le\frac1{2\tau}\operatorname{Var}_{Q_w}g. \tag{3}
$$
For a single sphere each frame derivative commutes with $P_t$ because the corresponding flow consists of isometries. Differentiating $P_{t-r}((P_rg)^2)$ in $r$ and applying Jensen to the three derivatives gives
$$
 P_t(g^2)-(P_tg)^2
    =2\int_0^t P_{t-r}|\nabla P_rg|^2\,dr
    \ge 2t|\nabla P_tg|^2 .
$$
For $T$ of the above Gamma law, $\mathbb E(1/T)=1/\tau$. Weighted Cauchy–Schwarz yields
$$
 |\nabla Q_1 g|^2
   \le \mathbb E[(2T)^{-1}]\,\mathbb E[2T|\nabla P_Tg|^2]
   \le \frac1{2\tau}\big(Q_1(g^2)-(Q_1g)^2\big).
$$
The last bound uses Jensen over the time variable.

At fixed $w$ average $g$ over all coordinates of $V$ except $V_j$ under the product law $Q_w$, obtaining $g_j(v_j)$. When differentiating in $w_j$ this averaging involves only $w_{-j}$. The one-coordinate bound thus gives $|\nabla_jQg|^2\le(2\tau)^{-1}\operatorname{Var}_{Q_w}(g_j)$. The centered $g_j$ are orthogonal projections of $g-Qg(w)$ onto mutually orthogonal subspaces of $L^2(Q_w)$, by independence. Their squared norms sum to at most the full variance. This proves (3).

## 4. Invariant tests and duality

Assume a compact symmetry group preserves $p$ and acts on the coarse records by coordinate isometries and permutations, with $h$ transforming by the same orthogonal maps and permutations. For a coarse symmetry it suffices to have a compatible symmetry of $p$ lifting it and preserving $f$. Then the two conditional densities are equivariant, $Q$ commutes with these symmetries, and $g(V)=\mathbb E[f(X)\mid V]$ is invariant. At fixed finite $m,K$ the conditional integrals defining $g$ are continuous in $v$ by dominated convergence, with strictly positive denominator. This permits uniform approximation by invariant polynomials by averaging approximants over the coarse group.

For Route C the coarse vertex gauges lift to fine vertex gauges by prescribing their values at the coarse representatives. Quaternion left and right unit multiplications preserve the round metric. To use only the **neutral** coarse inequality one also needs covariance under flat center flips. For example, all paths contributing to any one coarse bond can be chosen to differ from its embedded straight path by homologically trivial loops modulo two, and the embedded coarse torus can carry the same three generating flips. Then the sign accumulated on each such path is the same, and the induced signs give the coarse flips up to vertex signs. Vertex covariance alone does not imply this for paths of different winding. Without a center lift one can still use the coarse inequality on all gauge-invariant functions.

Let $\nu$ be the marginal of $V$. For an invariant polynomial $g$ the Poincaré inequality on $\mu$ and (3) give
$$
 \operatorname{Var}_\mu(Qg)
 \le C\left(\operatorname{Var}_\nu g-\operatorname{Var}_\mu(Qg)\right),
 \qquad C=\Lambda/(2\tau).
$$
This integrated inequality passes to invariant continuous functions by uniform approximation. Center $f$ and take $g=\mathbb E[f\mid V]$. Then
$$
 \|g\|_\nu^2=\mathbb E[f(X)g(V)]
           =\mathbb E[f(X)Qg(W)]
           \le \|f\|_p \sqrt{C/(1+C)}\,\|g\|_\nu .
$$
The second equality uses the recovered Markov coupling. Subtract the resulting bound on $\|g\|^2$ from $\|f\|^2$ by total variance to prove (2). The proof applies separately to the real and imaginary parts of complex tests.

## 5. The two estimates still needed

For the bridge law $p_s$ at a single time $s$ one sufficient input is an averaged conditional estimate on the original pin,
$$
 \mathbb E\operatorname{Var}(f(X_s)\mid V)
             \le A_s\int |\nabla_X f|^2\,dp_s .                   \tag{4}
$$
The gradient here is ambient Euclidean. The second input is $\Lambda_s$ for the sharpened marginal, in the round product metric. Together these bound the ambient invariant Poincaré constant by
$$
                    B_s=A_s[1+\Lambda_s/(2\tau_s)] .              \tag{5}
$$
No Jacobian of the path product or posterior covariance norm enters (5). A uniform fine conditional bound on functions invariant under the subgroup fixing the coarse representatives implies (4). More generally if the conditional Poincaré constants are $a_s(V)$, a sufficient bound is $\mathbb E[a_s(V)\mid X_s]\le A_s$ almost surely by the tower property. Their unweighted average alone does not justify pulling them outside an integral with a variable gradient.

Both inputs must have the stated scale and volume dependence. The sharpened marginal has a positive smooth density at fixed finite $m,K$, so ordinary compact Poincaré comparison gives a finite constant. Comparing its maximum and minimum can cost exponentially in $m$. Positive Ricci curvature of the underlying product does not give a uniform bound on the Hessian of the negative log density. An estimate for the original coarse marginal $\nu$ also requires a comparison before it can be used for $\mu$.

## 6. From the bridge to a tick energy

We include the transfer step to specify the scale. Use the [ambient interpolation](external/yang_mills/WilsonBrownianBridgeAndSpatialSweep.txt) on the $n^3$ spatial torus, $n\ge3$, $M=3n^3$. On product Haar write $w(U)=\exp(-bS_{\rm sp}(U)/2)$ for the spatial Wilson weight split in half, and
$$
 G_t(x,y)=\left(\frac{b}{2\pi t}\right)^{2M}
                    e^{-b|x-y|^2/(2t)},\qquad x,y\in\mathbb R^{4M}.
$$
Restricted to unit link endpoints the transfer $wG_1 w$ has precisely the temporal Wilson factor up to a constant, since $|U_e-U'_e|^2/2=1-U_e\cdot U'_e$. On invariant states this temporal-gauge representative gives the gauge-projected transfer. It is positive semidefinite by Gaussian convolution in the ambient space. Take its positive unit Perron vector $\psi$, eigenvalue $\lambda_0$, and put
$$
 \pi=\psi^2\,dU,\qquad P f=(\lambda_0\psi)^{-1}(wG_1w)(\psi f),
 \qquad L_t(x)=\int G_t(x,U)w(U)\psi(U)\,dU .
$$
The strictly positive kernel gives a simple top eigenvalue, so the Perron vector is invariant under gauges and flat center flips. In stationarity insert a Gaussian bridge between endpoints $U,U'$ of one tick. Its intermediate point $X_s$ given those endpoints has independent scalar noises of variance $s(1-s)/b$ about $(1-s)U+sU'$. Gaussian convolution gives
$$
 dp_s(x)=\lambda_0^{-1}L_s(x)L_{1-s}(x)\,dx,\qquad
 u_s(x)=\mathbb E[f(U')\mid X_s=x]
       =\frac{\int G_{1-s}(x,U')w(U')\psi(U')f(U')\,dU'}{L_{1-s}(x)} .
$$
This is the law used in (4). The functions $u_s$ inherit the symmetries of $f$.

For bounded centered $f$, write $F(s)=\int u_s^2\,dp_s$. On compact interior time intervals,
$$
                        F'(s)=b^{-1}\int|\nabla u_s|^2\,dp_s .
$$
Indeed $L_s$ solves the forward heat equation of diffusivity $1/(2b)$, and $R=L_{1-s}$ and $Ru_s$ solve its backward version. Thus $\partial_s(Ru_s^2)=-(2b)^{-1}\Delta(Ru_s^2)+b^{-1}R|\nabla u_s|^2$. Integrate against $L_s/\lambda_0$ and cancel the Laplacians. Integration by parts is justified by Gaussian tails and bounded endpoint coordinates, which bound the first two derivatives of the posterior ratio on these time intervals by differentiating its exponential tilt. By the conditional Markov property and Jensen,
$$
                      \|Pf\|_\pi^2\le F(s)\le\|f\|_\pi^2 .
$$
Hence (5) on any measurable set of bridge times $J\subset(0,1)$ gives $F'\ge \mathbf1_J F/(bB_s)$, with the right side interpreted as zero off $J$. Integrate on interior intervals and exhaust $(0,1)$. Bounded centered invariant functions are dense by truncation, so for the first excited tick energy in that symmetry sector,
$$
 \boxed{\displaystyle
 \gamma=-\log\|P|_{\mathbf1^\perp}\|
                \ \ge\ \frac1{2b}\int_J\frac{ds}{A_s[1+\Lambda_s/(2\tau_s)]}.} \tag{6}
$$
Here the norm is taken within the sector specified above. It is enough to prove (4) on the particular posteriors $u_s$ used in the differential inequality. Physical energies at temporal mesh $a_{\rm time}$ divide (6) by $a_{\rm time}$. Control at only one time, for example $s=1/2$, supplies no integral bound without further estimates.

For the [neutral target N21](../yang_mills_mass_gap/circle/plaquette_gap_20261211/physical/neutral/target.md), set $c_*=3\pi^2/11$. Consider any nontrivial closed interval $I\subset(c_*,c_*+\epsilon_0)$, $8\mid n$ and $(\log n)/b\in I$. Suppose uniformly on these cubes $|J|\ge e^{-\zeta b-o(b)}$, $A_s\le e^{(c_*+\alpha)b+o(b)}/b$, $1+K_s\le e^{\xi b+o(b)}$ and $1+\Lambda_s\le e^{\eta b+o(b)}$ on $J$, with nonnegative losses. Use $\tau_s=1/[2(1+K_s)^2]$. Then
$$
 \liminf_{b\to\infty}\ \min_{8\mid n,\;(\log n)/b\in I}
   \frac{\log(n\gamma_b^0(n))}{b}
      \ge \inf I-c_*-\alpha-\eta-2\xi-\zeta .                    \tag{7}
$$
A strictly positive right hand side for every such $I$ would suffice for N21. This is a tradeoff on the actual laws, with the interval quantifiers essential. Neither these estimates nor the other pressure, comparison and reconstruction hypotheses for a continuum conclusion follow from the pin identity.

## 7. A limitation of long direct path products

Consider a single application of (1) to the ambient bridge at $L=e^{c_* b+o(b)}$ with every contributing path of length at least $L$. Suppose
$$
 \log n=O(b),\qquad c\le e^{o(b)},\qquad
                   m K_*=o(L^\rho)\quad\text{for some }0<\rho<1 .
$$
For example, with $c=1$, bounded sums of absolute weights and $\kappa=e^{o(b)}$, this covers $m=O((n/L)^3)$ when $(\log n)/b\le c_*+\delta$ and $3\delta<c_*$. The following comparison is uniform in $0<s<1$ and over all square-integrable readings:
$$
 \boxed{\displaystyle
  (1-o(1))\operatorname{Var}_{p_s}f
       \le \mathbb E\operatorname{Var}(f(X_s)\mid V)
       \le \operatorname{Var}_{p_s}f .}                            \tag{8}
$$
In particular in this regime a uniform proof of (4) would already amount to essentially the desired ambient variance estimate.

To see this, put $R=L^{\rho/2}$. Given the bridge endpoints every link has mean of norm at most one and scalar covariance at most $1/(4b)$. A union bound over the $4M$ scalar noises gives
$$
                 p_s(\max_e|X_e|>R)\le C n^3 e^{-c_0 b L^\rho}
$$
for an absolute $c_0>0$. On the complementary event each factor has norm at most $c^{-1/2}(1+1/(cR^2))^{-1/2}$. Thus
$$
 \sum_j|h_j(X_s)|\le m K_*\,(1+1/(cL^\rho))^{-L/2}=o(1),
$$
since $L\log(1+1/(cL^\rho))\ge L^{1-\rho-o(1)}$. No independence along a path is required. At all other configurations $\sum_j|h_j|\le mK_*$. The conditional product density $k_X(v)$ lies between $\exp(\pm 2\sum_j|h_j|)$ since $e^{-H}\le Z_1(H)\le e^H$. Hence
$$
 \mathbb E\int(k_X-1)^2\,dv
        \le o(1)+C n^3\exp(4mK_*-c_0 bL^\rho)=o(1).
$$
The marginal density $\bar k(v)=\mathbb E k_X(v)$ is at least $1/2$ uniformly for large $b$ by the good event. For centered $f$, Cauchy–Schwarz therefore gives
$$
 \operatorname{Var}(\mathbb E[f\mid V])
   =\int\frac{|\mathbb E[f(k_X-1)]|^2}{\bar k(v)}\,dv
   \le 2\operatorname{Var}(f)\,\mathbb E\int(k_X-1)^2\,dv .
$$
Total variance proves (8), including rare readings. For nonnegative weights the envelope (1) is the actual supremum on the ambient space, by taking all links large and positive real. Other normalizations, growing $c$, shorter products or different block maps can lie outside this obstruction. The [two-slice estimate](WILSON_BRIDGE_PATHS.md) also treats unit directions with long paths satisfying an ordering condition. The [nine-path estimate](WILSON_SYM9_ATTENUATION.md) covers nonlinear iteration without intermediate normalization.
