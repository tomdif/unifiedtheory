# Sharp capacity of a pointwise gauge rotation

29 December 2026 · Analytic result for review · [Earlier lower bound](WILSON_GAUGE_CAPACITY_FLOOR.md) · [Open gauge moments](WILSON_SQUARE_ROOT_GAUGE_MOMENTS.md) · [Response application](WILSON_HALF_POWER_CHARGE.md) · [Checks](scripts/wilson_gauge_moment_checks.py)

## 1. A weighted Green function

Take the ordinary four-dimensional periodic $SU(2)$ Wilson law and fix a root link $i$ with tail zero. Use $\sqrt\beta=O(R)$, periods greater than $4R+8$, and $\beta\to\infty$. Write $w_{ik}=1+\min(|x_k-x_i|^2,R^2)$ for the squared midpoint distances with floor and cap. Define the three-by-three matrix $C_i$ by
$$
      e^\top C_i e=\min_{b_0=e}
             \sum_{k=(y,z)} w_{ik}^{-1}
                            |b_y-\operatorname{Ad}_{U_k} b_z|^2.    \tag{1}
$$
This is an ordinary least-squares minimum over vertex colors. Almost surely there is no covariantly constant nonzero vector, as two plaquettes at the root have no common fixed axis almost surely by absolute continuity. Then $C_i^{-1}$ is the root diagonal block of the inverse weighted covariant Laplacian, by minimizing the quadratic form over the remaining sites.

For every fixed finite $p\ge1$ the claim is
$$
 \boxed{\displaystyle
       \left\| C_i-\frac{4\pi^2}{\log\beta}I_3\right\|_{L^p({\rm op})}
                                     =O_p((\log\beta)^{-2}).}       \tag{2}
$$
In particular $C_i^{-1}-(\log\beta)/(4\pi^2) I_3$ is bounded in probability. No assertion about inverse moments on the exceptional event is needed.

On a different law selecting $i,U$ by the squared color at a critical link on the bounded-above subsequences of [the response estimate (2)](WILSON_HALF_POWER_CHARGE.md#1-the-new-coefficient), we obtain
$$
               (\log\beta) C_i\ \longrightarrow\ 4\pi^2 I_3
                                    \quad\text{in probability}.   \tag{3}
$$
This settles the leading constant left between $4\pi^2$ and $6\pi^2$ in [the earlier pointwise comparison](WILSON_GAUGE_CAPACITY_FLOOR.md#4-consequence-for-the-proof-strategy).

## 2. Separating the outer shell in the lower bound

Let $m\asymp\sqrt\beta$ be a small dyadic fraction of the available radius with $8m+8<R$. More precisely take a power of two comparable to $c\sqrt\beta$ with fixed $c>0$ sufficiently small. Write $E(b)$ for the sum in (1) and $g_y=|b_y|$. Take disjoint edge regions by putting in the outer part all links with at least one endpoint at maximum radius at least $m/16$, and in the inner part all remaining links. Denote their energies by $E_o,E_i$.

Except with probability $C e^{-c' m^4}$ under the ordinary law,
$$
             m^{-4}\sum_{m/8\le |y|_\infty\le 3m/4} g_y^2
                                                    \le C E_o .    \tag{4}
$$
For clarity cover this fixed-ratio closed shell with a bounded number of grid cubes of side comparable to $m$ lying in $m/16<|y|_\infty<m$. In the interior of each use the [two-plaquette test](WILSON_GAUGE_CAPACITY_FLOOR.md#2-many-sites-obstruct-parallel-transport-in-every-color) at a separated grid of $c''m^4$ sites. Two private links per site have independent tilted sphere laws conditionally, including between sites, and the probability of simultaneous obstruction in every color is at least $3/4$ per site. The elementary Bernoulli exponential bound gives the stated probability for a positive fraction of obstructed sites in each cube. It is enough to do this separately in each cube. On those sites summing the two loops gives $\sum g_y^2\le C\beta m^2 E_o$, since the obstruction is of order $1/\sqrt\beta$ and the selected plaquettes have bounded multiplicity. For the rest, the scalar Poincaré inequality bounds squared deviations from the cube mean by $C m^4 E_o$ because $|g_y-g_z|$ is bounded by the covariant difference. The positive fraction bounds the squared mean and gives (4).

Use the [unit flux](WILSON_GAUGE_CAPACITY_FLOOR.md#3-a-discrete-unit-flux) $J$ obtained by integrating $z\psi(|z|/m)/(2\pi^2 |z|^4)$ across dual faces. One can take $\psi$ one up to $1/3$, zero from $1/2$ and smoothly decreasing in between. The divergence is the point source minus $\rho$, a probability spread over the shell in (4) with entries at most $C m^{-4}$. In fact the least maximum radius on the continuum transition is $m/6$, allowing the cell rounding. The flux square in weights $w_{ik}$ is $(\log m)/(2\pi^2)+O(1)$ on the inner part and $O(1)$ on the outer part by the radial sum. Thus for $|e|=1$,
$$
  1=\sum_y\rho_y g_y+\sum_{k=(y,z)}J_k(g_y-g_z)
      \le \sqrt{(\log m)/(2\pi^2)+C}\sqrt{E_i}+C\sqrt{E_o}
      \le \sqrt{(\log m)/(2\pi^2)+C'}\sqrt{E(b)} .                  \tag{5}
$$
The use of disjoint energies in the last Cauchy step keeps the error inside the square root bounded. The bound holds for all assignments at once. It proves the lower side of (2) since $\log m=(\log\beta)/2+O(1)$ and $C_i$ is nonnegative.

## 3. A frame with a cost decreasing towards the root

Use dyadic $s=1,2,\ldots, m$ (successive ratios two). Write $A_s$ for the minimum fourth norm of the link chords on the cube of maximum radius $4s$ about zero. The [cube moment estimate](WILSON_SQUARE_ROOT_GAUGE_MOMENTS.md#1-a-bound-without-logarithms) gives
$$
                         \|A_s\|_{L^p}\le C_p s/\sqrt\beta .        \tag{6}
$$
Use a minimizing gauge $u_s$ on each cube. Set $u_1(0)=1$. Adjust each $u_{2s}$ by constant left multiplication so that on the smaller cube
$$
          \sum_x |u_s(x)-u_{2s}(x)|^2\le C s^4(A_s+A_{2s})^2.       \tag{7}
$$
Indeed the differences of the ratio $u_s u_{2s}^{-1}$ have fourth norm at most $A_s+A_{2s}$. Its squared second norm of differences is at most $C s^2(A_s+A_{2s})^2$. Apply the cube Poincaré inequality to the four real coordinates and replace the mean by the value at a site, at most doubling the total squared deviation by averaging.

Use the linear maps $O_s(x)=\operatorname{Ad}_{u_s(x)^{-1}}$. Blend consecutive maps by linear interpolation on $s\le |x|\le 2s$ in Euclidean radius, starting with $O_s$ and ending with $O_{2s}$. Below one use $O_1$ and immediately beyond $m$ use $O_m$. The resulting maps $B_x$ are contractions with $B_0=I$. On edges whose tail has radius $s\le |y|<2s$, up to $m+1$, one has
$$
   \sum_{k=(y,z)}\|B_y-\operatorname{Ad}_{U_k}B_z\|_{\rm op}^2
      \le C s^2\left(\sum_{s/2\le d\le4s} A_d\right)^2.              \tag{8}
$$
Here sum only over available dyadic indices, and group the innermost links with $s=1$. The part from differences of the frames is bounded by their edge chord norms, using $\|I-\operatorname{Ad}_q\|\le2|1-q|$, then Cauchy. The differences of the interpolation coefficients are at most $C/s$, sum to zero, and multiply differences of adjacent frames controlled by (7). The same reasoning across a dyadic boundary uses the common intermediate frame. No normalization of interpolated matrices is required.

## 4. Upper bound with a bounded error in resistance

Take $\phi$ equal to one through radius one, zero from $m$, and $\log(m/|x|)/\log m$ in between. Use $b_x=\phi(x)B_x e$. Split its covariant difference as the scalar difference times $B_y e$ plus $\phi(z)(B_y-\operatorname{Ad}_{U_k}B_z)e$. The total weighted square of the first part is at most $2\pi^2/\log m+O((\log m)^{-2})$ by [the scalar sum](WILSON_RADIAL_GAUGE_COST.md#3-the-scalar-constant). Its weighted norm on each dyadic annulus is at most $C/\log m$. By (8) the corresponding norm of the second part is at most $C T_s/\log m$, with
$$
           T_s=(1+\log(m/s))\sum_{s/2\le d\le 4s} A_d .
$$
Bounding cross terms on each annulus before summation gives
$$
       e^\top C_i e\le\frac{2\pi^2}{\log m}
                 +\frac{C}{(\log m)^2}\left(1+\sum_s(T_s+T_s^2)\right)
                            \qquad(|e|=1).                          \tag{9}
$$
The parenthesis has uniformly bounded moments of every fixed order. Indeed (6) bounds $\|T_s\|_{2p}$ by $C_p(1+\log(m/s))s/\sqrt\beta$ and the dyadic series is summable. This proves (2) with (5).

For (3) the lower bound follows from the cited selected-root lower bound, or directly from (5) since the $e^{-c'\beta^2}$ failure beats the selection factor $16n/E$ after conditional Bessel. For the upper bound take any fixed $0<\lambda<1/2$ and a gauge of power-small fourth norm on radius $2\beta^\lambda$ in the selected law by [selection (1)](WILSON_SELECTED_SQUARE_ROOT_GAUGE.md#1-the-weighted-estimate), using $2\lambda<p<1$. Use this one frame throughout and the scalar cutoff at $\lfloor\beta^\lambda\rfloor$. The frame contribution to the weighted norm is at most $C(\log\beta)^{1/4}A$, by Cauchy on the sum of the reciprocal squared weights. Thus the scaled upper constant is $2\pi^2/\lambda$. Send $\lambda\uparrow1/2$ to prove (3).

Finally the least-squares orthogonality implies that the trial (9) differs from the exact minimizer in squared weighted covariant derivative norm by exactly its excess energy. This is $O((\log\beta)^{-2})$ in every fixed finite probability norm under the ordinary law. The comparison quantifies a constraint on pointwise rotations. It provides no uniform positive lower mass.

