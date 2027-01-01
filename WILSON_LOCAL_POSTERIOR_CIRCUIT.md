# One local random map for all finer levels

27 December 2026 (New York) · Conditional proof for review · [Seed conditioning](WILSON_SEED_CONDITIONING.md) · [Omission consequences](WILSON_POSTERIOR_INFLUENCE.md)

## 1. Statement

Use [the actual history and the volume comparison](WILSON_SEED_CONDITIONING.md#1-the-conditioning-that-can-be-added). Fix a sufficiently high $h<N$ with side $P D_h$ at level $h$. For a fixed $\delta>0$ take $P\ge 10(1+\delta)$, $h$ large enough depending on $\delta$, and $Y=U_h$. There is a random map
$$
              (\widetilde U_i,\widetilde{\rm tags}_i)_{h<i\le N}
                              =\Psi(Y,\omega)
$$
using independent uniform random variables $\omega$ independent of $Y$. Assign each uniform to one physical point of the periodic cube. Every output uses only $Y$ and uniforms within physical maximum distance $\delta$ of its location. This is a deterministic bound on which arguments can be read. The map uses the true marginal kernels of [the one-step construction](WILSON_SEED_CONDITIONING.md#3-sixteen-sampling-stages-for-one-step) and need not be translation equivariant.

For **any** physical cube $C$ of radius $R$, let $Z_C$ be the restriction of all requested levels above $h$ and their step tags to $C$, with the analogous simulated record $\widetilde Z_C$. It is permissible to request the entire list there. Then
$$
   \boxed{\displaystyle
   \big\|\mathcal L(Y,Z_C)-\mathcal L(Y,\widetilde Z_C)\big\|_{\rm TV}
     \le C_\delta (1+R)^4
                   \exp(-c\,\delta D_h/b_h^{80}).}                  \tag{1}
$$
Constants are independent of $N,P$. In particular the **same map** works for any bounded number of subsequent observations chosen within the cube without knowing them when the sampler is specified. At fixed physical $R,\delta$ the bound goes to zero as $h\to\infty$ uniformly at arbitrary finer depths. It may exceed one for a very large cube, and we claim no volume-free global TV estimate.

Only the uniforms are independent in the input. The full law of the coarser field $Y$ is retained. This distinction prevents inferring a mass gap from (1) alone.

## 2. Constructing a consistent step

At step $i$ choose a cyclic partition with each side interval of length between $2d_i$ and $4d_i$ and an even number of intervals per axis, as in [the one-step proof](WILSON_SEED_CONDITIONING.md#3-sixteen-sampling-stages-for-one-step). For example take the largest even count at most the side divided by $2d_i$ and balance the lengths by rounding. The sides below are sufficiently large. Implement that circuit on the **whole** torus, with one fresh uniform per cell. Reconstruct every output after the last color.

To bound the error on an output set, include the entire cells touched by its reconstruction reads. Recursively include all entire earlier-color cells read by any included kernel. This closure is deterministic, with depth at most sixteen. Every cell included lies within $100d_i$ coarser sites of the projected target. In the restricted list use the same whole cells and their original kernels. Indeed the closure includes all the earlier arguments of those kernels. Applying the chain-rule estimate to this list costs at most $C$ times its site count times $e^{-c d_i/b_i^{80}}$. The restriction therefore incurs a **local** cost even when the full circuit is run. Using the total number of cells on the torus in this step would be too expensive.

## 3. Costs across the entire history

Choose
$$
        u_i=D_{i-1}/D_h,\qquad
        d_i=\lfloor c_0 \delta D_h\sqrt{u_i}\rfloor,\qquad i>h .
$$
Since $u_i\ge3^{i-1-h}$ and $b_i\le C(b_h+\log u_i)$, for fixed $\delta$ and $h$ sufficiently high these are large compared with the polylogarithmic halos at every step. The coarser side exceeds $20 d_i$. All projection and rounding costs are covered if we enlarge the constant 100 above to 200. Choose $c_0>0$ so small that
$$
     \sum_{i>h}\frac{200 d_i}{D_{i-1}}
            \le200c_0\delta\sum_{k\ge0}3^{-k/2}<\delta .
$$
This gives the asserted locality through every level. The uniform for a cell may be assigned to any central site of that cell.

Replace the reverse kernels in order $N,N-1,\ldots,h+1$, retaining $Y$ and the requested records. At each replacement the true coarser law is still present. By the Markov property of the sampled history the estimate comparing the two kernels jointly with their own input is unchanged if one includes the earlier coarse history. Already replaced finer maps use only the required local output restriction and independent uniforms. Thus the estimate from §2 can be summed with site counts at most $C_\delta(1+R)^4 D_{i-1}^4$ at step $i$. In particular each count covers the entire list of coarser reads arriving from higher requests, not just the current restriction to $C$.

For some fixed $C$ one has $b_i^{80}\le C b_h^{80}u_i^{1/4}$. With $X=\delta D_h/b_h^{80}$, the total TV error is bounded by
$$
 C_\delta (1+R)^4 D_h^4 \sum_{i>h} u_i^4 e^{-c X u_i^{1/4}}
          \le C'_\delta(1+R)^4 e^{-c' X}.
$$
For the last inequality absorb the polynomial into half the exponent, using $D_h/b_h^{80}\gg\log D_h$ and $u_i\ge1$, then sum the geometric-scale tail using $u_i\ge3^{i-1-h}$. This proves (1). The same proof allows a union of cubes with the sum of the individual volume factors. All estimates are in the actual sampled law with the same physical calendar.

## 4. Macroscopic domains

For a fixed high $h$ and fixed read radius $\delta$, no further volume assumption entered the proof. If the calendar and the region grow together, the estimates still hold when $\delta\le P/10$, $\delta D_h$ dominates the read radii and $\delta D_h/b_h^{80}$ dominates $\log D_h$. Explicitly the pre-sum volume factor can instead be taken to be $C(1+R+\delta)^4$. For instance on a fixed fraction of the torus one can allow a read radius proportional to $b_h^{80}\log(PD_h)/D_h$ with a sufficiently large coefficient, while keeping the resulting TV bound below any chosen inverse power of $PD_h$ where this radius fits. The full posterior across all requested levels can be used in such a comparison.

By sampling once and then applying any number of deterministic observables, all observables on a fixed region are coupled with this one TV error. This differs from making a fresh conditional sample for each reading and then inferring properties of their joint law.
