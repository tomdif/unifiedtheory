# A local block comparison with no ambient volume factor

28 December 2026 · Finite Wilson inequality · [Pressure induction](WILSON_CUBE_PRESSURE_INDUCTION.md) · [Using the comparison](WILSON_LOCAL_PREDICTION_FLOOR.md) · [Reflection method](WILSON_PIN_TRANSMISSION.md#2-exponential-moments-for-scattered-local-variables)

## 1. The inequality

Fix the ordinary isotropic Wilson weight, with one common coefficient throughout. For a vector of periods $h=(h_i)_{i=1}^4$ divisible by four let
$$
        F(h)=\log\mathcal Z(h)- f_\infty\prod_i h_i
$$
be the excess above bulk in the common Haar convention. Let all $L_i$ be even with $L_i\ge h_i$. Consider a closed rectangular block with sides $h_i/2$, keeping all its internal links, including tangential links at its ends. Denote its laws on the $L$ and $h$ tori by $\rho$ and $\sigma$ respectively. For every measurable $0\le f\le1$ on the block,
$$
         \boxed{\displaystyle
            \rho f\le \exp[64 F(h)]\,(\sigma f)^{1/16}.}           \tag{1}
$$
This is a finite-lattice estimate. Nothing on its right grows with $L$. It holds for one arbitrary joint mark on the block, regardless of the number of fine links observed. It does not compare full global probability densities. Exact tiling by the reference periods is not required.

## 2. Copying the mark before splitting the torus

In direction $i$ surround the interval of the mark by a padded interval of length $h_i$ with equal margins. Take
$$
        n_i=2^{\lfloor\log_2(L_i/h_i)\rfloor},\quad
        n=\prod_i n_i,\qquad W=\prod_i (L_i/h_i).
$$
Thus $n\le W<16n$. Repeatedly reflect the current list about the right endpoint of its padded interval, doubling until there are $n_i$ marks in this direction. At each doubling the occupied padded span before reflection is at most $L_i/2$. The reflecting plane and its opposite are site planes. The mark product lies in one closed half. Conditional on both boundary planes, the two halves are independent with laws related by reflection. Thus for the current product $G$, Cauchy–Schwarz gives
$$
                  (\mathbb E G)^2\le \mathbb E[G\,\vartheta G].
$$
Include inversion on each reversed link. There is no penalty for the unused portion of the half. Iterate in each direction. The resulting product $G_*$ is on a Cartesian grid of blocks with inter-center gaps at least $h_i$, also across the unused part of the torus. Each is a translated, possibly reflected copy of $f$. We have $(\rho f)^n\le\mathbb E G_*$.

Now successively split each direction by [the joint interval bound](WILSON_INDEPENDENT_CUBE_COMPARISON.md#1-cutting-more-than-one-interval-at-once), using the actual occupied intervals of length $h_i/2$ and gaps at least $h_i/2$. Split all existing components simultaneously. In any one direction the numerator uses traces at clocks at least $h_i$, and transverse periods equal to $h_j$ if already split, $L_j$ otherwise. Shorten the clock to $h_i$. By monotonicity of the log partition per site and the Perron limit in that direction,
$$
      \log Z_{\rm thermal}
            \le F(h)\prod_{j\ \mathrm{still\ transverse\ and\ unsplit}}
                                      (L_j/h_j).
$$
Every occupied interval costs at most this much in the log since the two traces enter with powers $1/2$. Denominators are at least one. The number of occupied intervals across copies is at most the product of the ratios in the previously split and current directions. Bound each log cost by $W F(h)$. Using $G^2\le G$ and weakening the log constants after each square root gives
$$
          (\rho f)^n \le e^{4W F(h)}[(\sigma f)^n]^{1/16}.
$$
The $n$ final laws are independent and the reference action is reflection invariant. Taking the $n$th root gives (1).

## 3. Likelihood, arbitrary buffers and stationary limits

At finite volume the block likelihood $\Lambda$ against $\sigma$ obeys
$$
  \rho\{|\log\Lambda|>b\}
              \le e^{-b}+\exp(64F(h)-b/16).
$$
This follows as in [the collar argument](WILSON_RECTANGULAR_BLOCK_LIKELIHOOD.md#2-comparing-a-small-box-on-a-rounded-rectangle). In particular $D(\rho\Vert\sigma)\le 16(64F(h)+1)$ by integrating the positive tail. For an interval shorter than $h_i/2$, pad that interval inside the mark block and use the same estimate by forgetting. When the collar is needed for an operation, use the full displayed block, not the smaller marginal.

For fixed even spatial periods at least the reference sizes, send the even time period to infinity at fixed mesh. The bound passes to the ordinary stationary Perron cylinder on every finite block by convergence in TV. This follows directly by the one-dimensional spectral limit along the omitted arc. The same inequality for each fixed bounded continuous test passes to local weak limits of the finite systems. At fixed finite mesh on a fixed block positivity for all continuous tests gives the corresponding bound on events by regularity.

In particular the [one-cube induction](WILSON_CUBE_PRESSURE_INDUCTION.md) gives $F(h)\le C_{r_0}\prod_i(h_i/H_0)$ on periods $h_i\ge H_0=r_0 D_N$ at the same bare coefficient. Thus for one block at fixed physical dimensions above that scale the comparison is uniform simultaneously in the cutoff and the exterior volume. The exponent $1/16$ and the constant 64 are not claimed optimal. Bounds for conditioning on the entire exterior do not follow from a marginal density inequality alone. The [prediction argument](WILSON_LOCAL_PREDICTION_FLOOR.md) uses a separate matching operation.

