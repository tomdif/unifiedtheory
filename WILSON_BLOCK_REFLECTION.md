# Testing the blocked law with a reflected rectangle

23 December 2026 · [Wave 16 measurements](mass_gap_swarm_20261221/route_f_formal_comp/wave16_alpha18_rg_results.json) · [Reanalysis](data/wilson_block_reflection_wave16.json) · [Independent sampler](scripts/wilson_block_reflection.cpp) · [Analysis](scripts/wilson_block_reflection.py) · [Last-pin theorem](WILSON_PIN_SEPARATION.md)

**At bare $b_0=2.30$ the fitted Wilson coefficient after two soft steps is reproducible, but a necessary identity of the Wilson law fails in the measured data.** Our independent $16^4\to8^4\to4^4$ samples give $b_{\rm SD}=1.31880\pm0.00286$, $p^2-r=0.02429\pm0.00015$, where $p$ is the mean plaquette and $r$ the mean $1\times2$ rectangle. Every ordinary Wilson law on this box satisfies $p^2-r\le0$. The inequalities in this note are analytic. All evaluations on the blocked laws in the tables use Monte Carlo and have the usual equilibration and sampling limitations.

## 1. A two-dimensional reflection test

Take a periodic box of even sides. From a point $x$ to $x+\nu$, let $S$ be the direct link, $A$ the three-link path going first one step in direction $\mu\ne\nu$, then across in direction $\nu$, then back. Let $B$ be the reflected detour using $-\mu$. Use the real quaternion dot product $U\cdot V=\tau(U V^\dagger)$. Averages over all sites and all ordered distinct directions give
$$
 p=\mathbb E\,S\cdot(A+B)/2,\qquad r=\mathbb E\,A\cdot B .
$$
Each plaquette enters equally often and $A\cdot B$ is the rectangle with long direction $\mu$.

For the ordinary Wilson law, condition on tangential links in the site plane through $x$ normal to $\mu$ and in its opposite plane. The two open halves are conditionally independent and related by reflection. The direct link is given. Hence
$$
 \mathbb E\big[(A-cS)\cdot(B-cS)\big]
       = \mathbb E\big|\mathbb E[A\mid\text{planes}]-cS\big|^2\ge0 .
$$
This also follows from site reflection positivity applied to the four components, with plane variables included. Average over the chosen sites and orientations, then set $c=p$ to obtain $p^2\le r$. If positivity is available for the time direction alone, the test still holds for $p_t,r_t$ averaged only over long temporal rectangles and their constituent plaquettes. The argument uses no information about the correlation length.

For **any** tested distribution $P$ with $p\ge0$ and $2p+r\ge0$, and any distribution $Q$ satisfying this family of reflection inequalities, one gets the quantitative bound
$$
 \boxed{\displaystyle
 \|P-Q\|_{\rm TV}\ \ge\ \frac{2(p^2-r)_+}{4+4p+r}.}                 \tag{1}
$$
For $|c|\le2$ consider $H_c=c S\cdot(A+B)-A\cdot B$. Write $u=|(A+B)/2|$. Then $H_c=1-2u^2+2c\,S\cdot(A+B)/2$, so $-1-2|c|\le H_c\le1+c^2/2$. Its averaged expectation under $Q$ is at most $c^2$. Taking $c=(2p+r)/(2+p)$ gives (1) by dividing the difference by the oscillation. When $2p+r<0$ the separate choice $c=0$ gives the bound $-r/2$.

If two normalized joint laws are built by squaring kernels $K,\widetilde K$ and dividing by their squared Hilbert–Schmidt norms, their TV distance is at most $\|\widetilde K-K\|_2/\|K\|_2$. In fact it is bounded by the sine of the acute angle of the two Hilbert–Schmidt lines by Cauchy–Schwarz and taking absolute values. The sine is the best relative error after rescaling. The same bound holds after a common observation channel. Equation (1) can test such a direct approximation **only if the two resulting laws are the ones being compared**. It does not by itself test an approximation to a transfer on different variables.

## 2. What the stored data say

The following are from the full-precision levels of [the Wave 16 simulation](mass_gap_swarm_20261221/route_f_formal_comp/wave16_alpha18_rg_lab.log#L68). The rectangle and plaquette are evaluated by the same code on every level. Their joint covariance was not stored. The last column uses $2|p|\,{\rm se}_p+{\rm se}_r$, an upper estimate of the linearized sampling error assuming the marginal errors are accurate. It does not bound systematic errors.

| Bare | Pin | Step | $p$ | $r$ | $p^2-r$ | Linear SE ceiling |
|---:|:---|---:|---:|---:|---:|---:|
| 2.20 | soft 18 | 0 | 0.56929 | 0.34131 | −0.01722 | 0.00030 |
| 2.20 | soft 18 | 1 | 0.43931 | 0.17213 | 0.02086 | 0.00080 |
| 2.20 | soft 18 | 2 | 0.18748 | 0.02360 | 0.01155 | 0.00128 |
| 2.30 | soft 18 | 0 | 0.60249 | 0.38616 | −0.02317 | 0.00023 |
| 2.30 | soft 18 | 1 | 0.53389 | 0.26934 | 0.01569 | 0.00109 |
| 2.30 | soft 18 | 2 | 0.31229 | 0.07339 | 0.02413 | 0.00230 |
| 2.30 | hard | 2 | 0.39785 | 0.10760 | 0.05068 | 0.00283 |

## 3. A second test using the Wilson force

Let $T,S,R$ be the sums of temporal plaquettes, spatial plaquettes and all $1\times2$ rectangles in half-trace normalization. For this calculation all periods are at least four so no loop repeats a link. Put $m=4V$ for the number of links. In the product unit-sphere metric write
$$
 G_{ij}=m^{-1}\mathbb E\,\nabla F_i\cdot\nabla F_j,\quad
 c_i=-m^{-1}\mathbb E\Delta F_i,\qquad F=(T,S,R).
$$
Here $\Delta$ is the sum over link Laplacians. A link appears linearly once per loop and the degree-one Laplacian eigenvalue on $S^3$ is $-3$. Therefore $c=(9p_t,9p_s,54r)$. For a positive smooth density $\rho$, integration by parts makes $c_i$ the inner product per link of the score $\nabla\log\rho$ with $\nabla F_i$. In the three-dimensional span the least-squares coefficients are $G^{-1}c$. The fitted scalar and a separate necessary rectangle identity for Wilson are
$$
 b_{\rm SD}=\frac{18p}{G_{11}+2G_{12}+G_{22}},\qquad
      54r-b_{\rm SD}(G_{13}+G_{23})=0 .
$$
The first equation defines the best projection onto one direction. The second tests an additional direction. When $G>0$, orthogonal projection gives
$$
 \boxed{\displaystyle
 \inf_{\beta\in\mathbb R}\frac1m
       \mathbb E|\nabla\log\rho-\beta\nabla(T+S)|^2
          \ge c^{\mathsf T}G^{-1}c-18p\,b_{\rm SD}.}                  \tag{2}
$$
The last soft noise guarantees a smooth positive density. For the hard data the coefficients are moment diagnostics and the force interpretation requires regularity. These projected coefficients do not identify the complete effective action.

## 4. Fresh chains

The [new C++ sampler](scripts/wilson_block_reflection.cpp) uses its own Wilson sweep, path generation, polar evaluation and loop differentiation. Its only shared numerical primitives are our earlier quaternion and random-sphere routines. Per link the staple includes all six detours. Within each axis update the two site parities successively by heat bath, then repeat the full sweep with microcanonical reflections. For each selected configuration average all 27 transverse offsets with weights $(1/4,1/2,1/4)$ per transverse axis and symmetrize the nonzero offset order. The 79 paths include the straight one. Normalize before applying the soft-link draws of strength $18b_0$ at both levels. Different blocking maps share the underlying fine configuration, and the two soft maps use the same independent noise stream. No blocked draw feeds back into the fine chain.

The rectangle is evaluated as the dot product of the two detours. The force routine checks each rectangle against tracing the six-link perimeter and checks the total plaquette gradient norm against direct staples. The [driver](scripts/wilson_block_reflection.py) uses eight chains per bare coupling with alternating Haar and identity starts, 192 warmup sweeps then 256 measurements. Errors are delete-one-chain jackknife standard errors on the joint statistics. The [2.20 record](data/wilson_block_reflection_b22.json) and [2.30 record](data/wilson_block_reflection_b23.json) include the individual chain averages and start splits.

| Bare | Pin | Step | $b_{\rm SD}$ | $p^2-r$ | Estimated right side of (1) |
|---:|:---|---:|---:|---:|---:|
| 2.20 | soft 18 | 2 | 0.77187 ± 0.00177 | 0.01080 ± 0.00018 | 0.00452 ± 0.00008 |
| 2.20 | hard | 2 | 1.09679 ± 0.00275 | 0.02297 ± 0.00018 | 0.00914 ± 0.00007 |
| 2.30 | soft 18 | 1 | 2.13298 ± 0.00050 | 0.01554 ± 0.00005 | 0.00485 ± 0.00002 |
| 2.30 | soft 18 | 2 | 1.31880 ± 0.00286 | 0.02429 ± 0.00015 | 0.00913 ± 0.00005 |
| 2.30 | hard | 2 | 2.00261 ± 0.00395 | 0.05033 ± 0.00023 | 0.01764 ± 0.00008 |

At bare $2.30$ after two soft steps the separate rectangle equation has residual $-1.36858\pm0.00755$. The three coefficients are $(1.42457,1.42359,-0.11115)$ and the square root of the right side of (2) is estimated as $0.39002\pm0.00210$ per link. At bare $2.20$ the residual is $-0.58897\pm0.01067$ and the projected lower bound on the root mean square force error is $0.16292\pm0.00299$. Thus even the more promising scalar fit around $0.77$ needs control of interactions beyond the plaquette.


## 5. Keeping the time reflection

In the full sym27 map the spatial links on the time plane are averaged using paths on **both** sides of the plane. Consequently the conditional independence proof in §1 does not apply after substituting these links. This observation alone is no proof of a violation. There is still exact positivity for probes supported sufficiently far inside a half. At depth $j$, the largest temporal extension of the dependencies of a spatial link is $2^j-1$ fine spacings. For a temporal link the same bound applies beyond its two scaled endpoints. This follows by induction because a single step extends at most one parent spacing outside the coarse segment. Thus probes supported on links with both endpoints at least one coarse layer inside a half lift into the corresponding original half, with reflected kernels and independent noises. Positivity for these probes follows from the original site reflection. It is the use of the plane itself in §1 that requires extra care.

Here is a modification preserving the full time-plane argument. For spatial links keep the two spatial transverse axes with the same binomial weights and omit the temporal offsets. This uses nine offsets and 13 ordered paths. For time links keep all 27 spatial offsets and 79 paths. Apply the same polar projection and optional soft pin. This is an anisotropic map. At every level a spatial output uses only its own time plane. A temporal output uses only the closed slab joining its endpoints. Reflection reverses the paths and commutes in law with the link pins since the noise is central and inversion invariant.

Condition on the original plane fields and all intermediate spatial pin noises dedicated to the two planes. Then the two open halves at every coarser level are independent with reflected distributions. Indeed the inputs for the shared new plane values are already given, while all remaining update randomness is private to a half. This proves full time-site reflection positivity of the modified law at all depths, on compatible even periods, without any small-field assumption. In particular $p_t^2\le r_t$.

| Bare | Pin | Original sym27 $p_t^2-r_t$ at step two | Plane-preserving $p_t^2-r_t$ at step two |
|---:|:---|---:|---:|
| 2.20 | soft 18 | 0.01049 ± 0.00037 | −0.00437 ± 0.00048 |
| 2.20 | hard | 0.02293 ± 0.00038 | −0.00469 ± 0.00029 |
| 2.30 | soft 18 | 0.02438 ± 0.00043 | −0.00913 ± 0.00048 |
| 2.30 | hard | 0.05014 ± 0.00036 | −0.00818 ± 0.00048 |

The change has a price. For the modified soft law at $2.30$ the two-plaquette fit gives $(b_t,b_s)=(0.67475,1.23661)$. At $2.20$ it gives $(0.37842,0.88079)$. Spatial reflection is not guaranteed, and an isotropic scalar fit alone would hide the difference. Neither the positive time reflection nor a fitted coupling alone supplies a transfer gap. See [a way of retaining every transfer rate](WILSON_SLICE_DETECTOR.md).

## 6. Reproduction

~~~sh
python3 -B scripts/wilson_block_reflection.py --wave16
python3 -B scripts/wilson_block_reflection.py --beta 2.3 --seed 23004497
python3 -B scripts/wilson_block_reflection.py --beta 2.2 --seed 22001393
~~~

The first command reads the saved Route F data. The last two compile the independent sampler in a temporary folder. The simulations use ordinary floating point. Within the statistical precision of the tests both Wilson fits and violations reproduce across the two implementations.

