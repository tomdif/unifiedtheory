# Four strips of short loops at one physical resolution

27 December 2026 (New York) · Finite comparison for review · [Four spatial slices](WILSON_SPATIAL_LOOP_READINGS.md) · [Posterior estimate](../yang_mills_mass_gap/circle/plaquette_gap_20261211/physical/transfer/volume.md#2-local-conditional-sampling) · [Application to physical sizes](WILSON_FIXED_LOOP_SCALE.md)

## 1. Statement and hypotheses

Consider a common-coefficient auxiliary Wilson cube as in [the segment formulation](WILSON_CUBE_DYNAMICS.md#4-distinct-inputs). Use the [sampling calendar T1](../yang_mills_mass_gap/circle/plaquette_gap_20261211/physical/transfer/sampling.md#1-the-calendar-and-the-limits) only from $N$ down to $h$. Write
$$
         r=P D_h,\quad s=rD_N/D_h,\quad 16\mid r,\qquad Y=U_h .
$$
Assume the patch and noise hypotheses below, the actual joint history with the reference bare coefficient, and V14 with its uniform bounds on this segment. All constants are allowed to depend on the fixed base parameter $B$ and the fixed scheduling controls. Use $P\ge1$ sufficiently large. Set
$$
         L_h=1+B+\log D_h,\qquad
         w=\left\lceil C L_h^{80}\log(2r)\right\rceil .             \tag{1}
$$
Take $C$ sufficiently large, and require $w\le r/64$. For fixed $h$ this is a logarithmic thickness in $r$. In fact $L_h=O_B(\log(2r))$, so the size condition holds uniformly once $r$ is large.

Observe $Y$ only in the four closed strips of radius $w$ about $0,r/4,r/2,3r/4$. Each includes the internal time links. Use the 33 spatial readings of [the loop list (1)](WILSON_SPATIAL_LOOP_READINGS.md#1-an-ordinary-lattice-test), adding for every internal positive time link the nine transported pairs of plaquettes and the three temporal plaquettes based at its origin. All are half-traces in the defining representation of $SU(2)$, on contractible walks of length at most ten. Round down at spacing $r^{-64}$, and call the resulting four arrays $J_i$ in time order.

Let $\alpha$ be the largest absolute covariance of **events** on $(J_0,J_1)$ and $(J_2,J_3)$. On the ordinary fine cube let $D_{s/4}$ be the [center-invariant pair covariance](WILSON_ONE_NEUTRAL_LAG.md#1-a-weaker-input). Then, uniformly in the depth $N>h$,
$$
               \boxed{\quad D_{s/4}\le 4\alpha+C' r^{-4} .\quad}    \tag{2}
$$
The number of bits in one strip is at most
$$
           45r^3(2w+1)\left\lceil\log_2(2r^{64}+1)\right\rceil .
$$
At any fixed $h$ this is $O_h(P^3\log^2(2P))$, independent of the fine spacing. The law to test is the actual forward marginal, with a common draw of all tags and links. The result has no covariance bound for this marginal as an input except when one uses (2) to infer a physical gap.

## 2. Recovering the fine quotient records

Let $X_i$ denote the four fine spatial cuts modulo separate vertex gauge changes and the three spatial center seams on each cut. Write $Y_i$ for the complete raw strip including its internal time links. We first have
$$
 \left\|\mathcal L(Y,X_0,\ldots,X_3)
              -\mathcal L(Y)\prod_{i=0}^3 K_i(Y_i,dX_i)
                        \right\|_{\rm TV}\le C' r^{-10}.            \tag{3}
$$
Here one may take $K_i$ to be the true conditional law given **only** $Y_i$.

Indeed repeat the reverse-order comparison of [V17](../yang_mills_mass_gap/circle/plaquette_gap_20261211/physical/transfer/volume.md#4-removing-many-levels), retaining $Y$ throughout. At step $j>h$ put $u=D_{j-1}/D_h$, and choose the V14 radius $\lfloor c_0 w\sqrt u\rfloor$. The total radius added in $h$ units is at most $c_0 w/(1-3^{-1/2})+O(1)$, including incident edges and projections. Take $c_0$ small to leave strictly less than the strip width, and to maintain all separations of at least four radii plus ten. We have $b_j\le C_1(L_h+\log u)$ by T1, hence $b_j^{80}\le C_2 L_h^{80}u^{1/4}$. The sum of the V14 errors is bounded by
$$
        \sum_{j>h} C_3(1+ru)^{C_3}
                \exp(-c_3 w u^{1/4}/L_h^{80})\le C_4 r^{-10}
$$
by (1) and $u\ge 3^{j-1-h}$. This uses just the crude count of all projected sites. At each replacement the true coarser marginal is still present. The approximating kernels for subsequent reads in the finer fields have disjoint lists across strips and compose separately. Include the final quotients in those kernels.

This proves (3) with some kernels, at error $\epsilon$. Marginalize separately to $(Y_i,X_i)$. The mean TV distance from each kernel to the true conditional is at most $\epsilon$. Replacing all four kernels therefore increases the error to at most $5\epsilon$. This step is useful because the symmetry argument will concern the **exact joint marginal** of a strip and one quotient record.

## 3. Which symmetries can be erased on a strip?

The true kernel $K_i$ can be taken invariant under the whole vertex gauge group of its strip and the three spatial seam changes across that strip. The four kernels may erase those symmetries **independently**, even though the true field jointly has only one choice of the three global periods.

Here is the equivariance check for the [pinned patch](tmp/ym-20261028-upstream/submissions/openai-20261028/submission/YM/RG/Patch.lean) and [forward rule](tmp/ym-20261028-upstream/submissions/openai-20261028/submission/YM/RG/Block.lean). Use the stated branch uniqueness, admissibility and measurability hypotheses and patches fitting in contractible boxes, including each two-patch connector. Use the convention $U_{xy}\mapsto g_x U_{xy}g_y^{-1}$.

* In a patch of center $a$, a frame $F_x$ transforms to $g_a F_x g_x^{-1}$. The route holonomy has the endpoint covariance. Its framed version is conjugated at $a$, so the chord, price, branch test and score are unchanged. The transformation of frames is a bijection on center-normalized frames. Use frame uniqueness on the minimizing branch. For the fallback, the common starting gauge in the two axial routes cancels from the inverse of the first route times the second. Eligibility and the tag mass are unchanged.
* Consequently every entry of a connector transforms by the gauges at the two embedded anchors. The cost for a transformed candidate agrees with the original cost. The minimum value and branch test are unchanged. Use predictor uniqueness on the minimizing branch and direct transformation of the selected entry on the other branch. All predictor tag masses are unchanged. The prediction has the coarse endpoint covariance. The noise law depends only on the price of output times inverse prediction, hence transforms accordingly. This argument uses a single tag for every occurrence of a given site or edge.
* A flat central one-cochain on the fine torus is a vertex gauge on each such box. For the connector the resulting factor is its product along the straight path between embedded anchors. These factors define a flat cochain on the coarse grid with the same periods, since concatenating the straight paths along a coarse period traverses that fine period. One can represent each spatial seam by crossing the periodic wrap, in which case its image is the corresponding coarse seam. The fine Wilson weight is unchanged.

A vertex gauge on $Y_i$ extends to the full grid and lifts to every finer grid by assigning its values on the embedded vertices and extending arbitrarily. A spatial seam is obtained by the global change just proved. The fine quotient $X_i$ is unchanged in either case. Thus $(Y_i,X_i)$ has invariant law under transformation of the first component alone. Averaging a regular conditional distribution over this compact group gives an invariant version, by disintegration and Fubini. All the quotients are standard Borel, e.g. compact metric orbit spaces. Replacing by those versions in (3) preserves the error since each $Y_i$ has its true marginal. A symmetry of the **joint** law under flipping a single strip of $Y$ has not been assumed.

## 4. Rounding on a marginal with a long-range action

At the last step the output links, conditionally on inputs and tags, are independent with densities proportional to $\exp(\kappa\operatorname{Re}(U Q^{-1}))$ with prediction $Q$ and $0\le\kappa\le C_5 L_h$ by the noise bound in [V16](../yang_mills_mass_gap/circle/plaquette_gap_20261211/physical/transfer/volume.md#3-a-score-covariance-bound-for-the-actual-kernel). Each has density at most $C(1+\kappa)^{3/2}$, by integrating over a ball of radius $(1+\kappa)^{-1/2}$ about the prediction. Each log density changes by at most $\kappa$ times angular distance. Thus the one-link bound persists after conditioning on all other output links by taking a posterior mixture. Rotating $n$ specified output links by angles at most $a$ changes the entire marginal density by a ratio between $\exp(\pm C_5 L_h n a)$, by comparison inside the original mixture integral.

Apply [the reconstruction and noise argument (4)](WILSON_SPATIAL_LOOP_READINGS.md#3-probabilities-and-rounding) with those two bounds. All its signs use just plaquettes contained in the strips. With $n\le16r^3(2w+1)$, $\zeta=r^{-12}$, $a=r^{-8}$ and $\delta=r^{-64}$, the error in joint TV of the four strip quotients is at most
$$
          C n\big[(1+L_h)^{3/2}r^{-12}+r^{-8}\big]
                        + \exp(C_5 L_h n r^{-8})-1
                         \ \le\ C' r^{-4}.
$$
Indeed $L_h(2w+1)=O_B(\log^{82}(2r))=O_B(r)$. This step uses separate randomization on each strip. Now apply the four invariant kernels of §3 and (3), discarding $Y$. The resulting joint approximation to the $X_i$ is by separate channels on $J_i$. Its asserted accuracy is for the law of the four outputs, with no requirement to preserve the inputs in the rounding comparison. In that approximation any opposite covariance of tests bounded by one is at most $4\alpha$ by conditioning and integrating threshold events. Restoring the true law costs at most six times the TV error. This proves (2).
