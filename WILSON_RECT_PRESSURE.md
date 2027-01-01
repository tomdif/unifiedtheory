# One Wilson rectangle controls larger cubes

1 January 2027, New York · [Proofs](external/yang_mills/ThreeReadings/) · [Replay instructions](WILSON_PHASE_TRANSFER.md#reproduction) · [Lean output](data/wilson_phase_transfer_lean_432.txt)

**The continuum mass gap is open.** The pressure inequalities below hold for the actual finite Wilson integrals. The passage to a mass gap requires a small pressure loss along the refining family and a given upstream `YM.Spec.Final`. The [common insertion proof](WILSON_MARKED_CUT.md) supplies all localized identities. The replay does not construct such records for all simple groups.

## What to measure

Fix a gauge group in the upstream interface, real bare coefficient $\beta$, mesh denominator $D$ and positive integer $R$. Write $F(a,b,c,t)$ for the log partition with probability Haar on each positive link and $D$ ticks per physical unit. Use the same $\beta$ and $D$ throughout. Write $F(s)$ for a cube. The two losses are

$$
 L_R=2F(4R,4R,4R,2R)-F(4R),\qquad
 \Delta_R=16F(2R)-F(4R).
$$

The short rectangle has half the volume of the larger cube. Their bulk volume terms cancel exactly in $L_R$. For a finite quadrature the normalized transfer weights at time $2R$ are $p_i=\lambda_i^{2R}/\sum_j\lambda_j^{2R}$. The rectangular loss there is $-\log\sum_i p_i^2$. It measures how far the normalized time evolution is from concentration on one state.

[WilsonRectPressure](external/yang_mills/ThreeReadings/WilsonRectPressure.lean) proves for every fixed regulator

$$
 0\le L_R\le\Delta_R.
$$

The smallness assumption now concerns just the last of the four doublings of the cube. For any certified pair $(H,q)$ from [WilsonBoxScale](external/yang_mills/ThreeReadings/WilsonBoxScale.lean), `haar_dyadic` proves

$$
 L_R < H\quad\Longrightarrow\quad
 0\le \Delta_{2^k R}\le 15 H q^{2^k-1}
 \quad (k\ge 1).
$$

No marked observable, time continuum, assumed positivity of a transfer spectrum, or infinite-volume pressure enters this statement. The constants are independent of $D$, $\beta$ and the number of link atoms. One cannot use a different $\beta$ at the larger cube.

| $H$ | $q$ | Conditional mass lower bound |
|---:|---:|---:|
| $16/700$ | $0.997$ | $-\log(0.997)/(2R)$ |
| $16/800$ | $0.835$ | $-\log(0.835)/(2R)$ |
| $16/1500$ | $0.39$ | $-\log(0.39)/(2R)$ |

For the first row the exact test can also be written as the partition ratio
$$
 \frac{Z(4R,4R,4R,4R)}{Z(4R,4R,4R,2R)^2} > e^{-16/700}
 \simeq 0.9774021027.
$$
Here the arguments are physical sides, and the exponential gives the threshold before rounding. The ratio is at most one by nonnegativity of the loss. Bounds on the two log partitions separately must retain enough precision to control this order-one difference.

## Proof of pressure propagation

Take the common [inversion-symmetric quadrature](external/yang_mills/ThreeReadings/WilsonQuadrature.lean) with index $l$. The [atomic sum](external/yang_mills/ThreeReadings/WilsonAtomicSum.lean) retains all positive atoms. [WilsonTick](external/yang_mills/ThreeReadings/WilsonTick.lean) sums the temporal links with half weights on the boundary slices. Reversing time swaps the two spatial fields and inverts the temporal links. This proves Hermiticity. A positive time power has strictly positive entries.

[WilsonGrid](external/yang_mills/ThreeReadings/WilsonGrid.lean) identifies the ordinary oriented plaquette action under relabeling. [WilsonRectangle](external/yang_mills/ThreeReadings/WilsonRectangle.lean) supplies the two required coordinate permutations. [WilsonSlices](external/yang_mills/ThreeReadings/WilsonSlices.lean) splits the six faces per site into three spatial and three temporal faces. Summing over the closed paths gives the transfer trace by [WilsonCircuit](external/yang_mills/ThreeReadings/WilsonCircuit.lean). In [WilsonTorus](external/yang_mills/ThreeReadings/WilsonTorus.lean) this constructs every rectangle and both cubes from the Wilson law.

For the finite quadrature let $c_i$ be the loss from doubling the clock $2R\to4R$ while $i$ of the three other sides are already $4R$, with the rest $2R$. Each is nonnegative by the sum of squares formula. Rotating the clock between doublings gives the exact identity

$$
 \Delta_R=8c_0+4c_1+2c_2+c_3,\qquad L_R=c_3.
$$

The improvement over the [fixed pair](WILSON_FIXED_PAIR.md) is to propagate $c_3$ directly. The three applications of the earlier [side enlargement estimate](external/yang_mills/ThreeReadings/WilsonBoxStep.lean) can stop at independent lengths. If $L_R\le Ht$ and $0\le t\le 1$, every clock loss at the next doubling is at most $Hqt^2$. This includes all four triples in the next telescope. Induction with $t=q^{2^j-1}$ proves the bound, with $15=8+4+2+1$. See [WilsonDyadic](external/yang_mills/ThreeReadings/WilsonDyadic.lean).

The [Haar limit](external/yang_mills/ThreeReadings/WilsonHaarRect.lean) holds for each fixed rectangle. The strict initial inequality gives the finite estimate for all sufficiently large $l$. Pass to the limit for each $k$ separately. This does not exchange the quadrature limit with refinement or with infinite volume.

## Recovering the full mass bound

For a fixed upstream extraction use $\beta=C.\mathrm{beta}(N,p)$ at its own retained mesh $N$ and period index $p$. [RectStarts](external/yang_mills/ThreeReadings/WilsonRectGap.lean) asks for a single $R$ and row such that at arbitrarily late retained periods there are arbitrarily late meshes at that period with $L_R<H$. No fixed margin below $H$ is required.

Put $a=-\log q/(2R)$. At any $0\le E<a$ one has $q<e^{-2RE}$. Hence there is a fixed $k\ge1$ with

$$
 15H q^{2^k-1}<H\exp(-2\cdot 2^k R E).
$$

At $r=2^kR$ the [scaled certificate](external/yang_mills/ThreeReadings/WilsonBoxRescale.lean) therefore gives the earlier two-cube hypothesis at rate $E-\log(q)/(2r)>E$. The [automatic cut](external/yang_mills/ThreeReadings/WilsonAutomaticCut.lean) then gives the off-vacuum inequality for every $E<a$ with $E>0$. Continuity as $E$ increases to $a$ gives the exact endpoint. This is why the factor 15 costs no mass. [WilsonRectGap](external/yang_mills/ThreeReadings/WilsonRectGap.lean) proves `rect_compare`, `rect_gap` and `rect_phases`. For a simple group the designated field has nonzero spectral support above or at the floor.

The converse `pressure_floor` uses the automatic cut and the given final record. For any nonzero spectral support point of invariant mass $M$, eventually in retained periods and then eventually in the meshes there,

$$
 L_R\ \ge\ H\exp(-2RM).
$$

Thus arbitrarily light excitations require the full threshold at each fixed size in the lower-limit sense. For a strictly positive mass, the bound still excludes convergence to zero under refinement at that fixed size. The size can grow *between* tests. A fixed-size upper bound going to zero under refinement would conflict with the proven positive-energy support under these assumptions.

## The marked calculation

* [WilsonSmearSum](external/yang_mills/ThreeReadings/WilsonSmearSum.lean) factors a product test into one-letter sums with $a_{\rm mesh}^4$ per letter on a common field. [WilsonSliceReading](external/yang_mills/ThreeReadings/WilsonSliceReading.lean) rewrites the actual numerator on the cyclic stack with the upstream time axis.
* [WilsonSlabs](external/yang_mills/ThreeReadings/WilsonSlabs.lean) sums over internal slab variables and common end states. Conjugating the reversed slab gives the adjoint. The free segment with zero steps is the identity.
* [WilsonDiagonal](external/yang_mills/ThreeReadings/WilsonDiagonal.lean), [WilsonMarkedTrace](external/yang_mills/ThreeReadings/WilsonMarkedTrace.lean) and [WilsonTraceCells](external/yang_mills/ThreeReadings/WilsonTraceCells.lean) use a signed eigenvalue of largest modulus. The common factors cancel over an even period. The source power is strictly positive, so zero source columns contribute zero. A zero target at zero separation is retained.
* [WilsonCut](external/yang_mills/ThreeReadings/WilsonCut.lean) verifies the partition denominators and comparison cubes, and obtains `Glue` for **every** $R$ from the single hypothesis `Cut C f`. That hypothesis is independent of $R$. [WilsonAutomaticCut](external/yang_mills/ThreeReadings/WilsonAutomaticCut.lean) now proves that hypothesis from the family law, including the localized tests, reflection at the seam and the use of **one common marked slab**. Its `pressure_gap` needs only `RectStarts` in addition to the simple group and final record.

The [new tests](WILSON_MARKED_CUT.md) allow a variable physical duration and offer a separate three-cylinder route. The numerical bound for `RectStarts` and both alternative estimates remain open. The [reference-pressure calculation](WILSON_REFERENCE_PAIR_AUDIT.md) and the [interior-slab calculation](WILSON_INTERIOR_SLAB_AUDIT.md) are analytic work for review and are outside this Lean implication. Neither establishes the needed uniform Wilson input.
