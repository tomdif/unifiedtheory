# Matching one slice on arbitrary large rectangles

28 December 2026 · Conditional estimate · [Single-cube assumptions](WILSON_SIMULTANEOUS_CUBE_REPAIR.md) · [Short periods](WILSON_RECTANGULAR_BLOCK_LIKELIHOOD.md) · [Energy bound](WILSON_TILTED_MIDPOINT_GAP.md)

## 1. Cost and geometry

Fix a reference $r\ge64$, $16\mid r$, $H=rD_N$ ticks, and the hypotheses of [simultaneous cube repair](WILSON_SIMULTANEOUS_CUBE_REPAIR.md#1-statement-and-inputs) at the actual periodic cube of side $H$. Take all spatial periods $L_i\ge H/4$ and time period $2H$ in ticks. Use the same isotropic Wilson coefficient. Assume just the following additional pressure bound at that coefficient, with $f_\infty$ the infinite-volume log partition per site and $\mathcal Z$ the ordinary partition in the same convention:
$$
        \log\mathcal Z((H/8)^4)-(H/8)^4 f_\infty\le F_0 .           \tag{1}
$$
Here the argument of $\mathcal Z$ denotes the cube. The [ordinary compactness assumption](WILSON_SYM27_TERMINAL_TEST.md#3-a-compact-family-of-limiting-pressure-functions) includes this for a fixed physical $r$. Define
$$
           V=\prod_{i=1}^3\max(1,L_i/H),\qquad
           B=(1+F_0+(1+r)^4)V .
$$

Let $\mu$ be the true periodic probability. For **any** pair of fields on this rectangle with each marginal bounded by $e^m\mu$, $m\ge1$, one can keep a positive part, normalize, and modify it to a pair satisfying
$$
 \boxed{\begin{gathered}
    \widehat U^0=\widehat U^1\ \text{on the complete middle cut},\\
    \widehat U^\alpha= U^\alpha\ \text{at time distances above 1
                           in physical units from that cut},\\
    \mathcal L(\widehat U^\alpha)\le
                     \exp[C_\epsilon(m+B)^{1+\epsilon}]\,\mu .
 \end{gathered}}                                                    \tag{2}
$$
The equalities concern the retained inputs and outputs. The time location is arbitrary. The bound holds for each $\epsilon>0$ with constants independent of the cutoff and periods for all sufficiently fine meshes under the uniform inputs. Allowed geometries include periods growing with the depth. No history is assumed off the reference cube. This step does not give a product bound on the pair.

## 2. Charging many blocks once

For any ordinary rectangular torus with sides at least $H/8$, the excess log partition is bounded above by $F_0$ times its number of sites divided by $(H/8)^4$. Indeed the log partition per site decreases in each side by the power-sum norm inequality on the transfer in that direction. The log of the Perron-normalized trace is bounded by this excess since the leading log eigenvalue per slice site is at least $f_\infty$, taking one side to infinity. Thus at a clock $\ge H/8$ one may first shorten it to $H/8$ and pay at most
$$
              C F_0\prod_{\text{transverse }i}\max(1,L_i/H).
                                                                    \tag{3}
$$
In particular $\log Z(2H)\le C F_0 V$ on the spatial section in §1, writing $Z$ for a Perron-normalized trace. These estimates are finite-lattice statements.

At the selected time center choose a block interval of length $H/2$. In spatial directions $L_i<H$ choose one interval of length $H/8$. In each other spatial direction use a family of intervals of length $H/2$ with cyclic center separations at least $H$. A singleton is allowed. Take **all Cartesian products** of the intervals, recording internal links. Write $\rho$ for this record law and $\sigma$ for the same blocks in separate independent $H$ cubes. For any joint mark $0\le F\le1$,
$$
                \rho F\le e^{C(1+F_0)V}(\sigma F)^\alpha,
                        \qquad \alpha=16^{-4}.                     \tag{4}
$$
First change each short spatial period to $H$ by [the marked interval inequality (1)](WILSON_RECTANGULAR_BLOCK_LIKELIHOOD.md#1-a-marked-interval-on-two-different-circles), before splitting into independent copies. Use $w=H/8,\ \theta=1/8,\ d=3H/8$, so $2(g-\theta d)\ge5H/32$. The cost follows from (3) and the exponent is $1/16$. There is only one interval in each of these directions.

Change time and the remaining spatial periods using [the independent-interval inequality](WILSON_INDEPENDENT_CUBE_COMPARISON.md#1-cutting-more-than-one-interval-at-once) with $w=H/2$, simultaneously across all previously formed copies. All gaps are at least $H/2$. At each stage the number of resulting copies is at most the product of the long spatial ratios already split. The transverse cost per resulting copy uses (3) with only the remaining unsplit long ratios. Thus the total log cost at each step is $O((1+F_0)V)$, with a single exponent $1/2$ on the entire expectation. Retaining just the desired blocks proves (4). It gives
$$
     \rho\{|\log(d\rho/d\sigma)|>b\}
             \le e^{-b}+e^{C(1+F_0)V-\alpha b}.                    \tag{5}
$$

## 3. A fixed number of stages

Use physical lengths for the covering. In a spatial direction of length below $r$ choose 16 equally spaced anchors, each its own class. At length $R\ge r$ choose $6\lfloor R/r\rfloor$ equally spaced anchors in six cyclic classes. Round each anchor to the nearest fine site with consistent tie breaking. Distinct anchors of one class have cyclic gaps at least $r$ in a long direction, since the unrounded gaps are at least the integer $H$ in ticks. Use all products of classes. The blocks at their anchors are those in §2.

Assign each spatial site to its nearest anchor coordinatewise. Its offsets in short directions are at most $r/32$ plus one tick, and in long directions at most $r/6$ plus one tick. In each block use the centers at integer physical offsets in the spatial axes obtained by rounding all those offsets to nearest integers, at the selected time. Split this list by the three parities. Within a block each class has center separation at least 2 also in the periodic embedding. Every center has distance at least $r/32-1/2-o(1)>1.4$ from each short face and at least $r/12-1/2-o(1)$ from each long spatial face. The time faces are at distance $r/4$. These margins keep the modifications, the one-plaquette collar and small local neighborhoods separate. Every target site lies within $1/2$ of a center. There are at most $N_0=8\cdot16^3=32768$ stages, independent of mesh and periods.

Use [simultaneous repair (1)](WILSON_SIMULTANEOUS_CUBE_REPAIR.md#1-statement-and-inputs) with inherited enlargement $10^{-6}$ instead of $.0005$. Here is the parameter change. In the cited §§2–4 take the coupled refinement tolerance and both posterior read radii $10^{-7}$. The total inherited loss before rounding is at most $3\cdot10^{-7}$. The layer sum in [the coupled refinement](WILSON_COUPLED_REFINEMENT.md#1-one-stage) is $O((1+\log X)^{D+2}X^{-\theta})$ at the prescribed starting level. Increase $X_0$ for that tolerance, read radii and tick rounding. The discarded probabilities and exponents used in that argument are unchanged up to constants. In its direct top-level donor case there is no inherited loss. The outer and core radii $.92,.60$ still apply.

At each stage with current marginal log bound $m'$ take $b=C_1(m'+B)$ with $C_1$ sufficiently large in (5). Both collar restrictions together lose at most $1/4$ after multiplication by $e^{m'}$. Use the [collar lift](WILSON_COLLAR_DECORATION.md#2-lifting-and-returning) to the $j\le V$ independent cubes, including the passive exterior uniform. Each lifted marginal now has log bound $m'+b$. Apply simultaneous repair with
$$
         X=X_0+m'+b+j(1+r)^4,\qquad
              0<\eta<1/4,\qquad (1+\eta)^{N_0}\le1+\epsilon .
$$
Its loss is below $1/4$. Return with the same collar and exterior and normalize. The new log bound is at most $X^{1+\eta}+b+\log 2\le C_\eta(m'+B)^{1+\eta}$. Taking the Cartesian products and charging the independent copies simultaneously prevents iteration a number of times proportional to spatial volume.

As in [the strip proof](WILSON_REFLECTION_STRIP_REPAIR.md#3-exact-agreements-after-all-colors), retain old agreement eroded by $10^{-6}$ and include every new $.60$ core. Indeed at modified sites a whole neighborhood with outgoing links embeds in the block. Elsewhere the old fields are unchanged. Thus every target site remains covered since $1/2+N_0\,10^{-6}<.60$. The support is confined to physical time distance $.92$ up to link endpoints. Iterating the log bound proves (2). The [tilted application](WILSON_TILTED_MIDPOINT_GAP.md) uses the extra fact that deterministic conditions on the two distant cuts survive all restrictions and modifications.

