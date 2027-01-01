# Transporting the local matching estimate to larger tori

28 December 2026 · Conditional argument · [Pressure induction](WILSON_CUBE_PRESSURE_INDUCTION.md) · [Original matching estimate](WILSON_SIMULTANEOUS_CUBE_REPAIR.md) · [Use in the folded argument](WILSON_PASSIVE_CORNER_REPAIR.md)

## 1. The size on which the input is needed

Take a fixed $r_0\ge64$, $16\mid r_0$, and $H_0=r_0D_N$. Assume the [single-cube inputs](WILSON_CUBE_PRESSURE_INDUCTION.md#1-inputs-and-conclusion) there, including the uniform product estimates on disjoint copies of this **same** cube. In particular the inherited enlargement may be made as small as a fixed $10^{-8}$ by the tolerance choice of [the covering proof](WILSON_RECTANGULAR_SLICE_REPAIR.md#3-a-fixed-number-of-stages). Keep every bare coefficient unchanged at that depth. For the following argument only the matching conclusion (including core $.61$, support $.92$, passive variables and the smaller inherited enlargement) is needed on those copies.

Let $\mu$ be the product of the Wilson laws on any finite collection of rectangular four-tori with periods $L_{ij}\ge H_0$ in all directions. Set
$$
                      W=\sum_j \prod_{i=1}^4 (L_{ij}/H_0) ,
$$
where the product is of the four ratios $L_{ij}/H_0$. Use the hypotheses on starting pairs, passive records, allowed disagreement set $A$ and separated centers in [the original matching statement](WILSON_SIMULTANEOUS_CUBE_REPAIR.md#1-statement-and-inputs), with reference $\mu$ instead of its product of identical cubes. For any fixed $\epsilon>0$ and
$$
                     X\ge X_0(r_0,\epsilon)+m+W
$$
the same conclusion holds with inherited enlargement $.0005$, loss at most $e^{-X}$ and log bound $X^{1+\epsilon}$. There is no divisibility condition on the larger tori. Constants in the input are uniform on the reference family. Neither a jointly dominated pair nor a sampled history on a new torus is used.

## 2. Independent blocks on a family of tori

Choose the long-direction anchor construction of [the slice proof](WILSON_RECTANGULAR_SLICE_REPAIR.md#3-a-fixed-number-of-stages) on all four axes, including those of length $H_0$. There are $6\lfloor L_{ij}/H_0\rfloor$ rounded equally spaced anchors in six cyclic classes. Use all products of the four classes, hence at most $N=6^4=1296$ stages. Work simultaneously in every torus. Each center is assigned once to a closest anchor in each coordinate. At that stage use blocks of side $H_0/2$ centered at the selected anchor products. The offset of any assigned center is at most $r_0/6$ plus one tick, leaving room for its entire radius-2 neighborhood. Separation on a block is also separation on the reference cube because the coordinate differences on the block are at most a half-period.

Apply the [joint independent-interval argument](WILSON_INDEPENDENT_CUBE_COMPARISON.md#1-cutting-more-than-one-interval-at-once) along each axis. At each split the original period is at least $H_0$ and all gaps are at least $H_0/2$. Use [the pressure bound (1)](WILSON_CUBE_PRESSURE_INDUCTION.md#1-inputs-and-conclusion) from the fixed reference size. The number of copies times the product of the remaining ratios, summed over input tori, is at most $W$. The conditional path Cauchy–Schwarz calculation applies to nonidentical transverse sections in distinct components by taking the product of the corresponding endpoint integrals. Thus for joint block laws $\rho,\sigma$ from actual tori and independent reference cubes respectively,
$$
                 \rho F\le e^{C_{r_0}W}(\sigma F)^{1/16},
                           \qquad 0\le F\le1 .                      \tag{1}
$$
This also covers blocks without assigned centers, which may just be retained for the comparison.

## 3. Keeping the exponential discard estimate

At any stage with current marginal log bound $m'$ take the likelihood cutoff
$b=C_1(m'+X+W)$ in [the collar lift](WILSON_COLLAR_DECORATION.md#2-lifting-and-returning), including the passive variables. By (1) the cost in discarded mass for both tails on both branches is at most
$$
             2 e^{m'}(e^{-b}+e^{C_{r_0}W-b/16})\le e^{-2X}
$$
for large enough $C_1$. Lift to $j'\le W$ reference cubes with the additional passive exterior uniform. Use the simultaneous matching bound with parameter
$$
           X'=X_0'+m'+b+2X+j'(1+r_0)^4,\qquad
                    (1+\eta)^N<1+\epsilon/2
$$
and exponent allowance $\eta>0$. The core $.61$ at the reference step is available from the same proof. Indeed its intermediate core has radius $5/8$, followed by loss of at most the posterior read radius and one tick. The direct donor case gives radius $3/4$. The inherited loss $10^{-8}$ is obtained by taking the individual tolerances $10^{-9}$, with the same window argument and a larger fixed threshold. These stronger choices are part of the uniform input when using the matching estimate as a hypothesis.

Return without normalization, with unchanged collars and passive records. The log cost is now at most $(X')^{1+\eta}+b\le C_2(m'+X)^{1+\eta}$. The additional loss is at most $e^{-2X}$. Iteration gives total discard at most $2N e^{-2X}\le e^{-X}$ and final log cost at most $C_3 X^{1+\epsilon/2}\le X^{1+\epsilon}$ after increasing the initial threshold. All modifications stay inside the union of $.92$ neighborhoods. The old agreement is inherited except for a total erosion of at most $N\,10^{-8}<.0005$. Likewise every newly imposed core retains radius at least $.61-N\,10^{-8}>.60$. No further motion of centers occurs.

## 4. What can be replaced

For $j$ identical larger cubes of physical side $r\ge r_0$, $W=j(r/r_0)^4\le j(1+r)^4$. Thus this conclusion supplies precisely the matching operation used in [the passive corner proof](WILSON_PASSIVE_CORNER_REPAIR.md#2-returning-to-the-stationary-law). In the [pressure return](WILSON_INVARIANT_PRESSURE_RETURN.md#1-inputs-and-list) and [shorter list](WILSON_SPARSE_INVARIANT_RETURN.md), insofar as the history assumptions are used only through that matching operation, it suffices to supply them at the fixed smaller size $r_0$. Constants in the other arguments can then depend on $r_0$. This substitution concerns the geometry of the matching estimate. It supplies no posterior simulator on a larger cube.

In particular, keep the separate assumption of ordinary compactness for **all positive ratios** when invoking the momentum marking argument there. The [induction](WILSON_CUBE_PRESSURE_INDUCTION.md) gives pressure control only at physical lengths at least $r_0$. Also keep the common coefficient, direct dynamical hypotheses and the field reconstruction inputs. For the [local messages](WILSON_LOCAL_CUT_MESSAGES.md) one can work in a smaller $r_0$ cube by using only patches fitting in that cube, with their own comparison constants. The matching operation alone would not justify their use of the two-way maps.

