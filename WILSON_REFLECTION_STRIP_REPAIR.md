# Repairing the two strips in a reflected Wilson closing

28 December 2026 · Conditional proof for review · [Bulk pairing](WILSON_BULK_REFLECTION_COUPLING.md) · [Collar comparison](WILSON_COLLAR_DECORATION.md) · [Product repair](WILSON_SIMULTANEOUS_CUBE_REPAIR.md) · [Application](WILSON_POLYNOMIAL_ZERO_MOMENTUM.md)

## 1. Result

Use the ordinary rectangular hypotheses and parameters $Q,d,a_*,\delta,B,T,w$ of [the coupling](WILSON_BULK_REFLECTION_COUPLING.md#1-arrangement), in particular $P\le C Q^4$. In physical units suppose $64\le r\le Q^2$ is a multiple of 16, with $n=rD_N$ ticks per scaled unit. Assume the uniform cubic inputs of [the product repair](WILSON_SIMULTANEOUS_CUBE_REPAIR.md#1-statement-and-inputs) at side $r$ for the **same fine coefficient and tick**. No sampled-history hypothesis on a noncubic torus is used. Size restrictions are sufficient choices for this argument, with the threshold for $Q$ depending on the uniform data.

At spatial lengths $(1,1,B)$ in scaled units let $K$ be the ordinary Perron-normalized transfer in time, and $R$ the site reflection of $y$. Then, for all sufficiently fine meshes at the fixed parameters,
$$
          \boxed{\displaystyle
          \frac{\operatorname{Tr}(R K^{3nT})}
               {\operatorname{Tr} K^{3nT}}\ge e^{-C_1 B^{1+1/(4a_*)}} .}  \tag{1}
$$
In particular the cost in the exponent is $o(QB)$. No energy lower estimate in any sector enters (1). The single-cube analytic assumptions and the ordinary trace bound remain necessary inputs to this proof.

## 2. One color of one strip repair

Start with a probability pair as in [bulk matching](WILSON_BULK_REFLECTION_COUPLING.md#3-two-independent-arms), with both marginals at most $e^m\mu$, $1\le m\le B$ for large $Q$. The same notation will be used at later stages with possibly larger $m$. Work in **physical distances** for the surgery. Near one time center $x_0$ the goal is exact agreement on the spatial slice. For the second center, first reflect the entire second field by $R$, then undo this after completing that end. Each transformation preserves the reference probability. No local geometric covariance of a sampled history is required.

Use $y$ anchors in $(r/8)\mathbb Z$ modulo $rB$, keeping those of distance at most $rw+r/8$ from either wall. Color by anchor index modulo 8. For each color the mutual cyclic distances are at least $r$. Use the closed blocks in [the independent-cube estimate](WILSON_INDEPENDENT_CUBE_COMPARISON.md#2-shorten-time-then-space-then-time) centered on these anchors and $x_0$, with physical half-width $r/4$ in these two directions. For each anchor use all centers
$$
              (u,v,y,x_0),\qquad u,v,y\text{ integer physical sites},
                    \qquad |y-y_{\rm anchor}|\le r/8 .
$$
Color again by the three spatial parities, giving at most 64 stages at this end. Within a stage centers in one block have mutual maximum distance at least 2 on its periodic reference cube. They have room for every radius-2 neighborhood inside the block in the two nonperiodic directions. There are $j\le C(w+1)$ blocks at any stage.

Use [the collar construction](WILSON_COLLAR_DECORATION.md#2-lifting-and-returning), with $h=32(m+B)$, to lift the pair to complete cubes and a passive exterior variable in each branch. The lifted marginal log bound is $m+h$. Use [simultaneous repair](WILSON_SIMULTANEOUS_CUBE_REPAIR.md) with
$$
             X=X_0+m+h+j(1+r)^4,\qquad
             0<\epsilon<1/4,\qquad (1+\epsilon)^{128}<1+1/(4a_*).
$$
The support of all changes in each cube is within radius $0.92$ of its centers, far inside the $x,y$ faces and away from the collar. Restore each old rectangle exterior with its unchanged variable. The total loss is at most $4e^{-2(m+B)}+e^{-X}<1/2$. After normalizing, the new marginal log bound can be taken to be
$$
                m'=X^{1+\epsilon}+h+\log2
                     \le C_2 (m+B)^{1+\epsilon}.                    \tag{2}
$$
Indeed $j(1+r)^4=O(Q^{d+14})=o(B)$ uniformly in this construction.

## 3. Exact agreements after all colors

Use deterministic sets of guaranteed agreement, recording all outgoing links at a site. Let $S$ be one such set before a stage. In each reference cube take as allowed disagreement set every site except those in $S$ embedded with their outgoing links entirely within the block. Outside the block give no guarantee. For the new rectangles the following sites are then guaranteed:
* all sites within $0.60$ of a center of this stage,
* all sites with distance greater than $0.0005$ from $S^c$.

For the second claim, sites outside the modification region are unchanged. Sites inside it have their whole $0.001$ neighborhood, including outgoing links, inside the common embedding for sufficiently fine meshes. The local cyclic distance in the two transverse axes agrees with the rectangular one and there is no wrap ambiguity in the other two near such sites. Thus the inherited part of the repair conclusion applies. Empty stages may keep the old set.

Initially for this end, $S$ includes the physical time band $|x-x_0|\le4$ at $y$ distance $\ge rw+2$ from either wall, by the convention on both endpoints. This ensures agreement on the slice for $y$ distance at least $rw+3$ even after 64 losses. For all other sites in the slice choose a nearest integer spatial center, at distance at most $1/2$, and an anchor nearest to its integer $y$. That anchor is at most $r/16$ from the center, hence retained since $3+1/2+r/16\le r/8$. The center is used in one of the stages. Its $0.60$ core guarantees the chosen site permanently at this end because $64\cdot0.0005<0.60-1/2$. Strict margins handle all boundary ties. The two ends are separated by $3rT/2$, so operations at the second end do not affect the first slice. After undoing the reflection we have entire spatial slices $S_0,S_1$ satisfying
$$
                     S_0^0=S_0^1,\qquad S_1^0=R S_1^1 .
$$
Here only spatial links are used in the final claim, so reversal of an outgoing normal link stays in the complete slice.

## 4. From exact matches to the reflected integral

Iterate (2) at most 128 times, starting with $m\le B$. With $B$ added to the running bound this gives a final log bound
$$
               m_{\rm end}\le C_1 B^{(1+\epsilon)^{128}}
                             \le C_1 B^{1+1/(4a_*)}.
$$
All constants are independent of $Q$ under the stated hypotheses. In particular $B^{1/(4a_*)}\le 2 Q^{1/4}$.

Let $p$ be the **ordinary periodic** two-slice density against product Haar, $p'$ the same with the second slice reflected. The final common two-slice probability is at most $e^{m_{\rm end}}$ times either density. Hence their overlap and therefore their affinity are at least $e^{-m_{\rm end}}$. With $l=3nT/2$, exactly
$$
 p(a,b)=K^l(a,b)^2/\operatorname{Tr}K^{2l},\qquad
 \int\sqrt{p p'}=
       \frac{\int K^l(a,b)K^l(a,R b)\,da\,db}{\operatorname{Tr}K^{2l}}
       =\frac{\operatorname{Tr}(R K^{2l})}{\operatorname{Tr}K^{2l}} .
$$
The kernel is symmetric and pointwise nonnegative. This proves (1) without a loss from free temporal ends. The compact estimates were used only on ordinary tori. All matches and changes of reference law were performed before any fine limit.

