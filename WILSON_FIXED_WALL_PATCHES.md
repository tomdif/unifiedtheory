# A wall estimate using boxes of fixed physical size

28 December 2026 · Wilson geometry · [Local information lemma](WILSON_LOCAL_WALL_INFORMATION.md) · [Stationary trace](WILSON_FINITE_WALL_INFORMATION.md) · [Sufficient condition](WILSON_LOCAL_WALL_CRITERION.md)

## 1. Geometry on the original links

Use a physical spatial rectangle $(r,r,rB)$ with integer $r\ge20$, integer $B\ge2$, and $D\ge4$ ticks per **physical** unit. Take even compatible periods. In the stationary time cylinder use separation $L\ge20$, also a physical integer, $l=DL$ ticks. Write $t,u,v,y$ for time and spatial coordinates. At $y=0,rB/2$ record all wall links along $t,u,v$ in the closed time interval $[0,L]$, including the two tangential spatial cuts at the ends. Let $X',Y'$ be the remaining links of the full spatial cuts at $0,L$.

Partition the record by base vertex in the three wall coordinates. At each wall use the $r^2L$ unit cells in $(u,v,t)$ with integer lower corners. Use half-open cells, assigning bases at $t=L$ to the last cell. Each recorded link has its positive orientation and occurs once. Use a fixed lexicographic ordering of the cells, one wall and then the other. Denote by $W_i$ the links of one cell, $z_i$ the base vertex at its lower corner on the wall, and set
$$
     N=2r^2 L.
$$
For each link of the full four-dimensional lattice measure the maximum coordinate distance of its base from $z_i$ in ticks, using cyclic distances where appropriate. Define the following lists.
* The interior contains all links with distance strictly below $3D$.
* $O_i$ contains all links with distance exactly $3D$.
* Take whichever of $X',Y'$ is closer to the cell time, breaking ties by the earlier one. Let $P_i$ be the interior part of this cut and of all earlier patches together.

Every link of $W_i$ has distance at most $D$. In each plaquette the four base vertices differ by at most one tick per coordinate. Thus the one-layer $O_i$ separates the entire interior from the exterior. The farther time cut cannot enter the interior. The shell does not wrap into itself and the opposite wall never meets the interior. The lists in the conditional information term are disjoint by construction. All of $W_i,P_i,O_i$ lie in a box of side at most $6+2/D$ in physical coordinates, and the bases of $W_i,O_i$ are at least two physical units apart. The inside pins can touch the patch and approach the shell.

## 2. One local observable with its actual marginal law

Define
$$
       C_i=I_{\rm stat}(W_i;O_i\mid P_i),\qquad
                    \mathcal C=\frac1N\sum_i C_i .
$$
These are averages of log density ratios in the **marginal** law of the displayed three lists. Equivalently sample one uniform patch index independently and condition also on this index. No supremum over pin or shell values occurs. The law in these boxes is still inherited from the long physical cylinder. It is not replaced by a free or a periodic law on the small box.

For the Perron transfer on this spatial rectangle one has the exact regulator estimate
$$
 \boxed{\displaystyle
    I_{\rm stat}(X';Y'\mid W)
        \le\log\operatorname{Tr} T^{2l}+2r^2 L\,\mathcal C .}       \tag{1}
$$
Indeed apply [the local lemma](WILSON_LOCAL_WALL_INFORMATION.md) to the selected lists. For the Gibbs property, enclose all the chosen variables in a finite time interval with outer cuts strictly farther out than the boxes. Its density is the Wilson product with Perron boundary functions at the two ends. These boundary functions can couple distant spatial positions but involve only exterior variables for each box. Thus the separation check applies exactly. Use [the stationary bound (3)](WILSON_FINITE_WALL_INFORMATION.md#2-baseline-before-the-wall-record) for the unconditioned term.

At fixed $D$ there are only finitely many relative geometries of the three lists, bounded independently of the lengths. Only relative cells meeting the interior can be pinned, the two cyclic coordinates have finitely many wrap patterns and the clock has finitely many possible distances within reach of an end. The shapes relative to a cell use the same prescription as $D$ changes. The assertion concerns geometry only. Establishing a bound on $\mathcal C$ that survives refinement is a separate dynamical problem.

## 3. Consequence for a later closing

Write $n=rD$ for ticks per scaled unit used in the rectangular comparison. By [the stationary affinity argument](WILSON_FINITE_WALL_INFORMATION.md#1-the-padding-can-be-dropped-from-the-information-bound), for every integer $k\ge l$,
$$
     -\log J(2k/n,B)
              \le 2\log\operatorname{Tr} T^{2l}+4r^2 L\,\mathcal C . \tag{2}
$$
Here $J$ already includes the average of electric flips. The right side has no dependence on $k$. The local measurement cost has no explicit factor of $B$, in contrast to the cost of recording the full endpoint cuts.
