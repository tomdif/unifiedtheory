# Cancellation in curvature transported on actual spatial trees

27 December 2026 · Proof for review · [Noiseless midpoint estimate](WILSON_NOISELESS_MIDPOINT_TRANSPORT.md) · [One-step input](WILSON_SLICE_CURVATURE.md) · [Earlier coordinate paths](WILSON_CURVATURE_AVERAGES.md)

## 1. Uniform bounds on a spatial cube

Use the original homogeneous Wilson law with $b\ge1$ and the common time-gauge segment of [the product calculation](WILSON_MIDPOINT_JACOBIAN.md). The transverse slice is three-dimensional. Take an embedded cube of $R^3$ vertices with $R$ dyadic and $1\le R\le C_0 b$, repeated through $k$ steps with the same root, $1\le k\le C_0 b$. On each step take any list of distinct spatial links with both ends inside this cube, using any orientations, and real weights $w_i$. Define $F_i=\operatorname{Im}(Y_i X_i^{-1})$ with $X,Y$ the earlier and later slice fields on that step. Use the tree below. Let $U_v^X,U_v^Y$ be the **adjoint transports** from the frame at $v$ to the root along the same tree, computed in the corresponding slice. Put
$$
    L_X=\sqrt b\sum_i w_i U^X_{v(i)} F_i,\qquad
    L_Y=\sqrt b\sum_i w_i U^Y_{v(i)} F_i,\qquad
    L_+=(L_X+L_Y)/2,
$$
where $v(i)$ is the tail of the tested link. Each step uses its own field values. Before gauge fixing, the roots are identified using the intervening straight time links. With $\mathcal C$ the periodic or stationary cost of [the noiseless proof](WILSON_NOISELESS_MIDPOINT_TRANSPORT.md#1-statement), for every fixed $1\le q<\infty$,
$$
 \boxed{\begin{aligned}
     \|L_X\|_q,\ \|L_Y\|_q
           &\le C_{q,C_0}\|w\|_2
                    \left[1+\sqrt{\log\mathcal C}+\sqrt{kR^3/b}\right],\\
     \|L_+\|_q
           &\le C_{q,C_0}\|w\|_2
                    \left[1+\sqrt{\log\mathcal C}+\sqrt{kR^4}/b\right].
 \end{aligned}}                                                     \tag{1}
$$
These are estimates on the actual two slice fields. No noisy transports occur in the conclusion. No spread assumption on the weights enters (1).

For $k=R$ and weights of size $O(R^{-4})$, in stationary time or on a period $p$ with $R<p$ and $(R-1)\log(2+b)\le C_1 p$, this gives
$$
             \|L_X\|_q\le C(R^{-2}+b^{-1/2}),\qquad
             \|L_+\|_q\le C(R^{-2}+\sqrt R/b).                        \tag{2}
$$
In particular the full square-sum scale persists up to $R=O(b^{1/4})$ for either endpoint and up to $R=O(b^{2/5})$ for their average. The common tree and the symmetry of the second reading matter. This estimate does not transfer unchanged to arbitrary path systems.

## 2. Choice of paths and their order

Recursively split the cube into its eight dyadic children. At each split the eight vertices closest to the central point, one in each child, form a unit cube. Connect these vertices by seven edges forming a tree there. At the bottom a singleton needs no edge. Joining the trees of the children this way gives a tree on the whole set, whose restriction to every dyadic subcube is a tree. Its diameter inside a subcube of side $\ell$ is at most $7(\ell-1)$, by the recursion $d(1)=0$, $d(\ell)\le2d(\ell/2)+7$. Indeed movement between the two chosen child connectors uses only the added central tree. Choose any transverse root in the cube. Write $U_v^M$ for the transports on the tree of normalized arithmetic midpoints $\widehat M$.

Orient the tree edges outward from the root, even if the given reading specifies the reverse. Under reversal
$$
        F_{i^{-1}}=-\operatorname{Ad}_{X_i^{-1}}F_i
                  =-\operatorname{Ad}_{Y_i^{-1}}F_i
                  =-\operatorname{Ad}_{\widehat M_i^{-1}}F_i .
$$
Indeed $Y_i X_i^{-1}$ and $\widehat M_i X_i^{-1}$ commute with the imaginary axis $F_i$. Thus on a tree edge the rooted contribution is changed only by a minus sign for each of the three transports. Reverse the weight when necessary. List all tree edges in order of increasing distance of their tails from the root, then all nontree links. On each step all links used in a path to a tested tail now precede it. This gives the ordering for the midpoint estimate.

Write $G_i=\sqrt b\,U^M_{v(i)}F_i$ after these conventions. For any deterministic sublist $I$, [the noiseless estimate (1)](WILSON_NOISELESS_MIDPOINT_TRANSPORT.md#1-statement) gives
$$
       \left\|\sum_{i\in I} w_i G_i\right\|_q\le
              C_{q,C_0}(1+\sqrt{\log\mathcal C})\,\|w_I\|_2 .         \tag{3}
$$
Indeed the paths have length at most $7R$, and the total number of measured entries is polynomial in $b$. In particular within a single step the cost is one, by the endpoint improvement in the product proof. The change in the designated tail of a reversed tree edge is understood for the rest of the proof.

## 3. Changing the endpoint transport on a subpath

For a nonrepeating path of length $l$ in one step write $U^X,U^Y,U^M$ for its three adjoint matrices, $P=(U^X+U^Y)/2$, $Q=(U^X-U^Y)/2$. At each fixed finite $q$,
$$
         \|Q\|_q\le C_q\sqrt{l/b},\qquad
         \|P-U^M\|_q\le C_q l\log(2l)/b \quad(l\ge1).                \tag{4}
$$
Use operator norms inside the $L^q$ norm. For the first estimate apply [the one-step word bound (1)](WILSON_SLICE_CURVATURE.md#1-two-estimates) and the Lipschitz bound for adjoint rotations. In stationary time one can take the periodic limit. For one link the second estimate follows from
$$
         \|( \operatorname{Ad}_X+\operatorname{Ad}_Y)/2
                            -\operatorname{Ad}_{\widehat M}\|
                                \le C |X-Y|^2 .
$$
Indeed the unnormalized adjoint word $z u\bar z$ is quadratic, and $1-|M|^2=|X-Y|^2/4$. Use [the face moments](WILSON_FACE_LAPLACE_ORDER.md). On concatenating two subpaths the averaged matrix is $P_1 P_2+Q_1 Q_2$. Therefore its error is at most the sum of the two subpath errors plus $\|Q_1\|\|Q_2\|$, by contraction. Split into halves recursively. Hölder and the first estimate of (4) at $2q$ bound the sum of these product errors on one level by $C_q l/b$. There are at most $\lceil\log_2 l\rceil$ levels. This proves (4), including cancellation of the first-order changes.

At each vertex define matrices $A_v^X=U_v^X(U_v^M)^{-1}$ and $A_v^+=(U_v^X+U_v^Y)(U_v^M)^{-1}/2$. For $v,z$ in the same dyadic subcube of side $\ell\ge2$,
$$
 \begin{aligned}
       \|A_v^X-A_z^X\|_q
                &\le C_q[\sqrt{\ell/b}+\ell\log(2\ell)/b],\\
       \|A_v^+-A_z^+\|_q
                &\le C_q[\sqrt{R\ell}/b+\ell\log(2\ell)/b].         \tag{5}
 \end{aligned}
$$
For each field, the path root to $v$ is the product root to $z$ followed by $z$ to $v$, since any backtracking cancels. The connecting path has length at most $7\ell$. For the first inequality apply (4) on that path only. For the second expand the average of the two products as $P_1 P_2+Q_1 Q_2$ and subtract $P_1 U_2^M$ before multiplying by the inverse midpoint transports. Use (4) with the root path of length at most $7R$ and the connecting path of length at most $7\ell$. No independence between them is used.

## 4. Telescoping through subcubes

Take a representative vertex in each dyadic subcube, with the root at the largest scale. At the root the correction matrix $A$ is identity. For a chosen endpoint or their average, expand each $A_{v(i)}$ as identity plus the sum of increments from representatives of parents to representatives of children along the nested cubes. Hence the required sum is the full midpoint sum of (3) plus terms
$$
    (A_{z_{\rm child}}-A_{z_{\rm parent}})
                  \sum_{i:\ v(i)\ {\rm in\ child\ on\ one\ step}} w_iG_i.
$$
For a parent scale $\ell$ there are at most $8k(R/\ell)^3$ such terms. Apply Hölder, (5) at order $2q$ and the single-step case of (3) at order $2q$. The squared coefficient sums inside these groups add exactly to $\|w\|_2^2$. Thus Cauchy costs at most $C\sqrt{kR^3}\ell^{-3/2}\|w\|_2$ times the corresponding bracket in (5) at this scale. Summing uses the finite dyadic series
$$
       \sum_{\ell=2,4,8,\ldots}\ell^{-1}<\infty,\qquad
       \sum_{\ell=2,4,8,\ldots}\ell^{-1/2}\log(2\ell)<\infty .
$$
This proves both inequalities of (1). All moment bounds used to change the paths are for one step. The leading term alone uses a comparison through the full time interval.
