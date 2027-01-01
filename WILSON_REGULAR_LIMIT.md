# A common intermediate measure for the compact Wilson recursion

26 December 2026 · Research proof for review · [Single integral](WILSON_RADIAL_RECURSION.md) · [Convergent choices of prices](WILSON_PRICE_ANCHORS.md) · [Linear estimate](WILSON_RADIAL_TANGENTS.md) · [Bare sequences](WILSON_DYADIC_SCALE.md)

## 1. Scope and statement

Let $P$ be as in the linear estimate, $u$ fixed, and $B_n$ any bare sequence satisfying [the scale condition (3)](WILSON_DYADIC_SCALE.md#1-a-common-scale-parameter). For $k=n-i$ sufficiently large we have
$$
 b_i=t_k+O(1),\quad x_i=b_i+h_i=t_k+O(1),\quad
                 b_{n-k}\to t_k\quad(k\ \text{fixed}),\qquad
                           t_k=s_P^{-1}(u+k).                           \tag{1}
$$
On the regular cover the only part of the update for the compact logarithm which we shall reassign is the term integrating the incoming tilt. With $A_{i,g}$ the sum of the 16 expectations of a density in the compact law tilted by $g$, as in [the mixed estimate](WILSON_RADIAL_TANGENTS.md#1-the-comparison), the previous assignment is
$$
       K_i f=\int_0^1 A_{i,\rho f}f\,d\rho,\qquad
       f_{i+1}=\mathcal C (r_i+B_i^{\rm tail}+K_i f_i).              \tag{2}
$$
Here $r_i$ is the real anchored error after subtracting the formal terms and $B_i^{\rm tail}$ the exact Taylor conversion tail in [the regular proof (8)–(9)](WILSON_RADIAL_RECURSION.md#3-an-anchored-source-of-order-b-p). $\mathcal C$ subtracts the value at identity. We use the choices of the price proof for all these data. The indices $i$ implicitly also depend on $n$ through the running parameters.

**Claim using the linked estimates.** There are centered regular cover densities $F_k$ for all sufficiently large $k$, independent of the individual sequence $B_n$ with the same $u$, for which the following holds. In any such sequence use $f_0=0$ and replace $K_i f$ in (2) by
$$
 \begin{aligned}
  K_i^{[k]} f
     &=\int_0^1 A_{i,\rho F_k} F_k\,d\rho
       +\int_0^1 A_{i,F_k+\rho(f-F_k)}(f-F_k)\,d\rho .               \tag{3}
 \end{aligned}
$$
Then $J(f_i)\le C t_k^{1-P}$ uniformly. At fixed sufficiently large remaining $k$,
$$
                    f_{n-k}\longrightarrow F_k                       \tag{4}
$$
uniformly on a common regular chord domain, including all fixed external derivative tuples through order four. The same holds in the summed norms at any sufficiently decreased rates. The compact scalar $d_i^{\rm rem}$ obtained by taking the subtracted value in (2) also converges at fixed remaining depth. The identity and regional normalization estimates for the true compact integral apply with this assignment. No formal power series is summed over orders, and the intermediate measure need not be evaluated numerically.

The assertion is an existence result about a useful assignment of a **density**. It does not imply that every assignment, in particular (2) without modification, has the same local limit. The bare integral does not refer to this choice.

## 2. Compactness and passage to fixed remaining depth

We give the margins used in this argument. A finite number of nested domains is sufficient. Use first the original compact proof on a regular chord domain large enough to provide clamping and variation margins for the construction of $F_k$. On a smaller domain run (3), with all its input readings of $F_k$ in the first domain. On a still smaller domain use the vanishing criterion. Finally keep the tests of the marked argument and all quiet clamping thresholds well inside the common domain of convergence. All ordering here is by **fixed** factors, after the finite group lengths and one-step bounds are selected. Choose the displacement radius once, small enough for the strict margins in every such use. In particular the same compact cutoff is used to construct $F_k$ and in (3).

Here is a more detailed domain justification. A group can be ended at any specified index with output set $\mathcal R(d)$ of maximum face chord $d$. The deterministic group estimate holds at every starting depth. Prefix images from $\mathcal R(C_{\rm out}d)$ have chord at most $C_a d$ for a fixed group and small displacements. The full pullback lies inside $\mathcal R(d/C_0)$ as in [the linear estimate §3](WILSON_RADIAL_TANGENTS.md#3-common-regular-sets-and-the-flux-component). Use intermediate sets obtained along this particular succession of stationary maps including margins, gauges and translations, with $C_0$ the clamping constant. A partial group at the fine start requires only the same bounded number of one-step operations, with the initial density zero. The estimates of the regular induction therefore give the same bound on $\mathcal R(d)$ at any prescribed end index. In detail, for an end index $i$ choose the first partial group of size $i\bmod a$ and then whole groups. The first partial group produces weak and strong norms $O_P(x^{ -P})$ from the anchored sources even with its fixed loss, and the proof for the subsequent prefix is unchanged. The formulas at a field in overlapping sets coincide, by induction from the common initial data, since the entire compact integration and each of its evaluated fields coincide. Hence moving the end index does not redefine these densities. One can cover a set $\mathcal R(C d')$ with any required fixed $C$ by choosing $d'$ small enough inside the previous domain. This also supplies the larger sets for comparisons of consecutive clamped cubes. The estimates have uniform constants on the indicated inner sets for all depths. Throughout this argument constants for phase domains may depend on the chosen fixed order.

Consider a family of runs with the estimates of (2), or of (3) once they have been established. At a fixed $k$ the output of the preceding step has uniformly bounded fourth derivatives Lipschitz in each single additional link direction, at every fixed tuple. For the expectations use [the mixed bound (3)](WILSON_RADIAL_TANGENTS.md#2-two-different-densities-in-the-response-argument) at this fixed remaining depth, where $b$ is bounded. For the stand-alone source and tail the one-step laws before the incoming tilt use only smooth regular vertices with all fixed derivative bounds. More explicitly use the exact interpolations (6)–(7) of the regular proof without $K_i f$, and subtract the finite formal expressions. A fifth external derivative gives normalized products of at most five scores with specified slots and derivatives of the anchored observable. Each score with its specified slot has a uniform fixed moment bound by summing the differentiated rows. All denominators here are accounted for by normalized differentiation. Compact cutoff factors are independent of the external field in this chart. The resulting uniform first differences of the fourth derivative suffice. The same argument on finite active sets passes to the cover.

For product compactness, clamping at radius $R$ gives an error bounded by $C e^{-s'R}$ at values and fixed slots through order three on inner domains by [the consecutive-cube argument](WILSON_SYM27_SMOOTH_TRANSPORT.md#2-local-comparison-with-the-flat-field). Given two fields agreeing on this cube, compare a fourth derivative by differencing the third at one of the fixed interior slots. With step $e^{-s'R/2}$ the two errors are bounded by $C e^{-s'R/2}$ by the Lipschitz bound just proved and the third-derivative comparison with a margin. On each fixed clamped cube the uniform bounds and single-link Lipschitz estimates give equicontinuity in its finitely many links. For two nearby sets of link data use short arcs in the margin, using the same clamping on the interpolated links. Equivalently, for the fourth derivative first take the finite difference at a **fixed** small mesh and use uniform continuity of the third derivatives. Thus all tuples are equicontinuous on the product-compact regular set. No continuity estimate for a global fifth-derivative sum is necessary.

Extract on the countable list of $k$, links, tuple orders and a finite real frame at each link. Uniform limits are derivatives of the limiting densities on inner domains by integration on arcs. Exponential slot bounds pass by lower semicontinuity on finite lists, hence on the full sums. Positive slack in the rates yields convergence of the corresponding sums and weighted suprema by truncation. These bounds also justify the ordinary chain rule along bounded link variations by summing finite variations before taking limits. Centering and gauge invariance pass to the limit.

For passage in a one-step equation it suffices to pass in the **values** at each field. The limiting identity may then be differentiated on inner domains. The stationary and formal ingredients converge with their anchors by [the price choices](WILSON_PRICE_ANCHORS.md). In an expectation freeze the vectors outside a fixed large cube to zero. The error at the anchored terms here tends to zero uniformly with its radius. This is the decoupling comparison following [the regular proof (7)](WILSON_RADIAL_RECURSION.md#3-an-anchored-source-of-order-b-p), applied to the interpolated laws with the uniform Hessian and localized observable-gradient bounds. For instance the variation of a local score from cutting off the complement has exponentially small gradient in the distance from the cut on its inner side. Its covariance against the differentiated local observable is summable by the weighted covariance inequality. For (6) there one can first truncate the exponentially summable second index of the pivot. On the remaining finite set use the fixed compact angular coordinates $X=\varepsilon y$ with the actual Jacobian. In the potential, differences of the summed tilt from its value at $X=0$ have a uniformly summable tail in the input anchors by integrating their first derivatives over the finitely many changed links. The same is true of the other action differences. The arguments converge in the product topology, and the limiting densities are continuous there. Thus the integral converges by bounded convergence on that fixed set, with a strictly positive limiting denominator. This applies throughout the compact interpolation parameters with uniform bounds. Removing the finite restriction proves passage in the equation.

## 3. The first trajectory and the new assignment

Choose just one reference sequence satisfying (1) and the bare scale condition, for example $B_n=q^{-1}(n+u)-h_0$ on its large branch. Compute (2). The regular bound is $J(f_i)\le C_P b_i^{1-P}$ and (1) holds for this run. Section 2 gives a diagonal subsequence with limiting densities $F_k$ satisfying
$$
 \begin{aligned}
       J(F_k)&\le C t_k^{1-P},\\
 F_{k-1}&=\mathcal C\left(R_k+\int_0^1 A_{\infty,k,\rho F_k}
                                                  F_k\,d\rho\right). \tag{5}
 \end{aligned}
$$
Here $R_k$ is the limit of $r_{n-k}+B_{n-k}^{\rm tail}$ with the price choices, and $A_{\infty,k,g}$ uses the limiting regular ingredients and actual $t_k$. There is only one anchored $R_k$ for all sequences at this $u$ by the passage in §2 without a tilt. Take a sufficiently high lower index for $k$ and restrict all statements to that tail. Fix this **one** choice of $F$ for every subsequent comparison, even for the reference sequence itself. The construction needs no assumed uniqueness of the limits of (2).

At finite active volume introduce the full tilt by passing first from zero to $F_k$, then along the segment from $F_k$ to the given $f$. Differentiating the negative log integral along a segment gives the expectation of the summed increment. This proves (3) after assignment to the original 16 origins in a cell, with equality of the sum of the densities to the same exact negative log change. If working with subtracted constants on active vectors, restore the two constants at the same origin. Their sum is just the value of $f$ at that origin at zero displacement. The positive measures on the two segments satisfy the same mixed Hessian bounds with a fixed margin when the norms are small.

Here is the induction that supplies this smallness. Write $J_f=J(f)$ and $J_F=J(F_k)$ on the current input domains, and use the analogous $N$'s. By (2) of the linear estimate,
$$
 \begin{aligned}
 N(K_i^{[k]} f-A_{i,0}f)&\le C_P b_i (J_f+J_F)^{5/4},\\
 J(K_i^{[k]} f)&\le C_P (J_f+J_F)^{9/10}(N_f+N_F)^{1/10}
                        + C_P b_i (J_f+J_F)^{5/4}.                   \tag{6}
 \end{aligned}
$$
In the first line the two linear reference terms add at the **same anchor**, including their signs. By (1) and (5), $J_F\le C' x_i^{1-P}$ even at the earliest levels, after choosing the smaller domains specified above. Under a provisional $J_f\le A x_i^{1-P}$, the first line of (6) costs at most $x_i^{-P}$ for sufficiently large $x_i$, since $P\ge24$. The weak and flux induction of [the regular proof (11)–(12)](WILSON_RADIAL_RECURSION.md#4-the-cumulative-flux-direction) therefore gives $N(f_i)\le C_P x_i^{1-P}$ with constant independent of $A$. For clarity, the homogeneous weak operator is still $A_{i,0}$, the same tests have coefficient $C_1$ independent of the order, and the additional term is just another weak source at the anchored-error size. In the second line of (6) the leading coefficient after scaling by $x_i^{P-1}$ is then at most $C_P'(A+C')^{9/10}$. Including the source, centering and a bounded ratio of the adjacent scales, choose $A$ larger than the resulting expression plus a fixed constant. Increase the threshold last. The induction starts at zero and works through any prefix; the argument with initial partial groups in §2 uses only bounded one-step losses for $N$ and the same strong induction. This yields the uniform bounds claimed for the new assignment and for its subtracted scalar.

## 4. Identifying every subsequential limit of the new assignment

Take **any** subsequence of runs computed with (3). Compactness gives a further subsequence with limits $f_k^*$ simultaneously on the smaller domains at all fixed high $k$. By passage in §2 the identity for $f_{k-1}^*$ has the same $R_k$ and exactly the first segment of (5). Subtract (5) at the fixed origin. Writing $h_k=f_k^*-F_k$ gives
$$
        h_{k-1}=\mathcal C\int_0^1
                  A_{\infty,k,F_k+\rho h_k}h_k\,d\rho .               \tag{7}
$$
Both endpoints of this tilt and the difference have $J$ bounded by $B t_k^{1-P}$ with one $B$ independent of the subsequence. Thus [the vanishing criterion](WILSON_RADIAL_TANGENTS.md#4-eliminating-the-initial-condition-at-infinity) gives $h_k=0$ on a common domain for every sufficiently large $k$. The threshold is uniform. Every subsequence has such a further subsequence, proving (4), including derivatives on smaller domains. At a fixed $k$ the tilt identity before centering gives convergence of the subtracted constant, because the full second segment now tends to zero on the arguments at identity. This uses a displacement radius sufficiently small to stay in the common domain. No products of a small per-site difference with the original fine volume occur.

## 5. Normalizations at holes

The high reference used in [the regional calculation (8)–(9)](WILSON_REGIONAL_INSERTIONS.md#4-a-reference-and-the-exact-local-correction) still has the **actual final tilt** $f_i$. Its compact logarithm can be evaluated by the two segments of (3), using for the intermediate density exactly the active sites and common fixed clamps of the final tilt. The interpolation starts and ends at precisely the former measures. At holes the estimates of [the regular proof (13)–(14)](WILSON_RADIAL_RECURSION.md#5-localization-near-prescribed-output-marks) apply to each segment. Indeed the score and mixed Hessian bounds are uniform along both, the anchored increments have the same localization, and the bound comparing clamped completions holds for $F_k$ from its regular norm on a larger domain. Both endpoints use the same excluded-vector normalization $h_b$. The estimates sum over just two segments. The regular comparison in the middle of a quiet box uses (3) too, so the assigned contributions match there.

Consequently the local normalization discrepancies $e_x$ can be chosen by the fixed-radius interpolations and transfers of that proof with these two segments. At fixed $k$ take integer ranges prescribed by $t_k$ as in [the positive representation §4](WILSON_RADIAL_EXTENSION.md#4-fixed-choices-and-precision-of-a-stop). On the fixed admissible data patches these formulas have limits at inputs converging within the regular margins, provided the discrete choices and clamp radii are fixed. Each is a finite collection of compact integrals with positive denominators, converging prices, anchored transfers and the convergence just proved. All common-clamp test thresholds are to be placed strictly inside the domain of (4). Truncated reference sums over bases can use the same fixed geometry in all runs. This proves the assertion on regional normalization. The remaining assertions about the full measure require treating discrete decisions, old insertions and the second, much smaller, regular terms $g$ separately.

