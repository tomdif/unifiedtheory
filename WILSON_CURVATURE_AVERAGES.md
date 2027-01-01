# Cancellation across four directions in a Wilson curvature average

25 December 2026 AST · Proof for review · [Schatten estimate](WILSON_LONG_STRIPS.md) · [One-slice calculation](WILSON_SLICE_CURVATURE.md) · [Boundary application](WILSON_SECOND_WARD.md)

## 1. A bound in the original law

Let $B=\sqrt b$, $b\ge1$. Use an $SU(2)$ Wilson torus with spatial plaquettes at $b$ and all temporal steps spatially homogeneous with coefficient in $[0,b]$. Take an ordinary patch of radius $O(R)$, $1\le R\le \sqrt B$, with every face used in transport or measurement at coefficient $b$. A patch can end at the boundary of a weakened step. Take **even spatial periods** whose minimum is at least $C R\log H$, with $H=100 e^6(1+b)^3$ and $C$ large enough for the patch geometry. Require the used time interval to embed. Spatial periods need not agree. Fix a root and a coordinate tree with time last in the patch. Write
$$
          Z_f=B\,\operatorname{Im}(B_x U_f B_x^{-1})
$$
with $B_x$ the tree transporter from the root to the base $x$ of face $f$. Take weights supported in the patch of magnitude at most $C R^{-4}$. Then for all fixed finite $q\ge1$, any fixed $\epsilon>0$,
$$
   \boxed{\displaystyle
       \left\|\sum_f a_f Z_f\right\|_q
            \le C_{q,\epsilon}\big(R^{-2}+R^\epsilon/B\big).}       \tag{1}
$$
If the orientation is fixed and the first axis of the tree belongs to the face, $R^\epsilon$ can be replaced by $\log(2R)$. The implicit constants allow fixed enlargement factors for the patch and the weight bound. The estimate also covers a reflected half box by folding the tests first. As usual, finite ranges of bounded $b$ can be covered by constants using the single-face bound.

The square-sum gain for a four-dimensional average is $R^{-2}$. The [single-slice argument](WILSON_SLICE_CURVATURE.md#5-averaging-four-coordinates) on its own yields $R^{-3/2}$ and an error $\sqrt R/B$. Here the cancellation in the fourth direction uses a skew perturbation on the actual finite circle. We keep track of the effect of symmetrizing the moving frame.

## 2. A moment bound for a skew insertion in a transfer

Use a spatial clock $\mu$ of even period $p$. Write $U$ for the unprojected transfer, $P_S$ for the projection imposing gauge invariance outside $S$, and use
$$
       Z=\operatorname{Tr}P_\varnothing U^p,\qquad
       W=H^{|S|/p}Z^{1/p},\qquad
       \|P_S U\|_{\mathcal S_p}\le W .
$$
This is [the gauge cost](WILSON_LONG_STRIPS.md#2-removing-just-the-necessary-gauge-averages). Here $S$ consists of one common root on the transverse lattice. On a single step write $X,Y$ for the two slice fields in temporal gauge for this clock. Use distinct transverse slots $e$ crossing at $b$. For each one choose a path $B_e(X)$ from the root to its tail, of length $\le C R$ with bounded multiplicity and using only transverse slots crossing at $b$. Let $u$ be a fixed imaginary coordinate unit. Put
$$
 v_e(X)=B_e(X)^{-1}u B_e(X)X_e,\quad
 F(X,Y)=\frac B2\sum_e a_e[v_e(X)+v_e(Y)]\cdot(Y_e-X_e),\quad
 \lambda=\sqrt R/B,\quad \sigma=\|a\|_2+\lambda\|a\|_1 .            \tag{2}
$$
The $a_e$ are arbitrary real weights in one layer. $F$ is skew and invariant under simultaneous gauge outside $S$. Thus the operators with kernels $U(X,Y) F(X,Y)^j$ commute with $P_S$. Write $C_j$ for these operators compressed by $P_S$. We show
$$
           \|C_1\|_{\mathcal S_p}\le C W\sigma,\qquad
           \|C_2\|_{\mathcal S_p}\le C W\sigma^2 .                  \tag{3}
$$
All estimates in §§2–4 hold for $p\ge4$ even. A superscript power on an operator means composition. An insertion in its kernel will always be indicated separately.

### The positive cyclic measure

Use the positive measure on cyclic chains of $p$ unprojected steps with the closing gauge averaged outside $S$. Divide by $W^p$. Its mass is at most one. The final crossing is read using the transformed closing field. For a common nonnegative symmetric simultaneous-gauge-invariant insertion $J$ outside $S$, the integral of its product on every step equals
$$
      W^{-p}\operatorname{Tr}\big(P_S\, U[J]^p\big)
        = W^{-p}\|P_S U[J]\|_{\mathcal S_p}^p ,
$$
where $U[J](X,Y)=U(X,Y)J(X,Y)$. This uses even $p$ and commutation. If an operator kernel is pointwise dominated in absolute value by $U[J]$, its compression has Schatten norm at most $\|P_S U[J]\|_{\mathcal S_p}$. Indeed the averaging projections preserve the pointwise inequality and one can expand the trace of the $p/2$ power of the adjoint product. We use this even if the dominated kernel does not commute with the projections.

There is a constant for every fixed $s>0$ bounding the $p$th root of the product integral of $(B|Y_e-X_e|)^s$ on every step, uniformly in $e$. Pointwise the factor together with its crossing Gaussian is bounded by $C_s$ times the Gaussian with coefficient $b/2$. As a positive operator this latter kernel is bounded above by four times the original kernel. In $\mathbb R^4$ the Fourier density of the wider Gaussian is at most four times the original Fourier density by the Gaussian integral. Restrict the Gram comparison to quaternions of norm one, multiply by the other positive kernels and the two static half weights, and compress by $P_S$. The widened kernel is still invariant under simultaneous gauge on the two layers. Its $p$-norm is therefore at most $4W$ by positive eigenvalue comparison. The pointwise and operator comparisons together prove the claim.

### Keeping an odd number of marked factors

Take $N=6$ and $\alpha=N(p-1)/p$. Define $M\ge0$ by
$$
           M^{N(p-1)}=W^{-p}\operatorname{Tr}(C_N^{p-1} C_0).
                                                                    \tag{4}
$$
The right side is nonnegative by the cyclic integral. By cyclicity it is the product integral of $|F|^N$ on all but **any one** of the $p$ steps. Hölder over the $p$ placements shows that the product integral of $|F|^\alpha$ on all $p$ steps is at most $M^{p\alpha}$. More generally, if $j\le N-2$ and at most $N$ extra differences $B|Y_e-X_e|$ are put on each step with the same labels, the $p$th root of the product integral with insertion
$$
                |F|^j\prod_{\ell=1}^s B|Y_{e_\ell}-X_{e_\ell}|
$$
is at most $C M^j$. Indeed $j/\alpha\le 8/9$ since $p\ge4$. Use exponent $60$ for each extra difference and the bound on the total mass. The same estimate holds with no extra differences. Absolute kernel domination thus bounds the norms in (3) by $W M^j$ for $j=1,2$.

For a self-adjoint correction $E$ on the compressed space such that $C_N\preceq E$, (4) implies
$$
                       M^N\le \|E\|_{\mathcal S_p}/W .               \tag{5}
$$
Indeed the power $p-1$ is odd. In its pairing with the positive $C_0$ discard the negative eigenvalues of $C_N$ for an upper bound, use Hölder and bound the positive eigenvalues by those of $E$ through the min-max principle. This gives $\operatorname{Tr}(C_N^{p-1} C_0)\le \|E\|_{\mathcal S_p}^{p-1} W$. No positivity as an operator is asserted for the kernel with insertion $F^N$.

## 3. The normal-ordering correction

Apply [the skew-symbol identity](WILSON_SLICE_CURVATURE.md#2-a-sign-in-the-even-moments-of-a-kernel) before compression, now as a kernel identity. In coherent vectors the normally ordered operator with symbol $F(X,Y)$ is formally skew because $F(Y,X)=-F(X,Y)$. Its sixth power gives a nonpositive form. After normal ordering, multiplication by the other Gram factors and compression, this says
$$
                  C_N\preceq E,\qquad
        \|E\|_{\mathcal S_p}\le C W\sum_{s=2}^N M^{N-s}\sigma^s .    \tag{6}
$$
Here $E$ is minus the sum of terms with at least one contraction. It is self-adjoint by the sign identity. We detail the norm bound because the direction of (5) alone would be insufficient.

Every contraction joins a $Y$ derivative on an earlier copy of $F$ to an $X$ derivative on a later copy, with a common coordinate and factor $B^{-2}$. There are at most $(N^2)^l$ ordered patterns of $l$ pairs and the multiplier is $1/l!$. Write $s$ for the number of touched copies. In the kernel leave the $N-s$ untouched factors intact. In each touched copy expand (2), choosing one slot label, one real component, and one layer for the frame. Every derivative hits either a frame or a difference. If the difference is hit once it leaves a factor of size at most $B$ and the coordinate index is restricted to this slot. If untouched keep $B|Y_e-X_e|$. Derivatives of a frame polynomial evaluated on unit links cost at most $C^j$ at order $j$ for specified indices by bounded multiplicity, and vanish outside its $O(R)$ slots. Absolute kernel domination and the product estimate after (4) applied term by term thus pay $C W M^{N-s}$ for the intact factors and unhit differences.

The remaining counting with labels obeys the following rules, up to constants per pair or touched copy.

* A pair hitting two differences forces their slot labels to coincide. Sum those two weights at cost $\|a\|_2^2$, and their two $B$ factors cancel the pair price.
* A pair hitting two frames costs $O(R/B^2)=O(\lambda^2)$ uniformly for fixed labels.
* A pair hitting one difference is directed from that slot to the frame slot. The cost before summing labels is $1/B$, and the tail label has at most $C R$ choices for a fixed head.

Each vertex has at most one outgoing arrow, and two-difference vertices have none. Delete arrow tails with no incoming arrows one at a time. Each deletion pays at most $C\lambda\|a\|_2$ by Cauchy even when the head label has not been summed. Remaining arrows form disjoint directed cycles, each vertex paying at most $\|a\|_1/B$. Vertices with no outgoing arrow and no two-difference pair cost $\|a\|_1$ each. Each such touched vertex has an incidence either as the head of a removed arrow or on a two-frame pair. Assign to it one distinct spare $\lambda$ from that arrow or pair. This supplies the claimed power $\sigma^s$ since $\lambda\le1$. This reasoning is valid with repeated labels because the frame costs were uniform and all differences were estimated jointly in the product integral. Summing the remaining constants $C_N^l/l!$ proves (6).

By (5)–(6), $M^N\le C\sum_{s=2}^N M^{N-s}\sigma^s$. If $M>\sigma$ divide by $M^{N-2}$, giving $M\le C'\sigma$ also in that case. This proves (3).

## 4. Adding many layers

Use the same root in the transverse lattice on consecutive layers, connected through the clock by straight links. At most $k\le p/\log H$ consecutive steps are used, with weights and paths allowed to vary by layer. Denote the corresponding signed scalar variables by $F_i$ and the scales from (2) by $\sigma_i$. All readings use the common frame after temporal gauge on this interval. We prove
$$
       \left\|\sum_{i=1}^k F_i\right\|_q
                  \le C_q\left(\sum_i\sigma_i^2\right)^{1/2} .      \tag{7}
$$
Take $A=(\sum_i\sigma_i^2)^{1/2}>0$, omitting zero readings. The polynomial $P(x)=1+x+x^2/2$ is positive. For every real $t$,
$$
   \big\|P_S U[P(tF_i)]\big\|_{\mathcal S_p}
           \le W(1+C t^2\sigma_i^2).
$$
Indeed $C_1$ is skew, so [the bound for a skew perturbation](WILSON_LONG_STRIPS.md#5-a-quadratic-bound-for-a-skew-perturbation) applied to $C_0+t C_1$, followed by (3) for the quadratic term, proves this. In the original law we can insert $P_S$ between the marked steps, since their kernels commute with it and the remaining unmarked interval has the full gauge projection. Thus by Schatten Hölder on the $p$ steps,
$$
     \mathbb E\prod_i P(\pm F_i/A)
        \le H^{k/p}\prod_i(1+C\sigma_i^2/A^2)\le e^{1+C}.           \tag{8}
$$
The normalization is the actual $Z$ and the two signs in (8) are taken separately.

For real $x$, $\log P(x)\ge x-6 x^2$. For $|x|\le1/2$ use $P(x)\ge1+x$ and the elementary logarithm bound. Otherwise use $P\ge1/2$ and $x-6x^2\le-1$. Hence the positive part of
$$
        \pm A^{-1}\sum_i F_i-6 A^{-2}\sum_i F_i^2
$$
has all fixed moments bounded by (8). Also $\|F_i\|_{2q}\le C_q\sigma_i$ by the [single-layer skew estimate](WILSON_SLICE_CURVATURE.md#4-the-moving-color-frame). For detail the first half of (2) is the unsymmetrized reading there. Reversing the two layers and the sign yields the other half since the one-step marginal in that frame is symmetric. Each step of the common temporal gauge has the same bound, as the norm of the vector of three color components is invariant under the simultaneous residual gauge. Consequently $\|\sum_i F_i^2\|_q\le C_q A^2$. This proves (7). The quadratic polynomial in (8) avoids having to bound arbitrarily high exponential moments of the frame.

## 5. Removing the symmetric frame

Take faces of orientation $(\mu,\nu)$ with $\mu$ spatial, and put $\mu$ first in the coordinate order. Work in temporal gauge for this clock on a consecutive window containing all marked layers and the root. It has length $O(R)$, hence satisfies the bound of §4 by the period hypothesis. In each layer the frame after the common prefix is a transverse path in the array $X$. The desired reading for a slot $e$ uses the rotation by $B_e(X)$ of the vector
$$
                       Z_e^0=B\,\operatorname{Im}(Y_e X_e^{-1}).
$$
We use the orientation traversing $\mu$ first. Reversal changes the sign. The symmetric reading (2) is the average of the rotations by $B_e(X)$ and $B_e(Y)$. This follows by the quaternion dot product since the imaginary parts of $Y_eX_e^{-1}$ and $X_eY_e^{-1}$ are negatives.

There are $O(R^3)$ slots per layer with weights $O(R^{-4})$. In (7),
$$
          \sigma_i\le C(R^{-5/2}+1/(B\sqrt R)),\qquad
                \left(\sum_i\sigma_i^2\right)^{1/2}
                         \le C(R^{-2}+1/B).                       \tag{9}
$$
For the error between the two frames, on each of the at most three signed coordinate legs split its length by binary expansion in decreasing powers of two. Each slot uses at most one segment of any dyadic length $d$ per leg. Telescope the rotation product, taking the prefix in $Y$ and the suffix in $X$ at the segment being changed. Group the slots sharing the same prefix and segment **as paths**. At fixed $d$ and leg there are at most $C R^3/d$ groups. In fact at most two earlier coordinates have been completely fixed, the sign has two choices and the starting displacement on the current leg is a multiple of $d$ of size $O(R)$. Later coordinates are left free.

For a group $G$ write $a_G$ for its weights, and omit the common rotations of the prefix in taking norms. The difference of the two segment rotations has $L^{2q}$ norm at most $C_q\sqrt d/B$ by the [one-step strip moment](WILSON_SLICE_CURVATURE.md#1-two-estimates) and the Lipschitz bound for quaternion conjugation. The following sum with the remaining suffixes in $X$ has $L^{2q}$ norm at most
$$
                    C_q(\|a_G\|_2+\lambda\|a_G\|_1)
$$
by the one-slice moving-frame estimate. The suffixes start at a common site. Apply Hölder before summing groups. Each slot occurs at most once for the specified leg and length, so the group square norms sum to at most $C(R^3/d)^{1/2}R^{-5/2}$ **when summed as norms**, by Cauchy. The absolute weight sums total at most $C R^{-1}$. Consequently the error summed over $O(R)$ layers, all legs and all dyadic lengths is bounded by
$$
       C_q\sum_{d\lesssim R}
             \frac{\sqrt d}{B}\left(\frac1{\sqrt d}+\lambda\right)
                   \le C_q\left(\frac{\log(2R)}{B}+\frac R{B^2}\right),
                                                                    \tag{10}
$$
where the sum is dyadic. Together (9)–(10) give the estimate with $\log(2R)$ for the chosen order. This part uses only the single-step moment estimates and the operator comparison, with no bound for a wide rectangle.

## 6. An arbitrary coordinate order with time last

For each orientation choose a spatial axis $\mu$ of that face. There are $j\le2$ axes before it in the given order, all spatial. Move $\mu$ first, preserving the relative order of the others. The two paths now differ by the order of the $\mu$ segment and the earlier $j$ segments. Group the faces by the $\mu$ layer and the $j$ preceding coordinates. There are at most $C R^{1+j}\le C R^3$ groups. The old and new path prefixes are common on each group and end at the same site. Their difference in chord has $L^{2q}$ norm at most
$$
                         C_{q,\epsilon} R^{1/2+\epsilon}/B
$$
by at most two applications of [the long rectangle bound](WILSON_LONG_STRIPS.md#7-higher-moments-of-a-rectangle-at-a-weak-boundary). The periods and ordinary patch assumptions suffice after allowing the fixed geometric constants. The remaining paths in the group lie in one $\mu$ layer and start at that common site. Apply the same suffix estimate as in §5. The sum of group Euclidean norms is at most $C R^{3/2}R^{-2}$, since the full weights have Euclidean norm at most $C R^{-2}$. The absolute weights total $O(1)$. Thus the total error is
$$
      C_{q,\epsilon} R^{1/2+\epsilon}B^{-1}
                  (R^{-1/2}+\sqrt R/B)\le C'_{q,\epsilon} R^\epsilon/B .
$$
Combining with (9)–(10) proves (1). The loss in the order change is small because **at least one coordinate remains free** even in the last possible spatial position. The same reasoning applies to signed coordinate legs and negative spatial displacements. The orientation and folding signs are included in the scalar weights.


## 7. Checks and scope

[The replay script](scripts/wilson_curvature_averages.py) with the option `--check` compares [the recorded results](data/wilson_curvature_averages.json). The checks include 54 cyclic products, 1,536 exact quaternion frame identities, 41,731 paths for the prefix count, and 144 numerical matrix tests of the skew calculation. [The Lean module](UnifiedTheory/Audit/WilsonCurvatureAverages.lean) includes the scalar steps for the odd power, absorption, polynomial test, group count and tree change. All 17 statements, including those for the [Ward application](WILSON_LONG_WARD.md), compiled and the [axiom check](scripts/CheckWilsonCurvatureAverages.lean) listed only the three standard axioms. The integral estimates, normal ordering and operator arguments above are mathematical arguments for review.

