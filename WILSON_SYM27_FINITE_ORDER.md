# Bounded running interactions at any fixed order

23 December 2026 · Research proof for review · [One-loop transport](WILSON_SYM27_ONE_LOOP.md) · [Real Laplace coefficients](WILSON_SYM27_REAL_LAPLACE.md) · [Marked integral](WILSON_SYM27_EXCISIONS.md) · [Marginal coefficient](WILSON_SYM27_BETA.md)

## 1. What is retained

Fix finite $\alpha\ge4$ and an integer $P\ge1$. Use the stationary actions $A_i$ and the one-step stationary interpolation $\widehat U_i(V)$ of the ordinary sym27 rule. Work on the cover in four dimensions, with periodization as in [the stationary proof](WILSON_SYM27_CLASSICAL.md). This note uses the analytic estimates of that proof and [the one-loop transport bound (11)](WILSON_SYM27_ONE_LOOP.md#6-transport-of-a-complete-source). We derive a finite-order recursion. We will use a new pin coefficient $\alpha b_i$ on passing from level $i$ to $i+1$. Every such pin is normalized in the output link. The prescription chooses $b_i$ from the regular expansion, with no dependence on the realized configurations or on the periods.

There exist real numbers $c_{i,l},\lambda_{i,l}$ and interactions $D_{i,l}$ for $0\le l<P$, starting at $D_{0,l}=0$, with bounds **uniform in the level** for each fixed $P$. Put
$$
 \begin{aligned}
     c_i(b)&=\sum_{l=0}^{P-1} b^{-l}c_{i,l},
      & \lambda_i(b)&=\sum_{l=0}^{P-1} b^{-l}\lambda_{i,l},\\
     D_i(U;b)&=\sum_{l=0}^{P-1} b^{-l}D_{i,l}(U),
      & b_+&=b+\lambda_i(b).
 \end{aligned}
$$
In this note the $c_{i,l}$ are constants in the action per **output** site. They are unrelated to the finite parts of the reference regulator calculation. Each $D_{i,l}$ has zero constant and zero marginal Wilson coefficient. At fixed radii $s_P,r_P>0$ each has a representation by [closed words](WILSON_SYM27_CLASSICAL.md#2-algebra-of-closed-paths-with-insertions) with at least two inserted face vectors, with the common bound
$$
      \sum_w |d_{i,l}(w)| e^{s_P n(w)} r_P^{k(w)}\le C_P
$$
per base. Here $n$ is ordinary length, $k$ insertion count. For rough fields use the individual face cutoffs of the word construction, chosen once at a fixed fraction of the final radius. The extended interactions satisfy the bounds for the input correction in [the marked integral](WILSON_SYM27_EXCISIONS.md).

Let $J_i(V;b)$ denote (1) in that integral, using the finite torus prescription and the input $D_i(U;b)$, including the Haar correction. Write $M,m$ for the output volume and shortest period. For the actual allowed output states $(V,\Gamma')$ we claim
$$
 \boxed{\begin{aligned}
 &\left|J_i(V;b)-M c_i(b)
       -\lambda_i(b)\mathcal B_{i+1}(V,\Gamma')-D_{i+1}(V;b_+)\right|\\
 &\hspace{35mm}\le C_P\big(M b^{-P}+M e^{-s'_P m}+|\Gamma'|\big).
 \end{aligned}}                                                      \tag{1}
$$
Here the mark thresholds may be chosen sufficiently small depending on $P$. In the empty-mask case $\mathcal B_{i+1}=A_{i+1}$. In general (1) does not require any perturbative formula for the true integrand in a rough neighborhood. The mark price in the upper estimate for the integral pays for the last error.

The leading increment is
$$
                 \lambda_{i,0}=2d_i
$$
in the notation of [the one-loop calculation](WILSON_SYM27_BETA.md#1-what-is-being-computed). In particular for $b_{i+1}=b_i+\lambda_i(b_i)$ and any consecutive sequence of steps in the large-$b_i$ range, that calculation gives
$$
           b_j-b_{j+h}=\frac{11\log 2}{3\pi^2}\,h+
                      O(1)+ O_P\left(\sum_{i=j}^{j+h-1}1/b_i\right).
                                                                         \tag{2}
$$
This is a statement about the prescription for the coefficients. A separate error estimate is necessary before using the action on a given sequence of volumes.

## 2. Higher-order sources as local functions

For any fixed input $D$ in the class above, freeze a regular $V$ and expand on the free links at its stationary interpolation. The term from evaluating $D$ at the interpolation is denoted by $\mathcal P_i D$. The fresh order-zero term is the determinant. At higher orders the incoming $D$ also occurs in the contractions of (3) of [the real Laplace proof](WILSON_SYM27_REAL_LAPLACE.md#1-a-local-laplace-estimate), through derivatives in the fluctuating variables, along with the Taylor coefficients of minus the log Haar Jacobian. For each fixed $l$, those contractions have the following properties:

1. On the cover their anchored sums have a uniformly bounded closed-word representation after fixed reductions of the radii, allowing a constant and terms of face degree at least two. Bounds can depend on the order and the incoming bounds.
2. The corresponding finite-torus coefficient differs from the periodized cover sum by at most $C_l M e^{-s_l m}$ for regular fields. With deleted sites as in the marked integral, comparison to local word extensions costs an additional $C_l|\Gamma'|$.
3. The regular **value** is gauge invariant and invariant under translations and signed permutations if the input has these properties. Terms in a particular representation need not be symmetrically anchored.

Here is the proof. At any fixed order there are finitely many kinds of vertices with a bounded number of slots. For the classical vertices use the derivatives of the incoming stationary series and of the pin products as in [the operator expansion](WILSON_SYM27_ONE_LOOP.md#31-an-operator-expansion-with-two-endpoints). Take left exponential coordinates at the stationary solution. Each derivative at zero inserts an imaginary test letter at a marked position of an ordinary path or opens one of the face insertions. Repeated derivatives of an exponential at a link give averaged orderings of the letters. Scalar analytic functions of short products on the regular domain have the same property by their series. The additional Haar terms are finite Taylor polynomials in the squared lengths. For the $D$ vertices take the same marked derivatives, using the spare length and face radius exactly as for one fixed stationary step. For $q$ slots this costs a fixed polynomial in $n+4k$ of degree depending on $q$. Each vertex is a sum of real quaternion expressions with the test letters in their own frames, with finite exponential sums in the relative positions of all its slots. Absolute coefficient sums are bounded using a smaller exponent and radius. When holding any one slot fixed the number of translations is covered by the same polynomial.

On each paired edge use the representation $Z\mapsto A Z B$ of the inverse Hessian with the imaginary projections and exponential word bounds of [the one-loop proof, (6)](WILSON_SYM27_ONE_LOOP.md#31-an-operator-expansion-with-two-endpoints). For example the two paired slots are replaced by a sum over $e_a=\mathbf i,\mathbf j,\mathbf k$ of $e_a$ in one frame and the transported projected $A e_a B$ in the other. Expand conjugations and projections linearly. Contract the two occurrences at the first frame by
$$
 \sum_{a=1}^3 e_a Q e_a= Q-4\operatorname{Re}Q,\qquad
 \sum_{a=1}^3\operatorname{Re}(e_a Q)\operatorname{Re}(e_a R)
     =\operatorname{Re}(\bar Q R)-\operatorname{Re}Q\,\operatorname{Re}R .
$$
These follow by the four quaternion basis elements. The first formula handles two slots on one real trace, the second handles different traces. Other test letters can remain inside $Q,R$. Expand a real subexpression by $(Q+\bar Q)/2$ as needed. This procedure terminates with products of closed real expressions. Combine different bases by transporting to the chosen root of the connected contraction. The additional ordinary lengths are at most a fixed multiple, depending on the number of slots, of the total expression length plus a constant: a route along a spanning tree visits only vertex paths and connecting paths of the contracted graph. Repeated visits cost at most a fixed factor. Use a smaller length exponent to pay for all such connectors.

The absolute sum now follows by the rooted tree argument of [the real Laplace proof, §5](WILSON_SYM27_REAL_LAPLACE.md#5-locality-and-changes-in-the-input-data), applied to word norms rather than evaluations. The number of edges with numerical factors from the contraction is bounded at each prescribed order. Purely ordinary closed paths are reduced after subtracting their constant by $\operatorname{Re}W-1=-|W-1|^2/2$ and the telescoped path change. In a single-insertion term subtract the real part of that insertion alone, which is zero, then telescope the ordinary loop. This gives degree at least two with fixed further exponent reductions, as in the determinant proof.

For the finite-volume error use either the local comparison of the real Laplace proof or lift a spanning tree of the connected graph to the cover and sum the winding tails. Any failure of a remaining displacement to agree on the cover requires total length at least the shortest period, up to a fixed order-dependent constant. The same reasoning applies to the diagonal integral for the determinant. In the presence of holes compare each surviving anchor with a regular folded completion on a ball reaching a fixed fraction of the distance to the violations, capped at a fixed fraction of $m$. The coefficient differences and the errors from clipped evaluations are exponentially small in that distance by the vertex bounds and the local inverse comparison. Summing and including the deleted cells gives assertion 2. Reanchoring terms during reduction is dealt with in §4.

For symmetry of the finite coefficients, work first at fixed volume in a small real neighborhood of the stationary solution. Changing the cell trees is a smooth change of quotient coordinates preserving the probability Haar measure left after integration of the internal gauges. A lattice symmetry with the periods transformed maps the stationary solution to the one for the transformed field, up to the corresponding gauge. If the tube shapes change, both contain a neighborhood of that point, and excluding the complement of their intersection changes the fixed-volume log integral by an exponentially small amount at large $b$. This follows from the positive local Hessian and compactness of the small closed tubes, chosen within the stationary neighborhood. Thus all coefficients of its expansion, including the Haar terms, agree. The argument also applies to a polynomial in inverse powers of $b$ for the incoming $D$, by collecting coefficients, or to arbitrary bounded scalar combinations of the incoming actions to retain their mixed terms. Repeating a periodic background $k$ times per direction multiplies the periodized cover sum by $k^4$. The finite-volume errors divided by $k^4$ tend to zero. This proves the asserted symmetry of the cover value. No symmetry of a rough auxiliary transition is used.


## 3. Removing the constant and the marginal part

Subtract the value at flat identity per site on the cover. For a symmetric regular action $H$ of degree at least two put
$$
             \ell(H)=2[B^2]\;\text{density of } H
                                \text{ at uniform flux in plane }12 .
$$
At a uniform abelian curvature, the stationary interpolation divides all angles by four, and there are 16 input sites per output site. Hence $\ell(\mathcal P_i H)=\ell(H)$, while $\ell(A_i)=1$. These statements follow from the constant flux solution in [the running calculation](WILSON_SYM27_BETA.md#2-stationary-background-and-hessians), including each actual pin error being zero. Subtracting $\ell(H) A_j$ at the current level leaves a zero-marginal source.

For use with arbitrary anchors there is a useful way to prove the scalar property of the quadratic coefficient **without averaging the whole density over rotations**. Reduce the degree-two terms to $\tfrac12\langle F,[K]_V F\rangle$ plus terms with at least three insertions by the path changes of [the quadratic reduction](WILSON_SYM27_ONE_LOOP.md#4-separating-the-quadratic-term). Take also constant abelian face angles $B_o$ in all six orientations at once, in the same color direction. The quadratic term per site in these angles is $\tfrac12 B^T K(0) B$, using momentum zero. All connectors preserve the common color on this background.

To justify testing these backgrounds by periodization take $B_o$ rational multiples of $2\pi$ and all periods multiples of the denominators. The abelian links in direction $j$ given by $\exp(\mathbf i\sum_{i<j} B_{ij} x_i)$ are then periodic and have the specified plaquettes. The per-site values of all closed words on the cover depend only on the face angles, since a closed path is a sum of plaquettes in abelian transport. The paths may wrap in projection but are closed on the cover. The series is uniformly continuous on a smaller real flux cube by absolute summability. Its first two derivatives there can be obtained termwise, since the oriented areas cost at most a quadratic polynomial in ordinary path length. The symmetry of the action value therefore gives signed permutation invariance of the quadratic form on the entire six-dimensional space. A sign reversal in one coordinate distinguishes any two different face orientations for a suitable choice of that coordinate. All cross coefficients vanish and the diagonal coefficients agree. This tests the alternating four-index possibility that a quadratic form on ordinary curls alone would miss.

It follows that $K(0)=\ell(H)I$. If $\ell(H)=0$, the flat link Hessian $q=d^* K d$ is $O(|p|^4)$ in momentum: the vanishing gives order at least three, and inversion in midpoint frames makes the symbol even. Use the canonical lift $\mathcal L(q)$ from the one-loop proof. The lift can itself be symmetrized by definition since $q$ is symmetric in the required lattice sense. The difference from the source has zero Hessian and vanishing quadratic kernel at zero. The two-slot division in [the stationary proof, §4.3](WILSON_SYM27_CLASSICAL.md#43-vanishing-of-the-quadratic-discrepancy-in-words) reduces that difference to at least three insertions. All coefficient estimates there apply to this computation, which has already obtained the scalar property without rotating the expression for $H$.

## 4. Anchors and repeated transport

We spell out a locality requirement in (1). Suppose $h_x$ is a representative of one density and $\widetilde h_x$ a simplified version. We need a bound on their **total difference** on arbitrary fields regular outside a specified set $D$ of violating bases, not just equality of total actions when $D$ is empty. The following operations suffice.

* An identity at each anchor between exponentially local formulas on regular fields gives an error at that anchor bounded by $C e^{-c\,\mathrm{dist}(x,D)}$ on clipped data. Use a regular completion in a cube of comparable radius and the tails of both formulas. Near $D$ use the absolute bound. One can also cap the radius at $m/8$, giving the stated finite-period error.
* Reassigning a term from one anchor to another has exactly zero summed cost if the same clipped evaluation is used for both copies. More generally record it as a signed transfer between the two bases, as in [the local comparison, §3.3](WILSON_SYM27_CLASSICAL_LOCAL.md#33-relating-the-two-assignments-of-the-stationary-value). With an exponential in the displacement and in the dependence on other sites, extend the transfer by clipping before changing anchors. Its incoming and outgoing sums cancel exactly. Any remaining identity at each anchor can be treated by the preceding rule.
* All the reassignments used in §3 are of this form. Rotating to an inserted face, taking a transpose at the other end of a connecting path and moving a difference across the inner product travel along the charged paths or one additional lattice step. Combining equal offsets in the face kernels is an identity at the chosen first face. The two-slot homotopy supplies exponentially summable ordinary kernels. Replacing lifts of products by products of lifts is a change of paths with a common anchor. Applying the cube identity is also local at the relevant face. The exponential estimates used before these simplifications cover the original lengths of transferred terms. The insertion of $\mathcal L(q)$ is addition and subtraction of exactly the same lifted action.
* The diagram expressions of §2 can start at a chosen slot. If scalar factors are moved there, the charged connector bound already includes their travel. For the determinant use the diagonal log integral. For $\mathcal P_i H$, project the old bases to the output cells by integer division. Substitutions of ordinary paths and inserted faces act at those original anchors. Projection of a transfer still gives a transfer, with bounded fiber size and exponential tails.

Here is one way to keep the constants uniform also for very old sources. For each independent zero-marginal source at its birth use (11) of [the transport proof](WILSON_SYM27_ONE_LOOP.md#6-transport-of-a-complete-source), using **full groups counted from that birth**. At age a multiple of the fixed group length $a$, represent it as $\mathcal L(q_h)+R_h$ with the bounds there, in particular $O(C\gamma^h)$ for the full word norm for some $\gamma<1$. Between such ages transport this representation by the actual remaining prefix, with the projected original bases and a fixed reduction of the auxiliary radii. This involves only the finitely many lengths $0,\ldots,a-1$ starting from each compressed representation, so no repeated radius loss occurs. All constants, including the local tails, are bounded by $C'\gamma^h$ with adjusted $C'$.

For the last step of a group use the composition of the stationary interpolations. For a gauge-invariant density at an input base the result is the same at that base as for the whole group, and projection of bases composes. The long-path compression and higher-degree substitution [there, (12)](WILSON_SYM27_CLASSICAL.md#52-summation-and-variation-bounds) preserve each projected base, since the replacements are between paths with identical endpoints. The lifted quadratic contribution uses only the independent reduction of
$\mathcal L(q_h)\circ U_{i+h,a}-\mathcal L(q_{h+a})$
if $i$ denotes the birth level. Its coefficient bound, including its transfers, is $O(4^{-h})$ at fixed smaller radii by the quadratic transport estimate. This gives the required uniformly summable error bound for that step. One need not compare two unrelated rotations of a whole unsimplified density. In particular the sum over all ages has a defect cost at most $C |D|$ plus the possible cover tail. This justifies using the cancellation and reassignment rules at every age of a source.

## 5. The triangular recursion

Use a formal variable $z=1/b$ for a single step. Constants per output site will be identified with their extensive actions when added to an interaction. Write $H_{i,0}$ for the new half log determinant on the cover, including its constant. At order $l>0$ let $H_{i,l}$ be the coefficient of $z^l$ in
$$
        \sum_{a=1}^{P-1} z^a Q_a\left(F,\;
              D_i(U(X);b)-D_i(\widehat U_i(V);b)+G_{\rm Haar}(X)\right).
$$
Here $F$ is the centered classical action and $G_{\rm Haar}$ is minus the log Haar ratio as in the integral proof. The definition uses the regular cover contractions only. $H_{i,l}$ depends on $D_{i,k}$ solely for $k<l$. Indeed the lowest displayed power of $z$ is one. This extra power also covers all gradient-square terms from an incoming order-one action.

At order $l$ put
$$
 \begin{aligned}
  T_{i,l}
     &=[z^l]\sum_{k=1}^{l-1}
           z^k\left(1+z\sum_{a<l}\lambda_{i,a}z^a\right)^{-k}
                                              D_{i+1,k},\\
  R_{i,l}^{\rm new}&=H_{i,l}-T_{i,l},\\
  c_{i,l}&=\text{flat density of }R_{i,l}^{\rm new},\\
  \lambda_{i,l}&=\ell(R_{i,l}^{\rm new}-c_{i,l}),\\
  S_{i,l}&=R_{i,l}^{\rm new}-c_{i,l}-\lambda_{i,l} A_{i+1},\\
  D_{i+1,l}&=\mathcal P_i D_{i,l}+S_{i,l} .
 \end{aligned}                                                       \tag{4}
$$
Use empty sums for $l=0,1$ in $T_{i,l}$. The first line converts the time-$i+1$ powers of $b_+$ to time-$i$ powers of $b$. In particular the subtraction in the second line is required. In the last line $\mathcal P_i D_{i,l}$ has zero flat value and zero marginal coefficient, and every $S_{i,l}$ has both properties by construction.

We prove the uniform bounds by induction over $l$, simultaneously at all levels $i$ in a given order. At $l=0$ the fresh term is the determinant of [the one-loop argument](WILSON_SYM27_ONE_LOOP.md#3-one-new-determinant-as-a-local-action), so its marginal coefficient is $2d_i$. All new sources have bounded norms. For each subsequent order §2 and the preceding orders bound $H_{i,l}$ and $T_{i,l}$ at fixed radii for every $i$. In particular $\lambda_{i,l},c_{i,l}$ are uniformly bounded. Apply §3 to the fresh sources and §4 to their iterated images. Their norms sum over ages by the geometric bound, proving the asserted estimate on $D_{i,l}$, with symmetry of its regular value. Only passage to a higher order and the finitely many intermediate phases consume fixed margins in the radii. The choices can be made for the prescribed finite $P$ before fixing the actual mark parameters.

Collecting powers through $z^{P-1}$ now gives (1) on regular fields. Indeed the full correction on the left has coefficient $\mathcal P_i D_{i,l}+H_{i,l}$, and $D_{i+1}(V;b_+)$ has coefficient $D_{i+1,l}+T_{i,l}$. The remaining finite-polynomial terms and the tails of $(1+z\lambda_i)^{-k}$ are bounded by $C_P M b^{-P}$ for large $b$, uniformly also on the clipped extensions. On rough fields apply §§2–4 to the density comparison away from the violating bases, which number at most $C|\Gamma'|$. Replacing the clipped stationary action by $\mathcal B_{i+1}$ costs at most $C|\Gamma'|$ by (8) of [the weighted estimate](WILSON_SYM27_BLENDED.md#3-the-action-and-the-change-of-clearing-test) and bounded prices. This change is multiplied by the bounded increment $\lambda_i(b)$, **not** by $b$. The leading $b\mathcal B_{i+1}$ is retained from the deterministic comparison. These facts prove (1) and the stated uniform recursion. Equation (2) follows by summing the bounded higher-order increments and using the determinant formula.

The argument does not control the growth with $P$. In particular it gives no justification for choosing $P$ proportional to $b$ while keeping the radii fixed.

