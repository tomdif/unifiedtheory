# A second integration by parts for a Wilson boundary

25 December 2026 AST · Proof for review · [First estimate and notation](WILSON_BOUNDARY_WARD.md) · [One-slice estimate](WILSON_SLICE_CURVATURE.md) · [Local seam expansion](WILSON_WEAK_PURITY.md#2-a-local-decomposition-including-derivatives)

## 1. Improved bounds

Use the [two weakened steps](WILSON_WEAK_PURITY.md#1-which-quantity-approaches-one) with $0\le g\le0.7453$, $b\ge1$. In this note put
$$
         B=\sqrt b,\qquad R\ {\rm dyadic},\quad 1\le R\le\sqrt B,
                    \qquad \eta_R=R^{-3}\log(2R).
$$
A boundary patch uses the inward half space. Assume that a radius $100R$ around its center on this side fits without wrapping or reaching the next weak step. An interior version needs a full strong box of that radius and works with arbitrary spatially homogeneous nonnegative coefficients on temporal steps outside the box. All moment norms in the proof are in the **actual** law. Exponents $k$ in these norms are arbitrary fixed finite exponents at least one.

Take a local coordinate tree, a boundary spatial face pair or two tree loops from extra spatial links, at distance at most $h\le R$ from its root on the boundary slice. The variables of interest are real components of the scaled imaginary curvature $Z_f$ or the scaled shortest logs of the tree loops. A loop has polynomial length in $1+h$ and stays in that box. In the interior use a spatial slice in the box. Write $Q$ for a product of two such components and $J$ for a product of three.

Let $D_e=B^{-1}\nabla_e$ in the raw left multiplication frame and $D_{0,e}^*$ be its formal adjoint **using only the strong action**. A field in the formulas below, including its link indices, is supported in the inward patch, independently of the opposite slab. Then
$$
 \begin{array}{lll}
   Q=C_Q+\sum_e D_{0,e}^* W_e+E_Q,
    & \displaystyle\sum_e\|W_e\|_k\lesssim 1,
    & \|E_Q\|_k\lesssim \eta_R,\\[2mm]
   J=\sum_e D_{0,e}^* U_e+E_J,
    & \displaystyle\sum_e\|U_e\|_k\lesssim R,
    & \|E_J\|_k\lesssim R^{-1}.
 \end{array}                                                         \tag{1}
$$
Here $C_Q$ is the same linear Maxwell constant as in [the first estimate](WILSON_BOUNDARY_WARD.md#4-telescope-the-quadratic-product). Unless specified otherwise $\lesssim$ allows $C_k(1+h)^A$ for a fixed finite $A$. No hypotheses on regularity of the sampled field occur. For the bare local identities in (1) the restriction on $g$ is unnecessary. It enters when converting (1) to covariance bounds at the boundary.

For two such sets on opposite sides of the weak step, or on the same sheet at distance at least $300R$, the results include
$$
 \begin{split}
  |\operatorname{Cov}(Q,Q')|&\lesssim \eta_R^2,\\
  |\operatorname{Cov}(Q,J')|&\lesssim \eta_R/R,\qquad
  |\operatorname{Cov}(J,J')|\lesssim R^{-2}.                          \tag{2}
 \end{split}
$$
At $R$ comparable to $b^{1/4}$ the first estimate is $O(b^{-3/2}\log^2(2b))$ for bounded supports. This improves the earlier power $b^{-1}$ even for opposite sites of the very same weak plaquette. For the ordinary interior it gives an $O(b^{-3/4}\log(2b))$ error on the scaled mean price.

The extra power comes from controlling the first nonlinear error as a cross product. Its principal derivative contraction vanishes. We give the estimates explicitly, since taking a norm of the nonlinear error before a second integration by parts would lose this power.

## 2. Frames and their first errors

Use [the compactly supported kernels](WILSON_BOUNDARY_WARD.md#2-a-compactly-supported-smoothing-identity) $\phi_s,\Gamma_s$ and their tests $f_{s,p},v_{s,p},w_{s,p}$ at dyadic $s$. Use $E$ for reflection extension of cochains. On the patch write
$$
   Y_j=B\,\operatorname{Im}\widehat U_j,\quad
   Z_f=B\,\operatorname{Im}\widehat U_f,\quad
   T_{s,p}=\langle f_{s,p},EZ\rangle .
$$
Hats use the coordinate tree rooted at zero with time last. Throughout the proof, estimates at distance $O(t)$ from the root, $1\le t\le C R$, use
$$
   \||1-\widehat U_j|\|_k\le C_k\sqrt t/B,\qquad
   \||1-\widehat U_f|\|_k\le C_k/B                                  \tag{3}
$$
for strong links in that gauge and strong faces, from [the strip proof](WILSON_SLICE_CURVATURE.md#1-two-estimates). All implied radii fit inside $100R$ as counted below. Symbols $A$ in a product $A\times Z_f$ denote one $Y_j$ or one $Z_i$ at the same location up to a bounded number of lattice steps. The cross is the ordinary cross product in the three imaginary quaternion coordinates.

Put $u_e^a=B_x^{-1}a B_x$ for the transported imaginary unit at the tail of link $e$. At distance $O(t)$ the two first-order defects are finite sums
$$
 \begin{split}
    (dZ)_c &= B^{-1}\sum c_{Af} A\times Z_f+O_k(t/B^2),\\
    (d^*Z)^a_e-D_{0,e}^*u_e^a
            &=B^{-1}\sum c'_{Af}(A\times Z_f)^a+O_k(t/B^2).          \tag{4}
 \end{split}
$$
Here $c$ in the first index is a cube, coefficients are deterministic bounded numbers, and $O_k$ denotes a bound in $L^k$. The number of summands is absolutely bounded.

To see (4), for a unit quaternion $U$ use $\operatorname{Re} U=1-|1-U|^2/2$. Two small imaginary parts in a product contribute their cross product to its imaginary part. Conjugation of $Z_f$ by a word of bounded length in nearby links gives $Z_f+2 B^{-1}\sum\pm Y_j\times Z_f+O_k(t/B^2)$ by (3). Apply this to the six-face cube product in [the first argument](WILSON_BOUNDARY_WARD.md#3-actual-fields-and-the-link-identities) and to the base changes in the link derivative. In the cube the pairs of face imaginaries also give cross products of two $Z$'s. All terms dropped have at least two link-small factors multiplying a scaled face, or a higher product of faces at the indicated order. The divergence of $u_e^a$ in the Haar frame is exactly zero. If the path to the tail uses $e$, its last step is $e^{-1}$, so $u_e^a=U_e u U_e^{-1}$ for $u$ independent of $e$. The derivative in direction $i$ is then $[i,u_e^a]$, orthogonal to $i$. Otherwise the frame is independent of $e$.

We also need the following derivative rules. $P_f$ denotes the ordered root path to the base of $f$. Let $\mathcal L_A$ be the union of the incident links and the one or two root paths needed for $A$. It is contained in a fixed number of straight coordinate segments of length $O(t)$.
$$
  u_e^a\cdot D_e A^i
      =\alpha_{e,A}\delta_{ai}
           +{\bf1}_{e\in\mathcal L_A}O_k(\sqrt t/B).                  \tag{5}
$$
The bounded integer $\alpha$ is the signed count in the based loop for $Y$, and is the face incidence for $Z$. For $Z_f$ the error has the more precise form
$$
    B^{-1}\sum c_i A_i
         + {\bf1}_{e\in\mathcal L_{Z_f}}O_k(t/B^2),                    \tag{6}
$$
where the sum has boundedly many components of gauged links of $f$ for direct face hits and components of $Z_f$ for frame hits on $P_f$. Coefficients are bounded and deterministic, with the same incidence restrictions. In particular an unexpanded frame hit alone costs $O_k(1/B)$.

For (5)–(6) freeze the frames in a direct face derivative, expand the four gauged links about one through first order, then differentiate the conjugating frame separately. Every path link itself is gauged to one, and an insertion in it in the transported color $a$ is exactly $\pm a$ in the root frame. A frame derivative therefore gives $\pm[a,Z_f]/B$. In differentiating $Y_j$ the entire gauged word consists of tree links and just one extra link. This proves (5) also for the long based word for $Y_j$. The error bounds here and below use Hölder on boundedly many factors with (3).

## 3. Averaging a face in an arbitrary tree order

For any face $f$ within $C R$ of the root, including faces incident on an ordinary temporal step, we claim
$$
                          \|T_{R,f}\|_k\le C_k/R.                     \tag{7}
$$
The first spatial axis of the tree need not belong to the face. Choose a spatial axis $\mu$ of the face and put it first in the face orientation at a cost of a sign. Let $j\le2$ be the number of preceding axes in the **tree**. In each fixed $\mu$ layer group the preceding coordinates in cubes of side $\ell=\lceil\sqrt R\rceil$. In each group take one such coordinate tuple as anchor. For the new root paths first go to the anchor in the preceding axes, then to the selected $\mu$ layer, then make the $O(\ell)$ corrections to the preceding coordinates in that layer and complete the path along the later axes.

The change of frame at a face is bounded in chord $L^k$ by $C_k\ell\sqrt R/B$. Indeed commute each correction step back across the $\mu$ segment and the later parts of the preceding axes to restore coordinate order, canceling inverse steps. Each interchange with an entire segment is a width-one strip of length $O(R)$, and the correction axes are spatial. All these paths are inside the ordinary patch. This argument also covers negative steps by cancellation along the coordinate line. Multiplying the rotation error by the scaled face costs $O_k(\ell\sqrt R/B)$ by (3). This is $O_k(1/R)$ since $B\ge R^2$.

Within a group the new paths have a common prefix followed by transverse paths of length $O(R)$ and bounded multiplicity. Apply [the moving-frame bound](WILSON_SLICE_CURVATURE.md#4-the-moving-color-frame), dropping the common rotation inside the norm. There are $O(R(R/\ell)^j)$ groups and each has $O(\ell^j R^{3-j})$ slots, each weight $O(R^{-4})$ including after folding the half space. The sum of the square-sum costs is at most $C R^{-3/2}(R/\ell)^{j/2}\le C/R$. The sum of the other costs is $O(\sqrt R/B)$. This proves (7). For the original spatial pair $p,q$ take their common spatial axis first in the tree. As before one has the sharper
$$
            \|T_{s,p}\|_k+\|T_{s,q}\|_k\lesssim s^{-3/2}
                  \qquad(1\le s\le R),                              \tag{8}
$$
using no grouping, with polynomial allowance for $h$ when $s<h$.

## 4. A linear replacement with two bounds on its vector field

For a face $f$ on the patch define $K(e,f)=(1+\operatorname{dist}(e,f))^{-3}$ in the sup metric on base points. In estimates of sums over a constant number of neighborhoods of a cell we allow an absolute multiplier. For any face needed at distance $O(R)$, the dyadic telescope (5) of [the first argument](WILSON_BOUNDARY_WARD.md#2-a-compactly-supported-smoothing-identity) to $R$ gives
$$
       Z_f^a=\sum_e D_{0,e}^* V^a_{0,e}(f)+\rho_0^a(f),\qquad
       V^a_{0,e}(f)=\beta_e(f)u_e^a,\qquad
       \|\rho_0(f)\|_k\le C_k/\sqrt R .                             \tag{9}
$$
Here $\beta_e(f)=\sum_{d<R} v_{d,f}(e)$ over dyadic $d$, so $|\beta_e(f)|\le C K(e,f)$ on a ball of radius $C R$ and it is zero outside. A reflected image cannot be closer than the original cell up to bounded shifts. The sum of the bound over the whole patch is $O(R)$ and over any fixed number of straight coordinate segments is $O(1)$ by the summability of $(1+n)^{-3}$ on a line. To check the error, the terminal term is bounded by (7), and each scale costs $C_k d\sqrt R/B$ by (4). Their sum is $O_k(R^{3/2}/B)\le C_k/\sqrt R$.

There is a more accurate version,
$$
         Z_f^a=\sum_e D_{0,e}^*(V^a_{0,e}(f)+V^a_{1,e}(f))
                         +\rho_1^a(f),\qquad
                        \|\rho_1(f)\|_k\le C_k/R .                   \tag{10}
$$
For $f$ at distance $O(t)$ of the root, $1\le t\le C R$, its correction satisfies
$$
   \|V_{1,e}(f)\|_k \le
      \frac{C_k}{B}
          \sum_{d<R}\sqrt{t+d}
             \sum_{\operatorname{dist}(i,f)\le C d}
                                 d^{-3} K(e,i).                     \tag{11}
$$
Here $i$ runs over faces. The constants in (9)–(11) are uniform in $h$, with the root distance indicated by $t$.

For the proof in each first correction (4) in $\rho_0$ replace just $Z_i$ in $A\times Z_i$ by (9), **at the full radius $R$**. The product rule gives a divergence with coefficients comprising a component of $A$ times $V_0(i)$, and residuals of size $O_k(1)$ per cross product. Indeed $\|A\|_{2k}\le C_k\sqrt R$ and the derivative on $A$ has bounded norm on $\mathcal L_A$ with sum against $K(e,i)$ bounded by a constant. The $O_k((t+d)/B^2)$ error of (4) is also at most $C_k/B$. After summing the tests, total residual cost is $O_k(R/B)\le C_k/R$ plus (7). The stated vector-field bound follows from $|v_{d,f}|+|w_{d,f}|\le C d^{-3}$ and $\|A\|_k\le C_k\sqrt{t+d}$. This establishes (10)–(11) with no repeated infinite expansion.

We record three consequences of (11). For $1\le s\le R$ and $\operatorname{dist}(f,0)\le C(1+h)s$ one has
$$
 \begin{split}
       \sum_e\|V_{1,e}(f)\|_k&\le C_k R^{5/2}/B,\\
       \sup_e\|V_{1,e}(f)\|_k&\lesssim \sqrt s/B,\\
       s^{-4}\sum_{\operatorname{dist}(e,y)\le C s}
                         \|V_{1,e}(f)\|_k&\lesssim 1/(B s^{3/2})
                                      \quad\text{for every }y .      \tag{12}
 \end{split}
$$
The first uses $\sum_e K(e,i)\le C R$ on the patch and $\sum_i d^{-3}\le C d$ in the indicated ball. For the others, any ball of radius $d$ has $K$ sum at most $C d$, by counting shells or summing its largest possible entries. The inner sum in (11) is at most $C/d^2$. Its average on the left in the last line of (12) is also at most $C d/s^3$ by first summing over $e$. Thus the dyadic bound for that line, apart from constants, is
$$
   B^{-1}\sum_{d<R}\sqrt{s+d}\min(d^{-2},d/s^3)
                         \le C/(B s^{3/2}),
$$
splitting at $s$. The supremum bound drops the second argument of the minimum. Also
$$
   \sum_{e\in P}\|V_{1,e}(f)\|_k\le C_k R^{3/2}/B                     \tag{13}
$$
for any fixed number of straight segments $P$, by the line bound on the kernel. The patch sizes suffice. The outer scale tests use radius at most $2R+2$ beyond their centers for $R\ge2$, and two nested replacements each add at most that and a bounded number of incident neighbors. The paths, including those in §3, stay in the spatial and inward temporal coordinate ranges of their endpoints or anchors. Small radii can also be covered by enlarging absolute constants and taking trivial remainders.

A useful further consequence for $A$ within $O((1+h)s)$ of the root is
$$
      A=\sum_e D_{0,e}^* M_e+M',\qquad
       \sum_e\|M_e\|_k\lesssim s R,\qquad
       \|M'\|_k\lesssim s/R.                                         \tag{14}
$$
For a $Z$ this is (10). For $Y$ the ordinary curl $dY$ agrees with $Z$ up to $O_k((1+h)s/B)$ by (3) and multiplication of four links. Sum $dY$ along the bent strip of at most $C(1+h)s$ faces for the given link. All root path links have zero $Y$, so the signed sum gives precisely that $Y$. The extra error $O_k((1+h)^2s^2/B)$ is admissible in (14) since $s\le R$ and $B\ge R^2$. Apply (10) on the strip. The assumptions on the root distance ensure all these faces remain in the patch.

## 5. The nonlinear product at one scale

In the quadratic telescope the first nonlinear terms involve
$$
                   (A\times Z_f)^a\, T_{s,q}^c                       \tag{15}
$$
or the same form with $T_{2s,q}^c$ and exchanged $p,q$. Use $T$ to denote either partner, with (8). Suppose the faces and links of $A,Z_f$ are within $O(s)$ of $p$. We claim that **an average of (15)** with absolute weights at most $C s^{-4}$ on the indicated faces $f$, with boundedly many choices of $A$ per face, is a strong-action divergence with sum of vector-field norms $\lesssim R/s$ plus an error of norm $\lesssim 1/(s R)$.

Use (10) on $Z_f^j$ in $\sum_{i,j}\epsilon_{aij}A^i Z_f^j T$. The divergence coefficients are $A^i T (V_0^j+V_1^j)$ with the alternating signs. Their sum of norms costs $\lesssim \sqrt s\,s^{-3/2}R=R/s$. The $\rho_1$ term costs $\lesssim 1/(s R)$. We check both product derivatives.

**Derivative on $A$.** In the $V_0$ term the leading contraction from (5) is zero since $\epsilon_{aij}\delta_{ji}=0$ for each $i,j$. The remaining contribution has norm at most
$$
       C (1+h)^A s^{-3/2}\sqrt s/B
$$
by the line bound on $K$ and (8). For $V_1$ use the second line of (12) at each of $O((1+h)s)$ links, the bounded derivative in (5) and (8). This gives $\lesssim 1/B\le 1/(sR)$. No cancellation of an unknown vector-field derivative is being assumed. The product rule for the adjoint differentiates only the multiplier outside that adjoint.

**Derivative on $T$.** Write the folded weights in $T$ as $a_i$, with $|a_i|\le C s^{-4}$ and sum of absolute values bounded. The leading $V_0$ incidence is a deterministic number times a component of $A$, with coefficient bounded by
$$
        \sum_i |a_i|\sum_{e\subset i}|\beta_e(f)|\le C s^{-3}.
$$
Indeed any radius $C s$ ball has $K$ sum $O(s)$. Use (14) on that component, adding a divergence of norm sum $\lesssim s^{-2}R$ and remainder $\lesssim s^{-2}/R$.

For the other terms in this derivative one must pay attention to frame paths. Direct face hits with $V_0$ after subtracting the incidence cost $\lesssim\sqrt s\cdot s^{-3}\sqrt s/B$ including $A$. For frame hits the naive line estimate would give $\lesssim\sqrt s/B$. The following averaged estimate applies when the $f$ in (15) is summed against the outer test. We state this explicitly to distinguish it from a uniform bound for an individual face.

If the outer weights on $f$ have absolute value at most $C s^{-3}$ in a ball of radius $C s$ as in (4)–(5) of [the first proof](WILSON_BOUNDARY_WARD.md#2-a-compactly-supported-smoothing-identity), divide their absolute sum estimate by $s$ to use weights $b_f\le C s^{-4}$ with bounded sum. Then
$$
     \sum_f b_f\sum_i |a_i|\sum_{e\in P_i} K(e,f)
                           \lesssim s^{-2}.                         \tag{16}
$$
In fact sum $f$ first at each $e$, obtaining at most $C s^{-3}$, and count $O((1+h)s)$ links on the path. Thus the $V_0$ frame contribution **averaged in $f$** costs $\lesssim\sqrt s\,s^{-2}/B\le 1/(sR)$ up to constants. The $V_1$ direct face cost is $\lesssim\sqrt s/(B s^{3/2})$ by the last line of (12). Its frame contribution costs $\lesssim\sqrt s R^{3/2}/B^2\le1/(sR)$ by (13). These are all the terms.

In precise form, the conclusion for (15) therefore applies to every linear combination with absolute weights $b_f\le C s^{-4}$ supported as in (16), with boundedly many choices of $A$ for each $f$. This is the form used below. The only term requiring the average was (16).

## 6. Completing the quadratic and cubic identities

Telescope $T_{s,p}^a T_{s,q}^c$ in dyadic $s<R$ as in [the first proof](WILSON_BOUNDARY_WARD.md#4-telescope-the-quadratic-product). Each of the two differences is multiplied by the unaltered partner at $s$ or $2s$. The terminal product is $O_k(R^{-3})$ by (8). The direct divergences using $v_{s,p}(e)u_e^a$ have norm sum $\lesssim s^{-1/2}$ at that scale. Their incidence contractions give the Maxwell entry up to the terminal projection pairing $O(R^{-4})$ exactly as before.

For the product derivative beyond the incidence, use (6). Since $\|v_{s,p}\|_\infty\le C s^{-3}$, there are at most $C(1+h)s$ frame or face hits for each partner face, and the partner's weights have bounded sum, the linear terms are components of $A$ with total absolute coefficient $\lesssim s^{-2}/B$. Use (14). The resulting divergence has norm sum $\lesssim R/(sB)$, with remainder $\lesssim 1/(s B R)$. The higher-order part of (6) costs $\lesssim 1/(sB^2)$.

The first errors of (4) enter with total absolute weight $\lesssim s/B$ times precisely an average of (15) of the form (16), since each test has sup norm $C s^{-3}$ and each face occurs only boundedly many times among its local neighbors. Section 5 gives additional vector fields of total norm $\lesssim R/B$ per scale and remainder $\lesssim 1/(BR)$ per scale. Finally, the higher-order errors in (4) multiplied by the partner cost $\lesssim s\cdot (s/B^2)\cdot s^{-3/2}=\sqrt s/B^2$. This proves the first line of (1) for the two face components. Indeed $\sum_{s<R}R/B$ over dyadic scales is bounded, and the error sum is
$$
         \lesssim R^{-3}+\frac{\log(2R)}{B R}
                       +\frac{\sqrt R}{B^2}\lesssim\eta_R .
$$

For a cubic of local $Z$ components in **any** one tree apply (10) to one component. The other two have bounded moments. When a derivative hits either remaining component, the $V_0$ incidence term is a deterministic bounded number times the last component. Apply (10) to that component also. Errors in (5) and all $V_1$ derivative hits cost $\lesssim 1/B$ since all these paths are local to radius $h$ and (12) applies with $s=1$ and polynomial allowance. This proves the cubic line with norm sum $\lesssim R$ and remainder $\lesssim 1/R$. For the base quadratic proof the first spatial axis was chosen common to both faces. They always have one in three dimensions.

Here is the additional precision needed for arbitrary local tree loops or a change of order. In a fixed radius $h$ chart the four-link multiplication formula gives
$$
                  Z=dY+B^{-1}P_2(Y)+O_k((1+h)^A/B^2)
$$
with deterministic homogeneous quadratic $P_2$ of bounded coefficients. This follows by writing each link as $1+B^{-1}Y_j-|1-\widehat U_j|^2/2$ in scalar and imaginary parts and taking the imaginary part. The real quadratic terms alone contribute nothing to it. Summing $dY$ over the tree strips gives a linear operator $K_0$ of polynomial row sums with $K_0 dY=Y$. Thus
$$
      Y=K_0 Z-B^{-1}K_0 P_2(K_0 Z)+O_k((1+h)^A/B^2).
$$
Substitute first the $O_k((1+h)^A/B)$ approximation to $Y$ in the quadratic term. Products along polynomially long local loops obey the same two-term form with a linear leading term in $Z$ and a quadratic next term. For a direct remainder bound, insert $1+(\widehat U-1)$ successively, stop each expanded branch at its third chord, and leave the remaining word unitary. This costs only the cube of the sum of chords. Changing imaginary part to shortest logarithm costs $O_k((1+h)^A/B^2)$ after scaling. Changing a face's tree order uses conjugation by a local root loop and likewise adds a quadratic correction of order $1/B$ and the same remainder. These expansions all use (3) and hold in every fixed finite moment.

It follows that a quadratic in the asserted local variables is a linear combination of face quadratics in their chosen pair trees, plus $B^{-1}$ times local cubics and a remainder $\lesssim B^{-2}$. Apply the cubic line just proved. The added vector-field sum costs $\lesssim R/B$, and the added remainder costs $\lesssim 1/(BR)+B^{-2}\lesssim R^{-3}$. For the cubic itself the leading expansion suffices. This finishes (1). No derivative of a choice of logarithm at the antipode is needed since the final errors there are only used in moment norms.

## 7. The effective weak force

For (2) first integrate the temporal links on the two weakened steps. The remaining measure has log density equal to the strong log density plus $\mathcal W$, the sum of the two seam log integrals. On this measure
$$
       \sum D_{0,e}^* W_e=\sum D_e^*W_e+\sum W_e\cdot D_e\mathcal W .
$$
It matters that $\mathcal W$ has been integrated. The unintegrated derivative would only cost $O(1/B)$. We show
$$
 \begin{split}
    \|D_e\mathcal W\|_k
         &\le C_k B^{-1}(B^{-1}+e^{-cL}),\\
    \|D_j D_e\mathcal W\|_k
         &\le C_k B^{-2}(B^{-2}+e^{-cL})
                    &&\text{on opposite sheets},\\
    \|D_j D_e\mathcal W\|_\infty
         &\le C B^{-2}e^{-c\,\operatorname{dist}(e,j)}
                    &&\text{on one sheet at distinct links}.         \tag{17}
 \end{split}
$$
For the first use [the cube decomposition with derivatives](WILSON_WEAK_PURITY.md#2-a-local-decomposition-including-derivatives). On each cube gauge to local trees as there. The derivative in one layer vanishes at its flat tree values whatever the other layer. For clarity, the differential in any direction in the original links factors through the derivatives of the remaining tree-gauged links, each of which has norm bounded by its word length. The derivative of the function in those remaining links is bounded by a polynomial in the cube radius times the exponential decay factor times the sum of their chords. This follows by varying them on shortest geodesics from one, using the uniform second derivatives and unit left tangent frames. Chords have moment norms bounded by a polynomial in the radius divided by $B$. Only polynomially many cubes per radius touch $e$. This proves the first estimate including the last winding difference. The mixed derivative across sheets vanishes when **either** layer is at its tree identity, since the first derivative there vanishes identically as a function of the other layer. Use the same argument twice with the fourth derivatives and Hölder to gain both chord sums. The final estimate needs only the spatial diameter of supports and uniform derivatives, absorbing polynomial factors into the exponent.

For either line in (1) the change of adjoint therefore adds an error of norm $\lesssim R^{-4}$ times the corresponding vector-field sum up to a constant. Here $B\ge R^2$ and $L\ge 100R$, and all estimates follow by Hölder with the available higher moments. In particular the mean errors are bounded by the respective remainder bounds of (1). When taking a covariance for two disjoint patches, the same argument as [the two-sided identity](WILSON_BOUNDARY_WARD.md#5-two-sides-of-the-weak-step) yields the product of the new errors plus a mixed term involving $D_jD_e\mathcal W$ and the two vector fields. The sign of the mixed term is now positive with this convention for the log density. Neither derivative hits the vector field of the other patch since their supports are disjoint. The mixed term is bounded by $C(1+h)^A R^{-8}$ times the respective norm-sum factors $1, R$ or $R^2$ by (17), using spatial separation for readings on one sheet. This proves (2), including after the separate mean errors are subtracted. In the ordinary interior the adjoint is unchanged and no mixed term occurs.

The replacement in (1) also controls the covariance of a quadratic with an arbitrary test on the opposite sheet by $\lesssim\eta_R$ times its $L^2$ norm. Only one application of the adjoint is needed.

## 8. Scope

These bounds control a boundary observable after a local integration by parts. In particular they are uniform with respect to the number of sites **away** from that patch. They still leave a fixed error once $R$ reaches order $b^{1/4}$. An estimate uniform as separation tends to infinity at fixed $b$, or a proof that the ordinary Wilson transfer has high purity in a box of bounded physical size, would require further work.

## 9. Independent finite checks

The [exact test script](scripts/wilson_boundary_ward.py) has a [stored record](data/wilson_boundary_ward.json). It checks the Fock sign by two computations on a polynomial domain, compares half-space incidences to reflected full-space cochains in all degrees, reduces the six noncommuting cube words, integrates a two-variable mixed-force example and enumerates both wirings of small transfers. Twenty-four scalar comparisons for the improved powers are checked on all three extreme rays of the cone $0\le\log s\le\log R\le(\log B)/2$. Since those comparisons are monomial bounds, their log differences are linear on this cone.

    python3 -B scripts/wilson_boundary_ward.py --check

The [Lean module](UnifiedTheory/Audit/WilsonBoundaryWard.lean) and [axiom list](scripts/CheckWilsonBoundaryWard.lean) cover thirteen finite deductions including the sign for all odd half powers on an invariant domain, the projection step, the alternating contraction, the two-adjoint identity and the finite swap covariance. Lean 4.28.0 reports only the usual three axioms. The finite examples and identities do not certify the analytic estimates or prove the mass gap.
