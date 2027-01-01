# Boundary Ward estimates at the square-sum scale

25 December 2026 AST · Proof for review · [Four-direction averages](WILSON_CURVATURE_AVERAGES.md) · [Previous estimates and notation](WILSON_SECOND_WARD.md) · [Weak-seam application](WILSON_WEAK_PURITY.md)

## 1. Boundary replacement and purity

Use the spatially homogeneous actual Wilson law of [the weak experiment](WILSON_WEAK_PURITY.md#1-which-quantity-approaches-one), with ordinary strength $b\ge1$, two weakened temporal steps at $0\le g\le g_*=0.7453$, time length $2L$, spatial lengths $4L$, volume $V=(4L)^3$. Let $B=\sqrt b$. Choose a dyadic $1\le R\le\sqrt B$ such that $L\ge C_0 R\log(2b)$ for a sufficiently large absolute constant. Define
$$
          \eta=R^{-2}\log(2R).
$$
As in [the second Ward proof](WILSON_SECOND_WARD.md#1-improved-bounds), $Q,J$ are quadratic and cubic products of real components of scaled spatial curvature $Z$ or scaled local tree-loop logarithms, on a slice incident to a weak step, in a radius $h\le R$ of a common root. Use $D_e=B^{-1}\nabla_e$ with left multiplication, $D_{0,e}^*$ its adjoint in just the strong action. Write $\lesssim$ with constants allowed to depend on any fixed moment order and polynomially on $1+h$. The fields below are supported in an inward ordinary patch of radius $C R$ and use only its links. For every fixed finite moment order $k$,
$$
 \boxed{\begin{array}{lll}
     Q=C_Q+\sum_eD_{0,e}^*W_e+E_Q,&
          \displaystyle\sum_e\|W_e\|_k\lesssim 1,&
                                   \|E_Q\|_k\lesssim\eta^2,\\
     J=\sum_eD_{0,e}^*U_e+E_J,&
          \displaystyle\sum_e\|U_e\|_k\lesssim R,&
                                   \|E_J\|_k\lesssim\eta .
       \end{array}}                                                  \tag{1}
$$
The constant $C_Q$ is unchanged from the [Maxwell projection](WILSON_BOUNDARY_WARD.md#4-telescope-the-quadratic-product). The unintegrated identities also work on interior ordinary patches. The restriction on $g$ is used to convert them into the following covariance estimates. On opposite sheets or on one sheet at separation $\ge C_1R$,
$$
 \left|\operatorname{Cov}(Q,Q')\right|\lesssim \eta^4,\qquad
 \left|\operatorname{Cov}(Q,J')\right|\lesssim \eta^3,\qquad
 \left|\operatorname{Cov}(J,J')\right|\lesssim \eta^2 .              \tag{2}
$$

For $L\ge C_0 b^{1/4}\log(2b)$ we obtain
$$
 \boxed{\begin{split}
     0\le-\log P_g&\le C g^4 V b^{-4}\log^4(2b),\\
     \|F_g\|_2&\le C g^3\left(\sqrt V+V b^{-1}\log^2(2b)\right).
 \end{split}}                                                       \tag{3}
$$
Here $P_g$ compares the periods with four and two equally spaced weakened steps, and $F_g$ is the centered exterior conditional expectation of the sum over both weakened steps of their plaquette readings times $b$. With [the previous small-box result](WILSON_WEAK_PURITY.md#7-improvement-from-the-second-ward-estimate) this gives
$$
       \inf_{0\le g\le g_*} P_g \longrightarrow 1
       \qquad\left(b,L\to\infty,\quad
                     L=o\big(b^{4/3}/\log^{4/3}(2b)\big)\right).     \tag{4}
$$
The same uniform limit holds for the neutral and matching traces. This enlarges the **weakened** starting range. Nothing in (3) estimates $P_b$ at the full strength when $b$ is large.

## 2. The two kernel bounds that will be used

We use the [compact smoothing identity](WILSON_BOUNDARY_WARD.md#2-a-compactly-supported-smoothing-identity) and the [tree derivatives and cross products](WILSON_SECOND_WARD.md#2-frames-and-their-first-errors). We recall their relevant content to specify all estimates. Use a coordinate tree with time last. A hat denotes the link in that frame. At root distance $O(t)$ the strong link variables $Y=B\operatorname{Im}\widehat U$ have norm $O_k(\sqrt t)$ and strong face variables $Z=B\operatorname{Im}\widehat U_f$ have norm $O_k(1)$. Let $A$ denote either kind. The color unit transported into a link's left frame is $u_e^a$.

Write
$$
             K_j(x,y)=(1+\operatorname{dist}(x,y))^{-j}
$$
for distance of base points in the sup norm. Constants accommodate bounded shifts. We use in four dimensions
$$
 \sum_i K_{5/2}(f,i)K_3(i,e)\le C K_{3/2}(f,e),\qquad
       \sum_{i\in\text{ball of radius }s} K_j(i,e)
                           \le C_j s^{4-j}\quad(0<j<4).            \tag{5}
$$
The first follows by summing near each endpoint to half their distance and using dyadic shells outside the two balls, separating the remaining comparable distances from those larger than twice the distance. For bounded separation use summability of the power $11/2$. The second follows by counting shells about $e$ up to $O(s)$ or using the lower bound on distance when the ball is farther away. On any fixed number of straight coordinate segments the sum of $K_j$ is bounded uniformly for $j>1$.

For a given face $f$ use $T_{s,f}$ for the smoothed curvature $\langle \phi_s(\cdot-f),EZ\rangle$, where $E$ reflects cochains at a free boundary with their orientation signs. The tests of $d^*Z$ and $dZ$ in $T_{s,f}-T_{2s,f}$ have sup norm $C s^{-3}$ with support at distance $O(s)$ after folding. The $d^*Z$ test is called $v_{s,f}$. The sum $\beta_e(f)=\sum_{s<R}v_{s,f}(e)$ over dyadic scales is bounded by $C K_3(f,e)$ and supported at distance $O(R)$. We allow $T_{1,f}=Z_f$. When the **first spatial axis is on the face**, [the strengthened layer estimate](WILSON_CURVATURE_AVERAGES.md#5-removing-the-symmetric-frame) gives
$$
          \|T_{s,f}\|_k\lesssim s^{-2}\log(2s)\qquad(1\le s\le R)   \tag{6}
$$
for $f$ within distance $h$ of the root. If $s<h$ the single-face bound suffices with polynomial allowance. This estimate also works at $s=R$ for a new tree rooted at $f$ on a different orientation. We do not need the arbitrary-order power loss in the four-direction estimate.

In the smoothed divergence replace each $(d^*Z)_e^a$ by $D_{0,e}^* u_e^a$ plus the first nonlinear terms. Both this error and $dZ$ are sums of boundedly many terms of the form
$$
                   B^{-1} c\, A\times Z_i+ O_k(t/B^2)              \tag{7}
$$
at distance $O(t)$, with deterministic bounded $c$ and bounded offsets between $A,Z_i$ and the cell being tested. In particular there is **always a face factor** in this first correction. For each component,
$$
       u_e^a\cdot D_e A^j=\alpha_{e,A}\delta_{aj}+O_k(\sqrt t/B)
                                                                      \tag{8}
$$
with bounded deterministic incidence and support in a fixed number of straight segments, the root paths and cell links. For a face the error in (8) is a deterministic linear combination of nearby $Y$ or the face $Z$ divided by $B$, plus $O_k(t/B^2)$ with the same support. The frame hits themselves cost only $O_k(1/B)$. These are [equations (4)–(6) there](WILSON_SECOND_WARD.md#2-frames-and-their-first-errors).

## 3. Re-rooting and three substitutions

Fix a **parent** coordinate tree with time last. For a strong face $f$ at distance $O(t)$ from its root, $1\le t\le C R$, we will use a linear identity
$$
 Z_f^a=\sum_e D_{0,e}^* V_e^a(f)+\rho^a(f),\qquad
       \|\rho(f)\|_k\le C_k\eta,\qquad
       \|V_e(f)\|_k\le C_k K_3(f,e).                               \tag{9}
$$
The vector is supported within $O(R)$ of the face as a function of its **differentiation index**, with coefficients using also the root paths. In the parent frame its leading part and error satisfy
$$
   V_{0,e}^a(f)=\beta_e(f)u_e^a,\qquad
   \|(V-V_0)_e(f)\|_k\le \frac{C_k}{B}
            \big(\sqrt t\,K_2(f,e)+K_{3/2}(f,e)\big).               \tag{10}
$$
In particular, over any fixed number of straight segments the error sums to $O_k(\sqrt t/B)$. Its average in any ball of radius $s$ with weights bounded by $C s^{-4}$ at $t=O((1+h)s)$ is $\lesssim 1/(Bs^{3/2})$ by (5). The whole sum of vector norms in (9) is $O_k(R)$.

Here is a finite iteration proving these assertions. At a face being solved choose a **new tree rooted at its base point** with a spatial direction of this face first and time last. Write this identity in the new tree, in vector color notation, using (6) at the terminal scale and (7) in the telescope:
$$
      Z_f=\sum_e D_{0,e}^* V^{\rm new}_{0,e}(f)
                +B^{-1}\sum_i k_{fi} A_i\times Z_i+E_f,\qquad
      \|E_f\|_k\le C_k(\eta+R^2/B^2).                              \tag{11}
$$
The index $i$ allows bounded multiplicities and signs with $|k_{fi}|\le C K_3(f,i)$ on a ball of radius $C R$. Indeed each scale uses $O(s^4)$ slots with test size $C s^{-3}$, and the higher error there is $O_k(s/B^2)$ in the new tree. At offset $r_i=1+\operatorname{dist}(f,i)$ one has $\|A_i\|_k\le C_k\sqrt{r_i}$.

At depth zero retain the first divergence and put everything else into the residual. At depth $j+1$ replace just $Z_i$ in the cross products by the depth $j$ identity with **the tree of (11) as parent**. Move $A_i$ inside the adjoints using the product rule. Return the resulting identity to the original parent frame by multiplication by the rotation along the parent root path to $f$. Move that rotation inside the adjoints too. These operations only require finitely many paths in a ball of radius $C R$, since depth three suffices. In transmitting a replacement do not differentiate a residual.

We check the induction quantitatively. At depth zero the vector before return is exactly $V^{\rm new}_0$. At any subsequent depth the correction before return is bounded using (5) and the preceding $K_3$ estimate by
$$
             \frac{C_k}B\sum_i K_3(f,i)\sqrt{r_i}K_3(i,e)
                           \le \frac{C_k}B K_{3/2}(f,e).             \tag{12}
$$
The estimates use fixed higher moments at earlier depths by Hölder. Since all nonzero terms have distance $O(R)$, $R^{3/2}/B\le1$ absorbs (12) into the $K_3$ bound. Rotations preserve that bound. For the error relative to $V_0$ in the parent frame, let $r=1+\operatorname{dist}(f,e)$. The parent path to the tail of $e$ differs from the path first to $f$ and then along the new coordinate tree to $e$ by a loop of chord norm at most
$$
                         C_k r\sqrt{t+r}/B .
$$
In fact change the endpoint of the parent path one coordinate step at a time along that new path. Each discrepancy is a gauged parent link, with the estimate preceding (5). This works also for negatively oriented steps. The change in its adjoint rotation costs at most twice the chord. Multiplication by $|\beta_e(f)|$ now gives (10) together with (12). Finally each derivative on the returning rotation costs $O(1/B)$ on a fixed number of straight segments, so its total residual contribution is $O_k(1/B)$ by the $K_3$ bound. This completes the vector estimates at every depth.

Let $r_j$ bound the $L^k$ residual at depth $j$, with the usual nesting of a fixed number of higher moments on the right. The estimate before substitution gives $r_0\le C_k(\eta+R^{3/2}/B)$. For the product derivative on $A_i$ at the next depth, the contraction of the incidence in (8) against the leading $V_0$ is **zero** by antisymmetry of the cross product. The other terms cost $O_k(\sqrt{r_i}/B)$ per $i$ after summing in $e$, by (8), the line sum of $K_3$ and the line error in (10) in the parent of the substituted identity. Consequently
$$
   r_{j+1}\le C_k\left(\eta+\frac{R^2}{B^2}+\frac1B+
                  \frac{R^{3/2}}{B^2}+
                  \frac{R^{3/2}}B\, r_j\right).                    \tag{13}
$$
The last factor is at most $R^{-1/2}$ before the fixed constant. After three substitutions the original $R^{-1/2}$ error has four such factors in all. Since $B\ge R^2$, this proves (9). No smallness relative to a growing number of iterations is needed.

A consequence for any nearby variable $A$ in (7) at distance $O((1+h)s)$ is
$$
     A=\sum_e D_{0,e}^* M_e+M',\qquad
       \sum_e\|M_e\|_k\lesssim sR,\qquad
          \|M'\|_k\lesssim s\eta+s^2/B .                            \tag{14}
$$
For a face use (9). For a link, the ordinary curl $dY$ agrees with $Z$ to error $O_k((1+h)s/B)$ by multiplication of four links in the tree gauge. Sum this ordinary curl on the bent strip of at most $C(1+h)s$ faces for the link. The tree legs have $Y=0$ and the telescoping strip gives the desired component. Apply (9) on these faces. This explains the second term of (14), which must be retained when $s$ is large.

## 4. The quadratic telescope

First take $Q$ to be the product of two spatial face components using their common spatial axis first. Such an axis exists in three spatial dimensions. At scale $s<R$ telescope the two factors as usual, keeping one partner $T=T_{s,q}$ or $T_{2s,q}$ with $\|T\|_k\lesssim s^{-2}\ell_s$, $\ell_s=\log(2s)$. Write $\ell=\log(2R)$. All sums over $s$ in this section are dyadic. We track both error and divergence costs.

For the direct divergence part the sum of vector norms is $\lesssim s^{-1}\ell_s$ per scale. The incidence contraction against the partner is the Maxwell term, up to the terminal projection error $O(R^{-4})$, by [the projection telescope](WILSON_BOUNDARY_WARD.md#4-telescope-the-quadratic-product). The terminal product is $O_k(\eta^2)$. The rest of the direct derivative of the partner uses (8) through first order. Each partner face has at most $O((1+h)s)$ hits on paths or face edges, and the outer test has size $O(s^{-3})$. Thus the linear terms in $A$ have total coefficient $\lesssim 1/(Bs^2)$. Inserting (14) adds a divergence of norm sum $\lesssim R/(Bs)$ and error $\lesssim\eta/(Bs)+1/B^2$. The higher-order derivative error costs $\lesssim 1/(sB^2)$. The higher-order error of (7) times the partner costs $\lesssim \ell_s/B^2$.

It remains to handle the first correction in (7) times the partner. Up to bounded multiplicities this has the form
$$
             \frac{s}{B}\sum_f b_f (A_f\times Z_f)^a T^c,\qquad
       |b_f|\le C s^{-4},\qquad
             T^c=\sum_i a_i Z_i^c,\quad |a_i|\le C s^{-4} .         \tag{15}
$$
The supports are balls of radii $C s$ near the two original faces. Folded terms have the same bounds. Each $A_f$ is from bounded distance of $f$. Use (9) for $Z_f$. With the prefactor $s/B$ **included**, the additional divergence has norm sum $\lesssim R\ell_s/(B\sqrt s)$, the direct residual costs $\lesssim\eta\ell_s/(B\sqrt s)$, and two product derivatives remain.

* **Derivative of $A_f$.** The incidence against $V_0$ again vanishes. The line bounds after (10) together with (8) give $\lesssim\sqrt s/B$ before the partner and the prefactor. The resulting cost is $\lesssim\ell_s/(B^2\sqrt s)$.
* **Incidence of the partner against $V_0$.** Its coefficient before $s/B$ is bounded by $C s^{-3}$ since the sum of $K_3$ on the $i$ ball is $O(s)$ by (5). This multiplies a component of $A_f$. Use (14), adding a divergence of norm sum $\lesssim R/(Bs)$ and error $\lesssim\eta/(Bs)+1/B^2$.
* **Other hits of the partner against $V_0$.** Direct face errors cost $\lesssim\sqrt s/B$ per hit, so their contribution is $\lesssim (s/B)\sqrt s\,s^{-3}\sqrt s/B=1/(sB^2)$ up to constants. For an unexpanded frame hit use $O_k(1/B)$ and average the outer test in $f$ **first**. For every link $e$ on the partner path, $\sum_f |b_f|K_3(f,e)\lesssim s^{-3}$ by (5). There are $\lesssim s$ path links per $i$. This costs $\lesssim (s/B)\sqrt s\,s^{-2}/B=1/(B^2\sqrt s)$.
* **Partner against $V-V_0$.** For direct face hits the average in $i$ of the vector error is $\lesssim 1/(B s^{3/2})$ by (10), and the derivative itself is bounded in moments. Thus the contribution is $\lesssim1/B^2$. On a frame path use the line error $\lesssim\sqrt s/B$ and derivative $O_k(1/B)$. The contribution is $\lesssim (s/B)\sqrt s\,\sqrt s/B^2=s^2/B^3\le1/B^2$.

These are all contributions from (15). All divergence norm sums over the scales are bounded. For the errors we used only
$$
   R^{-4}+\eta^2+\frac{\eta}{B}
                 +\frac{\ell^2}{B^2}\ \lesssim\ \eta^2,\qquad
                           \sum_{s<R}\ell_s/\sqrt s\lesssim1 .
$$
This proves the first line of (1) for the pair of faces.

For a cubic of local face components use (9) on one factor. Each incidence hitting another factor leaves a deterministic coefficient multiplying the last face, to which (9) applies again. The errors in (8) and (10) here cost $\lesssim 1/B$ since all the paths are local to radius $h$ and polynomial losses in $1+h$ are allowed. Thus the vector norm sum is $\lesssim R$ and the error $\lesssim\eta$. As in [the local loop argument](WILSON_SECOND_WARD.md#6-completing-the-quadratic-and-cubic-identities), a scaled local loop or re-framed face has a leading linear expansion in face variables, a quadratic correction divided by $B$, then error $O_k((1+h)^A/B^2)$. This is a moment identity, requiring no differentiation of the log at its cut. Apply the pair result to each leading quadratic in the chosen common-axis tree. The new cubics cost $\lesssim\eta/B$ in error and $\lesssim R/B$ in vector norm sum. The leading expansion suffices for (unscaled-coefficient) cubics. This proves (1).

## 5. Converting the estimates to covariances and purity

Integrate the weak temporal links on the two seams. For the resulting seam log contribution $\mathcal W$, use [the effective weak force estimates (17)](WILSON_SECOND_WARD.md#7-the-effective-weak-force). Replacing a strong adjoint by the full one adds $W_e\cdot D_e\mathcal W$ per term, costing $\lesssim B^{-2}$ times the vector norm sum, since $L$ exceeds a constant times $R\log(2b)$ with that constant chosen sufficiently large. This gives the same mean bounds as in (1). In a covariance between two such disjoint patches the double adjoint calculation adds a mixed term with $D_jD_e\mathcal W$ times the two vector fields. It costs at most $C B^{-4}$ times the two norm sums on opposite sheets. When the patches are separated on the same sheet use $C B^{-2}e^{-cR}\lesssim R^{-8}$. In both cases $R^{-8}$ times $1,R,R^2$ respectively is absorbed in (2). Only the product of the two residual norms remains. A single application also gives the one-sided bounds $\lesssim\eta^2$ and $\lesssim\eta$ against any unit $L^2$ reading of the opposite sheet.

For (3) take $R$ the largest dyadic at most $\sqrt B$, increasing the period constant to fit all patches. Use [the mixed log-swap expansion](WILSON_WEAK_PURITY.md#3-the-mixed-term-in-two-independent-copies), this time through total degree **seven** in the two shortest-log arrays. Terms on one sheet cancel. Separate conjugation symmetry eliminates terms linear in either layer. The remaining expected products are covariances, with a factor $B^{-i-j}$ for bidegree $(i,j)$ after scaling. The estimates just proved give the following table, including the exchanged bidegrees.

| Bidegree | Cost before the coefficient |
|---|---:|
| $(2,2)$ | $B^{-4}\eta^4$ |
| $(2,3)$ | $B^{-5}\eta^3$ |
| $(2,4),(2,5)$ | $B^{-6}\eta^2$ |
| $(3,3)$ | $B^{-6}\eta^2$ |
| $(3,4)$ | $B^{-7}\eta$ |
| Remainder | $B^{-8}$ |

Use the one-sided bounds for $(2,4),(2,5),(3,4)$ and bounded moments for the higher local monomial. Here $\eta\lesssim B^{-1}\log(2B)$. The polynomial costs in local patch radii sum against the exponential coefficient bounds $C g^4 e^{-c h}$. Terms with radii beyond $R$ have total cost at most $C g^4 V e^{-c'R}$ after summing. This absorbs also the last winding error. The swap identity and Jensen give the first line of (3).

For the exterior energy, use the same expansion with derivative coefficients of size $C g^3 e^{-ch}$ and the factor $b$. A single-layer cubic now has prefactor $1/B$, so the two leading nonconstant single-layer terms together have vector sum $\lesssim1$ and error $\lesssim\eta^2$. Terms of total degree at least four cost $O_k(B^{-2})$ after scaling, with local polynomial allowances. Their sum can be bounded directly in norm. For two single-layer terms on the same sheet at distance $d$ use the largest dyadic $\le\min(\sqrt B,d/C_1)$, discarding local radii too large for this choice by their exponential coefficients. The centered covariance is bounded, after summing the local radii, by a constant times
$$
           g^6\left[(1+d)^{-8}\log^4(2+d)+B^{-4}\log^4(2B)\right].
$$
For bounded $d$ use the direct moment estimate. The first term is summable in three spatial dimensions. Estimate the norm on each sheet separately and add. This gives the second line of (3). For instance the norm is $O(g^3\sqrt V)$ up to $V=O(b^2/\log^4(2b))$ in this range of $L$.

For (4) split into the stated range of (3) and $L<C_0 b^{1/4}\log(2b)$, which is covered by the previous estimate. The [weak-step twist comparison](WILSON_MATCHING_TWISTS.md#4-the-weak-seam-start-for-the-matching-trace) changes log purities by at most $C g^4 V e^{-cL}$ for the neutral and matching projections. This proves (4) for them too. The estimate needed after restoring the strong seam remains open.


## 6. Checks and scope

The [common replay](scripts/wilson_curvature_averages.py) tracks nine error costs and the six distinct bidegrees before transposition in §5. The [Lean module](UnifiedTheory/Audit/WilsonCurvatureAverages.lean) checks in particular the re-rooting cost, the iteration with three substitutions, the partner estimates and the final bidegree bound. See [the scope of the checks](WILSON_CURVATURE_AVERAGES.md#7-checks-and-scope). The construction of the local vector fields and the covariance estimates require the analytic proof.

