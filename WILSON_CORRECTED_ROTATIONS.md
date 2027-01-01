# Correcting a color displacement in the fully coupled Wilson law

25 December 2026 AST · Proof for review · [Displacement without the correction](WILSON_AVERAGED_COLORS.md) · [Long rectangles](WILSON_LONG_STRIPS.md) · [Spectral application](WILSON_SLOW_NEUTRAL.md)

## 1. Statement and conventions

Take the ordinary isotropic four-dimensional $SU(2)$ Wilson torus with probability Haar, plaquette weight $\exp(b\operatorname{Re}U_f)$ and $B=\sqrt b$ sufficiently large. Use coordinates $(x,y,z,t)$, writing $v=(y,z,t)$. For definiteness take dyadic integers
$$
           s\asymp B^{2/7},\qquad R\asymp B^{15/14}               \tag{1}
$$
by rounding down, and assume every period is at least $100R$. Use the scaled derivative $D_e=B^{-1}\nabla_e$ with left multiplication, and let $\delta$ denote the adjoint of $D$ in the actual law $\mu$, summed over indices. Thus a vector field $A$ defines $\mathcal D_A=A\cdot D$ and
$$
       \mathbb E [(\delta A) F]=\mathbb E\mathcal D_A F .
$$
All link coordinates and differentiation indices below are for the original variables, with tree frames used to write functions of them. A vector at a link is given in the left color frame, at its tail.

Put
$$
 \begin{split}
 h(x,v)&={\bf1}_{[3R,5R)}(x)\chi(y)\chi(z)(1-|t|/R)_+,\\
 \chi(u)&=\max(0,\min(1,u/R,3-u/R)).
 \end{split}
$$
For each unit imaginary quaternion $a$ there is a smooth transported color average $c_{xv}=c_{xv}(a)$ of norm $\le1$, linear in $a$, and a correction vector $K$ such that the field
$$
         A_0(x,v;x)=h(x,v)c_{xv},\qquad A_0(e)=0\ 
                  \text{on other axes},\qquad A=A_0-K
$$
satisfies
$$
 \boxed{\displaystyle
          \|\delta A\|_2\le C R,\qquad
          \sup_e\|K_e\|_q\le C_q(s^{8/15}/B+s/R)}                    \tag{2}
$$
for every fixed finite $q\ge1$. Both fields are supported, as differentiation indices, within $C s$ of the support of $h$. In particular (2) applies to the scalar $\mathcal D_A/R$ used on a large spatial loop. The color has the following approximation. If $P_{0j}$ is the coordinate transporter from the origin to $j=(x,v)$ in order $x,y,z,t$, then in the support
$$
             \|c_j-\operatorname{Ad}_{P_{0j}^{-1}}a\|_q
                                             \le C_q R^{8/15}/B .    \tag{3}
$$
Only the differentiation indices need to avoid other observations in the application. Coefficients may use further links.

The essential improvement over the direct displacement estimate is in (2). At $R$ larger by a power than $B$, a bound of size $C R^2/B$ for the divergence would be insufficient. We use a local integration by parts to remove the high spatial frequencies of the divergence before testing it against itself. All actions in this note are fully coupled. No weak step is inserted.

## 2. Colors and path estimates

For all coordinate rectangles in the region of lengths at most $C R$ (with the fixed constants fitting the torus), write $d$ for the longer side. The [long rectangle moment estimate](WILSON_LONG_STRIPS.md#7-higher-moments-of-a-rectangle-at-a-weak-boundary) implies
$$
                    \||1-U_{\rm rect}|\|_q\le C_q d^{13/25}/B .    \tag{4}
$$
Use [the extension retaining the first derivative index](WILSON_LONG_STRIPS.md#9-keeping-the-first-marked-link-at-every-derivative-order), tiling at $R/(2\log H)$ as there. A change of order in two adjacent coordinate segments uses one such rectangle. Consequently two paths between the same endpoints in a box of side $C d$, each with $O(\log(2d))$ straight legs, have relative chord bounded by $C_q d^{8/15}/B$. Sort the legs into coordinate order using at most $C\log^2(2d)$ exchanges, and cancel backtracking on each axis. In the monotone paths below all intermediate coordinates during sorting stay within the box. For comparisons involving a fixed number of added legs the box can be enlarged by a fixed factor.

Use a transverse cube $[-4R,4R)^3$ containing the support and a large collar. At fixed $x$ use nested half-open dyadic grids of sizes $1,\ldots,16R$ with a common random shift uniform modulo $16R$ in each transverse direction, intersected with this cube. Add the entire cube as final parent. Choose the **coordinatewise minimum** of every nonempty cell as representative. Starting from the minimum $o=(-4R,-4R,-4R)$ of the entire cube, follow representatives down to $v$ along its chain of cells, connecting successive representatives in transverse coordinate order. The transverse paths are monotone, and have length at most $24R$. The trunk from the origin to $(x,o)$ goes first to $(0,o)$ and then along $x$ at $o$. It is common for all the transverse endpoints at this $x$. Let $P_j$ be the trunk followed by the transverse path and put
$$
                     c_j=\mathbb E_{\rm shift}
                                      \operatorname{Ad}_{P_j^{-1}}a .
$$
It is enough to define this for $x$ near the support, with $x>0$. No varied $x$ link occurs in the trunk or the transverse paths. This proves (3) by (4). The same comparison shows for any two such points $i,j$ within $C s$ of each other and any coordinate path $P_{ij}$ between them,
$$
          \|\operatorname{Ad}_{P_{ij}} c_j-c_i\|_q
                                               \le C_q R^{8/15}/B. \tag{5}
$$
Write $\tau_{ij}=\operatorname{Ad}_{P_{ij}}$, which carries color from $j$ back to $i$.

We need better control along a transverse axis $\nu$. For $i,j$ on that axis at separation $1\le d\le C s$ in one $x$ slice, using the straight path,
$$
                 \|c_i-\tau_{ij}c_j\|_q\le C_q d^{8/15}/B .         \tag{6}
$$
Indeed couple the two paths by the same shift. If the first common cell has size $u$, the two suffixes have $O(\log(2u))$ legs and lie in a region of diameter $C u$. The conditional cost is at most $C_q u^{8/15}/B$ by (4). The probability of such a first common scale is at most $C\min(1,d/u)$ by the random shift of the previous grid, including the final parent with $u=32R$. Sum over dyadic $u\ge d$ up to the absolute factor at the last scale. Use the triangle inequality for the deterministic average defining $c$. In particular (6) holds with $C_q/B$ for neighbors.

## 3. The score of the displacement

Use only faces $f=(i;x,\nu)$ traversing $x$ first and a transverse $\nu$ second, based at the lower corner $i$. Use the notation
$$
       Z_f=B\operatorname{Im}U_f,\quad
       m_f=h_i c_i-\operatorname{Ad}_{U_{i,\nu}} h_{i+\nu}c_{i+\nu}.
$$
Outside the indicated region all products with $h=0$ are set to zero. The divergence is exactly
$$
                  \delta A_0=\sum_f m_f\cdot Z_f .                  \tag{7}
$$
Indeed each varied link's own coefficient is independent of that link, and the changes of $U_f$ from the two $x$ links are respectively left and inverse right multiplication, transporting the second color to the base. Taking the real part and multiplying by the negative log-action coefficient gives (7). The within-slice Lipschitz constant of $h$ is $C/R$. Hence $\|m_f\|_q\le C_q/B$ by (6), with no derivative across the end of the $x$ interval. Moreover for any segment of $d\le C s$ consecutive face bases along $\nu$, the sum of the $m_f$ transported on that line to its starting point telescopes. Its norm is at most
$$
                  C_q(d^{8/15}/B+d/R).                             \tag{8}
$$
This holds across the edge of the support as well. The moment bounds here and below may be used at any fixed higher moment by Hölder.


## 4. Local correction and its size

For each $f$ use the ordinary coordinate tree rooted at $i$, with **$\nu$ first**. Let $\tau_{ij}$ here use that order, and take $u_e^a=\tau_{ij}^{-1}a$ for a link with tail $j$. All these local constructions are in the interior. Recall from [the scalar smoothing identity](WILSON_BOUNDARY_WARD.md#2-a-compactly-supported-smoothing-identity)
$$
   \phi_s=\mathbf1_0-\Delta G_s,\qquad
   \beta_e(f)=(d^*G_s(\cdot-f))_e,\qquad
   T_f=\sum_j\phi_s(j-i)\tau_{ij}Z_{(j;x,\nu)} .
$$
Here $G_s$ is the full scalar Green function cut off at radius $O(s)$, used on the face orientation of $f$. A translate of the delta on that orientation is meant in the formula for $\phi_s$. We use the bounds
$$
   |\nabla^k\phi_s|\le C s^{-4-k}\quad(0\le k\le2),\qquad
   |\nabla^k\beta_e(f)|\le C(1+\operatorname{dist}(i,e))^{-3-k}
                     \quad(0\le k\le1).                             \tag{9}
$$
The latter holds in either location variable. The bounds follow by the dyadic Fourier proof there with differences through order four, since the delta cancels at the center and all remaining terms for $\phi_s$ are on the cutoff annulus. For any scalar weights bounded by $C s^{-4}$ in the same support, the corresponding average of $\tau_{ij} Z_j$ has norm at most $C_q s^{-3/2}$. Indeed [the one-layer bound](WILSON_SLICE_CURVATURE.md#5-averaging-four-coordinates) uses the $\nu$ clock and sums the layers by the triangle inequality, giving $C_q(s^{-3/2}+\sqrt s/B)$. The first axis is on the face and all axes are interchangeable in this homogeneous application. This argument needs no even period. It applies with the opposite orientation by taking the negative of the imaginary part.

Define
$$
                  K_e=\sum_f\beta_e(f)\tau_{ij}^{-1}m_f,\qquad
                            t_s=s^{-7/15}/B+1/R .                   \tag{10}
$$
Then $\|K_e\|_q\le C_q s t_s$. To see this, fix $e$ and the orientation of $f$. At dyadic distance $d\le C s$ from $e$, take a sup-norm annulus, including the nearest points at $d=1$. There are at most $C d^3$ lines of bases along $\nu$ and at most two intervals per line. Along each one the transports in (10) first move on that line to the $\nu$ coordinate of $j$, and the remaining path is fixed. Therefore every partial sum without weights has the bound (8) up to a fixed constant. The supremum plus total variation of the weight on each interval is bounded by $C d^{-3}$ by (9). Discrete summation by parts gives $C_q(d^{8/15}/B+d/R)$ after summing the lines. Summation over dyadic $d$ proves the bound. We use also the coarser estimate $C_q s/B$.

Here are two more weighted sums to be used below. Suppress the fixed orientation and write $m_i$ for $m_{(i;x,\nu)}$. For deterministic weights $\phi_s(j-i)$,
$$
 \begin{split}
  \left|\sum_{i,j}\phi_s(j-i)
                 \mathbb E[m_i\cdot\tau_{ij}m_j]\right|
          &\le C R^4(t_s^2+s^2/B^3),\\
   \left\|\sum_i (\nabla\phi_s)(j-i)\,\tau_{ij}^{-1}m_i\right\|_q
          &\le C_q\, t_s/s.                                        \tag{11}
 \end{split}
$$
For the second use the preceding line estimate, now at the single scale $s$ with $C s^{-5}$ for supremum plus variation, by (9). The estimate holds with any bounded displacement of the test or of the target of transport, using the same fixed target along each sum.

For the first partition the $i$ and $j$ boxes into cubes of side $s$ and consider any interacting pair of cubes. They fit inside one cube of side $C s$. Replace transports by comparisons through a common root there, using paths **from either endpoint to this root starting with $\nu$**. The change in each rotation has norm $O_q(s^2/B)$ by a filling of the comparison loop with $O(s^2)$ ordinary faces. Together with the two $m$ factors and the sum of absolute weights this gives the second term in the first bound. Now on each pair of lines along $\nu$ take partial sums in the two coordinates independently. Each partial sum in the common frame has $L^2$ norm $\le C s t_s$ by (8). Twice summing by parts on the two intervals costs $C s^{-4}$ for the weights, since the corner terms use the supremum, the edge terms at most $C s$ first differences and the interior terms at most $C s^2$ mixed differences, all bounded by (9). Thus a pair of lines costs $C s^{-4}(s t_s)^2$. There are $O(s^6)$ line pairs per cube pair and $O(R^4/s^4)$ interacting cube pairs. This proves (11).

## 5. An identity for the corrected divergence

In the tree rooted at $i$, use a superscript $i$ for a gauged face or link, and use $\delta_e$ for the adjoint component in link $e$. The [tested divergence and cube equations](WILSON_BOUNDARY_WARD.md#3-actual-fields-and-the-link-identities) give the exact identity
$$
            Z_f^a=T_f^a+\sum_e \delta_e(\beta_e(f)u_e^a)+E_f^a .     \tag{12}
$$
The remainder $E_f$ is a sum against the first differences of $G_s$ of (i) changes in the rotations on $Z^i$ when computing the link derivative of the action, and (ii) the ordinary exterior difference of the gauged curvature on a cube. The tests have total absolute sum $\le C s$. The Haar divergence of each $u_e^a$ is zero, since its path either omits $e$ or uses it once in reverse at its end with infinitesimal conjugation orthogonal to the differentiating color. In particular no extra frame term is hidden in $E_f$.

Contract (12) with $m_f$ and apply the product rule to (7). With $\mathcal D=\mathcal D_A$,
$$
 \begin{split}
         \delta A&=\sum_f (m_f\cdot T_f+m_f\cdot E_f+J_f),\\
         J_f&=\sum_{e,a}\beta_e(f)\,
                              (u_e^a\cdot D_e)m_f^a .               \tag{13}
 \end{split}
$$
We will estimate $\mathbb E\mathcal D(\delta A)$, exactly $\mathbb E(\delta A)^2$. This permits estimating derivatives of the remainders before summing in the four-dimensional volume.


## 6. Derivatives of the remainders

The following estimates are in every fixed $L^q$ with the constants suppressed. By (1) and (10) we have $t_s\lesssim 1/R$ since $(7/15)(2/7)>1/14$. First,
$$
       \|\mathcal D m_f\|_q\lesssim s/B^2 .                          \tag{14}
$$
In fact $\mathcal D_{A_0}m_f=0$. For $\mathcal D_K$ use $\|K_e\|_q\lesssim s/R$ so a differentiated path of length $l$ costs $C_q l s/(BR)$. Couple neighboring colors as in (6). If the first common scale is $u$, differentiating either suffix, or the intervening link, costs $C_q u s/(BR)$. The common prefix, including the trunk, has length $O(R)$. When it is differentiated, its color change is multiplied by the difference of the two suffix rotations including the intervening link. This difference has norm at most $C_q u^{8/15}/B$. Use Hölder and then sum with the probability bound $C/u$. This gives $C_q s(\log(2R)/(BR)+1/B^2)$. The difference of the two $h$ values adds at most $C_q s/(BR)$. Since $B\log(2R)\le C R$, this proves (14).

Next,
$$
   \|E_f\|_q\lesssim s^2/B,\qquad
   \|\mathcal D E_f\|_q\lesssim s^3/B^2 .                           \tag{15}
$$
For any face $j$ in the patch write $Z_j=B\operatorname{Im} U_j$ in its own frame. Its norm is bounded. For a face with $x$ first one has exactly
$$
      \mathcal D_{A_0} Z_j =
              m_j\operatorname{Re}U_j+
       B^{-1}(h_j c_j+\operatorname{Ad}_{U_{j,\nu}}h_{j+\nu}c_{j+\nu})
                                                       \times Z_j.  \tag{16}
$$
For a transverse face it is zero. Therefore $\|\mathcal D Z_j\|_q\lesssim s/B$ including the four $K$ contributions and allowing orientation changes. For the **full** group element, $\|\mathcal D U_j\|_q\lesssim s/B^2$, since the difference of the two $A_0$ colors is $m_j$ and commuting either through $U_j$ costs $O_q(1/B)$ before the scaled derivative factor. The same bounds hold on changing to the coordinate tree of $i$. Differentiating its root paths costs $O_q(s/B)$ on a scaled face, or $O_q(s/B^2)$ on the conjugation of the group element by using $U_j-1$.

A gauged link is a product of $O(s)$ such gauged faces on a bent strip, as in [the strip telescope](WILSON_CENTERED_WARD.md). Thus its chord is $O_q(s/B)$ and its derivative $O_q(s^2/B^2)$. This strip statement holds for any coordinate order by permuting the axes. A change of the face base in (12) rotates a scaled face by a word of bounded length in these gauged links. The difference is consequently $O_q(s/B)$ and its derivative $O_q(s^2/B^2)$. On a cube use the exact closed product of the six oriented faces after these base changes. Subtracting the sum of their scaled imaginaries leaves terms with at least two small face chords times $B$. Their derivatives have one chord replaced by a derivative of size $O_q(s/B^2)$. These bounds together with the rotation changes prove (15) after summation of the tests.

Finally,
$$
                    \|\mathcal D J_f\|_q\lesssim
                          s^3/B^3 .                       \tag{17}
$$
We justify this estimate since an unrestricted path derivative would be too expensive. The differentiation indices $e$ are within $C s$ of the support of (7), hence never on the trunk. A nonzero $D_e m_f$ requires a transverse link on the **same** $x$ slice as $i$. The coordinate path to its tail is transverse, so $\mathcal D_{A_0}J_f=0$ too. For a particular shift, write either term of $m_f$ as the color transported from the trunk to $i$, with the single final connecting step if required. Its derivative at an occurrence of $e$ inserts an infinitesimal conjugation, with generator carried to $i$ by the part of the path from the tail of $e$ to $i$. This suffix includes the appropriate reversed step for a reverse occurrence. It has length $\le C s$ by monotonicity in the transverse cell tree and the one possible extra step. Each link has at most two occurrences.

In $J_f$ the inserted generator, apart from sign and $1/B$, therefore has the form $O a$ where $O$ compares this suffix with the path defining $u_e^a$. The rotation acts on the **same output color vector** for each of the three $a$ in this contraction. The sum of the $a$ components of their infinitesimal conjugations by $a$ is zero. Thus replace $O$ by $O-I$ in the sum, exactly. A local filling gives $\|O-I\|_q\lesssim s^2/B$, and direct differentiation along $K$ costs $\lesssim s^2/B^2$ by the two local paths. The remaining output color has derivative at most $C_q s/B$ by the full path length and the sharper $\|K_e\|_q\le C_q s/R$. For each fixed shift the weighted sum over the hit indices $e$ costs only a constant. Indeed the transverse path to the endpoint is monotone, so at most $C d$ of its links can lie within distance $d$ of $i$, also with one added link. Sum $|\beta_e(f)|\lesssim d^{-3}$ over dyadic annuli along that path. With the insertion factor $1/B$ this gives $C_q(s^2/B^3+s^3/B^3)$, proving (17). The line estimate is applied before averaging the shifts.

It follows from (14)–(17) that the contribution per face from the derivative of $m_f\cdot E_f+J_f$ is at most
$$
                  C s^3/B^3 .                       \tag{18}
$$
This estimate uses the response of the action under the corrected field. An absolute bound on the sum of undifferentiated remainders would lose a volume factor.


## 7. Derivative of the remaining average

The part with the derivative on $m_f$ in $m_f\cdot T_f$ is bounded in absolute mean by
$$
                         C/(B^2\sqrt s)                         \tag{19}
$$
per face, by (14) and the weighted estimate before (10).

For the remaining derivative, first use $A_0$. The first term of (16) gives the first sum in (11), with an additional error of at most $C B^{-4}$ per outer face since $\|1-\operatorname{Re}U_j\|_q\lesssim B^{-2}$. In the cross product of (16), transport the two colors to the root $i$ used in $T_f$. By (5) both can be replaced, before multiplying by their deterministic $h$ values, by $c_i$ at cost $C_q R^{8/15}/B$ in each fixed moment. This also holds for the path with the extra single step by (4). The error in the **pairing** with $m_f$ is $\lesssim R^{8/15}/B^3$. The leading term costs at most $C/(B^2 s^{3/2})$ after pairing, by the weighted $T_f$ bound with the two $h$ values included in the weights.

When the derivative hits the transport in $T_f$ it acts by infinitesimal conjugation at $i$ with generator $1/B$ times a signed sum of at most $C s$ transported $h_l c_l$ along the $x$ leg. This is the derivative of the coordinate product. Apply (5) to replace the colors by $c_i$, costing at most $C s R^{8/15}/B^3$ in the pairing. The sum of the signed $h_l$ is a deterministic weight of absolute value $\le C s$. The leading contribution is bounded by $C/(B^2\sqrt s)$ by the same weighted estimate. These arguments accommodate the discontinuities in $x$ of the deterministic profile.

For the part with $K$, the leading derivative on the face in the $i$-rooted tree is
$$
                \sum_{e\subset j}[j:e]\,\tau_{i,\operatorname{tail}(e)} K_e .
$$
Here $[j:e]$ is the signed incidence in the chosen orientation. To obtain it, use left multiplication on each link and replace the bounded number of gauged links in the differentiated product by identities. Their chords are $O_q(s/B)$ and the crude $K$ bound is $O_q(s/B)$, so the error is $O_q(s^2/B^2)$. Differentiation of the coordinate frame along $K$ also costs $O_q(s^2/B^2)$. Pairing these errors with $m_f$ costs $C s^2/B^3$. For the incidence terms sum first in $j$ at fixed $e,i$ with $\phi_s(j-i)$. This is the difference of two weights separated by one axis step, since the frame at $e$ does not depend on $j$. Sum next in $i$ after pairing with $m_f$. By the second bound in (11) the coefficient paired with $K_e$ has norm at most $C_q t_s/s$. Using $\|K_e\|_2\le C s t_s$ gives at most $C R^4 t_s^2$ for the whole incidence part.

Combining the estimates and (13) gives
$$
 \boxed{\displaystyle
   R^{-4}\mathbb E(\delta A)^2
            \le C\left[t_s^2+
                \frac{1}{B^2\sqrt s}
                +\frac{s R^{8/15}}{B^3}
                +\frac{s^3}{B^3}\right].}                                     \tag{20}
$
Every term is $O(R^{-2})$ for (1). In fact $t_s\lesssim 1/R$ and the other three powers after multiplying by $R^2$ are respectively $2(15/14)-2-1/7=0$, $(2+8/15)(15/14)+2/7-3=0$ and $2(15/14)+6/7-3=0$. Equation (20) proves (2). The estimate is for an infinitesimal variation, so the [spectral application](WILSON_SLOW_NEUTRAL.md) uses integration by parts to prove the observable has nonzero variance.


## 8. Finite checks

[The verifier](scripts/wilson_corrected_rotations.py) and its [record](data/wilson_corrected_rotations.json) test 11,664 exact quaternion variations including (16), 79,692 oriented components of the Hodge identity, 21,824 nested interval pairs, 24 marked path sums and the exponents of (20). The [Lean module](UnifiedTheory/Audit/WilsonCorrectedRotations.lean) and [axiom list](scripts/CheckWilsonCorrectedRotations.lean) cover 21 finite statements for the rotation argument, the spectral application and the longer rectangle range. The path, integral and operator estimates are separate mathematical arguments.

