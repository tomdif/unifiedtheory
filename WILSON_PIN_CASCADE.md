# Conditional decay through a growing stack of ordinary noisy Wilson observations

25 December 2026 AST · Proof for review · [One step and exchange](WILSON_PIN_TRANSMISSION.md) · [Uniform Gaussian calculation](WILSON_APE_CASCADE.md) · [Observed rates](WILSON_PIN_INFORMATION.md) · [Single-box criterion](WILSON_PIN_SCREEN.md)

## 1. Statement

Start with the ordinary four-dimensional $SU(2)$ Wilson law at coefficient $b$ and generate $j\ge1$ successive link fields, each on the grid of even sites of the previous one. At each step use either APE2 or sym19 from [the quadratic proof](WILSON_APE_CASCADE.md), independently choosing the type of each level in advance. Given $U_i$, generate links $U_{i+1,f}$ independently with density proportional to
$$
             \exp\{\alpha_i b\,\Re(U_{i+1,f}^{-1} B_{i,f}(U_i))\}
$$
in probability Haar. Here $B_i$ is the polar path mean, with the straight value at a zero, and $0<\alpha_-\le\alpha_i\le\alpha_+<\infty$ are prescribed. They can incorporate level-dependent factors bounded above and below. **Only the last field** $V=U_j$ will be observed. No effective Wilson form at any intermediate level is assumed.

Use $D=2^j$, $k_0=1+j$. For every $\eta>0$ there are $C_\eta,C,c>0$ such that the following conclusions hold if
$$
          b\ge C_\eta D^{20+\eta},\qquad
          \text{each spatial period is a multiple of }D
                    \text{ and at least }C D k_0 .                   \tag{1}
$$
Constants may depend on the two penalty bounds. On the stationary cylinder with $M$ spatial sites of the last grid, let $C_n$ consist of the full records $V$ with base times $1,\ldots,n$ in last-grid ticks. At the ends take
$$
   A=(U_{0,[-w,0]},V_0),\qquad
   B_n=(U_{0,[D(n+1),D(n+1)+w]},V_{n+1})
$$
with any finite fine width $w$. Then
$$
 \boxed{\displaystyle
         \mathbb E_{C_n}
             \|{\cal L}(A,B_n\mid C_n)-
                {\cal L}(A\mid C_n)\otimes{\cal L}(B_n\mid C_n)\|_{\rm TV}
                       \le C M e^{-c n/k_0}.}                        \tag{2}
$$
There is a two-arm version between a central cut and the exterior of an observed band on periodic time of length divisible by $D$, with the lesser thickness in place of $n$. As in the one-step proof the full fine site count on a torus should be at least $\log b$. Fixed-width strips for dependencies at either end can be dropped. Let $g_V$ be the best rate for arbitrary fixed window correlations of the terminal observations, per last-grid tick. With a possible reduction of $c$ the original all-sector gap obeys
$$
                  D\gamma\ \ge\ \min(c/k_0,g_V).                      \tag{3}
$$
This applies to one long change of scale. It does not require or estimate a worst-record scalar spectral gap.

The main restrictions are substantial. The allowed $D$ grows as a **small power** of $b$. It falls far short of the expected physical clock, exponential in $b$. No common positive bound on $g_V$ is obtained. In particular (1) is an existence estimate with unspecified constant and confers no certification at a proposed moderate bare coefficient.

The [time-reflection extension](WILSON_PIN_REFLECTION.md#2-sharp-constants-with-time-reflection) adds two more choices at any level, including the plane-preserving sym27 rule. For that family use the path length eight and geometric multiplier 16 in the crude estimate of §3. The exponent in (1) is unchanged.

## 2. Geometry, local probability estimates and gauge

For open time first use a finite interval long enough for all readings, with separate stationary Perron factors on the two outside cuts. Include the latent fields $U_i$ for $i<j$ in this interval, using only whole cells and stencils, shrinking the interval by suitable edge strips at each step. The sum of the required extra widths is $O(D)$ fine ticks by the geometric series of ranges. Take all the latent links needed by the final observations and their outer endpoint readings. Extra normalized samplings integrate to one by descending from the last step. In the outer strips it is harmless to leave steps incomplete, and to retain unfixed links. In the periodic case take the entire lower fields. The last likelihood contains only the observed pins. Fresh last-step endpoint noises can be supplied separately.

Assign fine faces and all pin errors to their **terminal cells** by the base of the face or pin. A cell is a side $D$ box in fine ticks, with the half-open convention, using smaller boxes at higher levels. Distances in the rest of the proof are in terminal cells unless otherwise specified. Counts of pin errors plus fine faces per cell are $O(D^4)$. Use two independent draws of the latent stack given the indicated terminal record. For a terminal cell $a$ let $W_a$ be the maximum over these positions and both copies of
$$
      \sqrt b\,|1-U_{0,p}|,\qquad
          \sqrt b\,|U_{i+1,f}-B_{i,f}(U_i)|.                          \tag{4}
$$
Use the Euclidean chord, and the observed $V_f$ at the last step. For any finite set of distinct cells $J$,
$$
             \mathbb E\exp\left(\epsilon\sum_{a\in J}W_a^2\right)
                            \le (C D^4)^{|J|}.                       \tag{5}
$$
Indeed use [the scattered Wilson bound (4)](WILSON_PIN_TRANSMISSION.md#2-exponential-moments-for-scattered-local-variables). At every step all the conditional radial errors are independent with a field-independent law, giving the same scattered bound for any list of such errors on arbitrary levels by descending induction. Combine the two copies by Cauchy–Schwarz, since the marginal of each includes the true record. Sum over at most $C D^4$ choices for the maximum in each cell. The expectation here and throughout the probability argument is over the actual terminal observations as well as both latent samples. The cylinder estimate for fine faces uses the limit of even periodic boxes before any observation.

At level zero fix the 15 intra-cell tree links in every complete $2^4$ cell, keeping the rotations at the retained sites free. Next fix the corresponding tree on level one, and so on up to level $j-1$. Site rotations on a given level are the rotations of the original fine sites at the same positions. To preserve earlier tree gauges a rotation of a retained site is extended constantly to all its earlier descendants. Pin likelihoods are invariant under these simultaneous transformations, with terminal rotations fixed to the identity. Equivalently solve for the rotations from the top roots down through the trees, using a new vertex rotation per tree edge, and change the other links by left-right multiplication. This gives independent probability Haar on the discarded rotations and product Haar on the remaining links before the weights, by triangularity. All root-to-site paths stay inside a single terminal cell. In each complete level $i<j$ the remaining coordinates are the red variables of the [square completion](WILSON_APE_CASCADE.md#5-one-square-completion-at-each-level). The endpoint rotations needed for disjoint regions may be restored by separate channels. It suffices to treat enlarged endpoint regions of red links and any unfixed links there.

Use a common reference for the two copies. For any red edge in the pinned interior it is identity if the edge stays in its terminal cell and the appropriate $V_f$ if it crosses to the next terminal cell. Enlarge or shrink regions by absolute fixed margins for required stencils. Elsewhere use fixed arbitrary references. These choices agree with all fixed tree entries. Use the principal scaled coordinates
$$
       U_i^\pm=\exp\{(z_i\pm x_i)/\sqrt{2b}\}\,R_i                    \tag{6}
$$
edge by edge as in [the one-step proof](WILSON_PIN_TRANSMISSION.md#3-shared-frames-in-the-pinned-region), including the two Haar factors and chart domain per variable. At the terminal level $x_j=z_j=0$. Write $h_p=\sqrt b\,|1-V_p|$ for fully observed terminal squares.


## 3. Deterministic estimates from the true fine prices

For positions in a terminal cell $a$ in the pinned interior take $W$ to be the maximum of $W_{a'}$ over a fixed larger neighborhood. We will use
$$
 \begin{split}
   |x_{i,e}|+|z_{i,e}|,\ h_p &\le C k_0 D^4 W
                                        &&\text{always},\\
   |x_{i,e}|+|z_{i,e}|,\ h_p &\le C k_0 D^2 W
                  &&\text{if } D^8 W/\sqrt b\le c_0.                 \tag{7}
 \end{split}
$$
The fixed enlargement here is possible even for many steps, since the forward dependency radii in fine ticks sum to $O(D)$. In this section use unscaled $t=W/\sqrt b$.

First compare $U_{i,e}$ with the product of the $2^i$ original fine links on the straight edge, in any shared gauge. If the maximum difference on the required stencil is $e_i$, then
$$
                  e_{i+1}\le t+12 e_i + C\,4^i t .
$$
A path has at most six edges, replacing them by straight products costs at most $6e_i$, and its resulting detour is filled by a bounded number of side $2^i$ sheets of fine squares. For a polar projection of a mean $m$ and a unit target $S$, use $|B-S|\le2|m-S|$, also valid at a zero with the specified convention. From $e_0=0$ we obtain $e_i\le C 12^i t\le C D^4 t$. Thus every level face chord is at most $C D^4 t$ by filling the straight square. This reasoning is local and uses only the actual pin errors.

To improve the face bound, take a box on the fine grid of fixed multiple of $D$ containing the entire dependence cone of a face on level $l\le j$. Work on a lift without wraps. By ordered coordinate paths from a corner, choose a temporary gauge on the box in which every original link differs from identity by at most $C D t$. Indeed moving a unit step across the later parts of a coordinate path costs at most $C D$ fine squares. Use this same gauge at the higher-level vertices. The previous crude bound and the straight product now put all relevant edges within $C D^4 t$ of identity. Choose the fixed $c_0$ small. For the unscaled logarithms $a_i$ in this temporary gauge, Taylor's formula on the bounded one-step stencils gives
$$
     |(d a_0)_p|,\quad |a_{i+1,f}-(P_i a_i)_f|
                  \le C(t+D^8 t^2)\le C' t .                         \tag{8}
$$
In the second inequality use smoothness of the polar projection near identity and that its differential is the signed weighted path sum. All faces and pin errors here are those needed for the cone. Increase the box by a constant factor to accommodate all fine faces.

To apply the periodic quadratic bound locally, take side lengths of the temporary box to be multiples of $D$ and reflect the level-zero one-form $a_0$ across its boundary hyperplanes to the doubled periodic box. This is pullback by the coordinatewise folding map on vertices, with a minus sign for a reversed edge. Its curls are copies up to signs of the original curls. Now define each successive field linearly by $P_i$ plus the **given** residuals from (8) on the needed cone and zero residuals elsewhere. This agrees with the original $a_l$ on the chosen face by induction. There are $O(D^4)$ terms in total, and (8) bounds the square root of the full quadratic cost by $C D^2 t$. Therefore $|(d a_l)_p|\le C D^2 t$ by [the minimum bound (2)](WILSON_APE_CASCADE.md#1-statement). Passing back to the face chord costs at most another $C D^8t^2$. We have proved the improved face bound on every level including the fully observed output.

Return to the simultaneous trees. A red link inside its immediate cell differs from identity by at most a fixed sum of face chords on that level. A crossing red link differs from its **one parent** by at most the same kind of sum plus the pin mismatch, by comparing the tree path with the straight double and then with the polar average. Following parents takes at most $j$ steps, terminating at identity or the indicated $V_f$. Even an edge fixed at an intermediate tree is internal to its terminal cell. Combining with the face bounds and the comparison of principal angle with chord proves (7).

## 4. A triangular change with bounded forward range

Put $k=\lceil A k_0\rceil$, for a large constant $A$ to be fixed before $C_\eta$. In the interior of the pinned band take all red coordinates $I_i$ of terminal cells away from a fixed margin. In the two-arm case the interior can be the entire band minus its outer margins. Boundary regions to be protected later are much larger. On each grid take the kernels $T_i$ and $L_i=(S_i-\sigma I)^{1/2}$ of [the flat square completion](WILSON_APE_CASCADE.md#5-one-square-completion-at-each-level), with small fixed $\sigma>0$. Truncate at distance $k$ in their own next-grid cells. Restrict to the indicated input and output indices. Include the tree-zero insertion $E_{i+1}$ in the interpolation, omitting this term at the last step.

In each retained entry from a vector at one base to a vector at another insert the adjoint transport along a fixed ordered shortest path of **terminal** links from the terminal root of the output to the terminal root of the input. The vectors in (6) are left-trivialized. The reference and the matrices transform by the corresponding orthogonal frame changes. Missing terminal links near an edge can be assigned identity since those rows will not be estimated there. Call the resulting matrices $T_i',L_i'$ and set
$$
         S_i'=\sigma I+(L_i')^*L_i',\qquad
           x_i=S_i' u_i+T_i' x_{i+1}\quad\text{on }I_i.               \tag{9}
$$
Here and below $x_i$ on the right side means the array of red entries in the interior. Take $x=u$ on the other variables. Each $S_i'$ has spectrum in $[\sigma,C]$ on **all** records by the absolute kernel bounds. Its inverse has exponential row bounds uniform in $i,k,V$. In fact conjugate by an exponential of a small multiple of distance to any one cell. The change in the matrix has operator norm at most $C$ times that multiple by the exponential row and column sums and the Schur test. Invert by perturbation of a matrix with inverse norm at most $\sigma^{-1}$. Reading entries gives exponential decay and summing at a smaller exponent gives absolute row bounds. Either sign of the distance exponent is allowed.

Thus (9) is invertible with determinant independent of $u,z$. Its forward range for the entire triangular stack in terminal cells is at most $C k$, since the step distances there are at most $C(k+1)2^{i+1}/D$ plus at most a constant for rounding at each level. Its inverse
$$
                  u_i=(S_i')^{-1}(x_i-T_i' x_{i+1})
$$
uses only two consecutive levels. It has a uniform exponentially weighted absolute row bound also in terminal-cell distance. This distinction between the two directions of the change is useful in §7.


## 5. Comparing the rows with the flat calculation

Partition into blocks of side between $k$ and $2k$ terminal cells as in [the one-step proof](WILSON_PIN_TRANSMISSION.md#6-positive-decomposition-into-local-factors). Use a fixed enlargement of radius $C_1 k$ for each block, sufficient for all forward ranges below including stencils for reference paths and a second copy of the forward range. Take the spatial constant in (1) large enough that all these neighborhoods lift to boxes. Retain only interior blocks with these neighborhoods in the observed interior. For a torus band also exclude the central reading region. Boundary strips of thickness $O(k)$ are harmless, using the trivial bound if necessary.

A block is good when every $|u_{i,e}|,|z_{i,e}|,h_p$ in this enlargement is at most
$$
                              L=C_2 D^2 k^2 .                         \tag{10}
$$
This event is invariant under independent sign flips of the vectors $u$. In its enlargement use the terminal gauge given by ordered paths from a corner. Every needed terminal edge then differs from identity by $\le C k L/\sqrt b$, since a single step moves across at most $Ck$ other steps. All lower-level reference links obey the same estimate. The inserted transporter on any path of length $O(k)$ differs from identity by at most $C k^2 L/\sqrt b$. For estimates switch all row and column colors to these local frames.

Below we compare matrices on the infinite cover by the maximum absolute block row sum, using the operator norm for each color block. Entries outside a finite neighborhood of a truncated row are set to zero. All statements on rows use only the appropriate forward dependencies inside the enlargement. Put
$$
                   \delta=C(k^2 L/\sqrt b+e^{-c_1 k}) .
$$
For a single step the rows of $T_i',S_i'$ differ from the untruncated flat rows by at most $\delta$. For $S_i'$ use the convolution of the two truncated factors and their exponential tails. For products of $s\le j$ interpolation steps the row norm on a good block is at most $C k_0^3$ and the difference from the flat product is at most $C k_0^7\delta$ whenever $C k_0^4\delta\le1/2$. Here is the detail avoiding any assumption of good rows **outside** the block. Subtract the products, keeping a prefix of actual matrices, one difference row, and a suffix of flat matrices. Every prefix stays within the finite forward range. Every flat suffix has norm at most $C k_0^3$ by [the interpolation product bound](WILSON_APE_CASCADE.md#6-sup-norms-along-a-chain), including tree restriction and insertion, which are contractions. For the absolute sum of blocks in a row, the vector sup estimate suffices up to a constant for the fixed output color dimension, by applying it to each output component. Inducting in prefix length gives
$$
       N\le C k_0^3+C k_0^4\delta N
$$
for the largest prefix bound. This proves both assertions. The same argument applies to all intermediate starting rows reached from the needed stencils.

Let $F$ denote the full forward map (9), $F^0$ the flat untruncated map, and use $x=F u$. Summing at most $j$ products, each ending with one $S_i'$ or $S_i$, bounds the needed rows by
$$
       \|F\|_{\rm row}+\|F^0\|_{\rm row}\le C k^4,\qquad
                    \|F-F^0\|_{\rm row}\le C k^8\delta.              \tag{11}
$$
All path choices and row comparisons are made only within the local lift. In particular all needed $|x_i|\le C k^4 L$. On the cover the flat change satisfies (5) of the quadratic proof exactly. For use below, the flat tails beyond the enlargement can be made exponentially small. In a terminal exponential weight each step costs at most a fixed row **and column** constant, including the bounded number of fine offsets for a coarser entry. Thus the full weighted norms of $F^0$ are at most $C_3^{k_0}$. Choosing the enlargement and $A$ large makes all such tails beyond a fixed large multiple of $k$ bounded by $C e^{-c k}$, even after any fixed number of these weighted bounds are multiplied. This estimate is used only for tails. The inside bound is (11).

## 6. The local density after changing the difference

In the interior introduce a matrix $G$ with one row of quaternion outputs per price. A face row is the differential at the references of its transport. A pin row is $\sqrt{\alpha_i}$ times the differential of its **unnormalized** weighted path sum minus the corresponding next link, the latter fixed at the final level. Differentiate in unscaled angular coordinates at the references in the given frame. At a flat reference the vector in each pin difference is tangent to the unit sphere on both sides, so the polar normalization has the same differential. The flat row matrix $G^0$ therefore gives the quadratic cost in the stack at zero terminal variation. Both $G$ and $G^0$ have bounded row and column sums and fixed microscopic stencils. Include in $G$ only prices with variable support entirely in the chosen interior, with the full neighborhoods included in the geometric bookkeeping even if a derivative vanishes.

For $B=G F$ and its flat counterpart $B^0$ the estimates (11) hold with changed constants on the relevant rows, using the local frame comparison of the price differentials. The flat identity on the infinite grids is
$$
                           (B^0)^* B^0=I .
$$
Indeed (5) in the quadratic proof holds for finitely supported $u$ and its square-summable image and then by continuity. All operators at a fixed number of levels are bounded on the full Hilbert sum. Define $J=B^* B-I$ on the interior variables. It has range $O(k)$ in terminal cells. If $\mathcal D$ is a good block, then
$$
              \sum_{r\in\mathcal D}\sum_s \|J_{rs}\|
                   \le C D^4 k^{16}\delta .                          \tag{12}
$$
Indices $r,s$ here run over all red variables including their level. To prove (12), subtract the flat identity using a lift of the block. Terms in $B^* B$ with $r$ in the block use only price rows in the $C k$ forward neighborhood. There are at most $C D^4 k^4$ of these, including all levels. For each such price row the sum over both variable indices of the difference of outer products is bounded by the difference of the two row sums in the **absolute difference norm** times the sum of the two norms, at most $C k^{12}\delta$ by (11). The flat price rows farther away contribute at most $C D^4 k^4 e^{-c k}$ by the weighted column and row estimate at the end of §5. Decrease $c_1$ in $\delta$ if necessary. All actual nonzero entries and the identity on the designated rows fit in the lift, so the remaining infinite columns of the flat identity introduce no error. This block sum avoids a second volume factor from a separate column estimate inside the neighborhood.

At fixed $V,z$ use a product standard Gaussian reference on the interior $u$ and Lebesgue reference outside, discarding only factors independent of $u$. For an interior price $W_\ell$ in unscaled units including its coefficient put
$$
       \Delta_\ell=b\left[W_\ell(U^+)+W_\ell(U^-)
                        -2W_\ell\big(\exp(z/\sqrt{2b})R\big)\right].
$$
The interior factors are
$$
   \exp(-\Delta_\ell+|(Gx)_\ell|^2/2),\qquad
          \exp[-u_r\cdot(Ju)_r/2],
$$
and the chart indicators and paired Haar factors. Indeed the Gaussian and the second set give $\exp(-\|Gx\|^2/2)$ exactly. Keep the original two-copy densities at all prices involving outside variables. The same prescription works for a partial time band. No determinant depends on $u$.

Group each factor by its price, variable or chart position. In a good block the local Taylor estimate of [the one-step proof, (10)](WILSON_PIN_TRANSMISSION.md#4-a-finite-range-uniformly-positive-comparison-matrix) gives
$$
        |\Delta_\ell-|(Gx)_\ell|^2/2|\le C (k^4 L)^3/\sqrt b .
$$
This follows by expanding both samples about the common center, with the next link also varied in a pin row. The Hessian at flatness is the square of the indicated differential since the price is half the squared chord including the coefficient. In the local frame the center and references lie within $C k^4 L/\sqrt b$ of flatness, and all polar denominators are bounded away from zero. The Haar log costs at most $C(k^4 L)^2/b$ per position and the chart indicators are one. By (12), the log of the whole product $F_{\mathcal D}$ in this block has absolute value at most
$$
 \begin{split}
   a_k&=C D^4\{ k^4[(k^4 L)^3/\sqrt b+(k^4 L)^2/b]
                                            + k^{16}\delta L^2\}\\
      &\le C k^{24}\left(D^{10}/\sqrt b+D^8 e^{-c_1 k}\right).        \tag{13}
 \end{split}
$$
Constants in the power bounds need no optimization here. First choose $A$ large for the exponentially small term, then $C_\eta$ in (1) large for the first term, since $(1+\log D)^{24}D^{-\eta/2}$ is bounded. This also enforces the smallness conditions in §§3–6 on the sets where they are invoked.


## 7. Simultaneous bad neighborhoods

The event in (10) uses $u$, so counting original bad prices without handling the inverse of the change would be insufficient. Let $\mathcal N_{\mathcal D}$ be a further fixed $C_4 k$ enlargement of the positions tested for goodness, for constants larger than the margins in §3. Use these larger neighborhoods in the block graph. For some fixed small $\rho>0$, define
$$
        Z_{\mathcal D}=\max_{a}
                 e^{-\rho\,\mathrm{dist}(a,\mathcal N_{\mathcal D})}W_a .
$$
Then
$$
                      Z_{\mathcal D}\le k
                    \quad\Longrightarrow\quad
                         \mathcal D\text{ is good}.                  \tag{14}
$$
Indeed within the larger neighborhood $W_a\le k$ and (1) gives $D^8 k/\sqrt b\le c_0$. The improved bound (7) controls $z,h$ and the $x$ within the inner part of the neighborhood by $C k_0 D^2 k$. For the $u$ entries tested in (10), sum the inverse rows of (9) against those $x$. For more distant entries use the unconditional bound of (7) with $W_a\le k\exp(\rho\,\mathrm{dist}(a,\mathcal N_{\mathcal D}))$ and a constant for the fixed additional margins. The inverse only involves indices in the chosen interior, where the first inequality of (7) applies. Choose $\rho$ below half its exponential row rate. Beyond the extra $C_4 k$ enlargement, allowing its fixed margins, this costs at most $C k_0 D^4 k e^{-c_2 k}$. Choose $A$ large and then the fixed constant $C_2$ of (10) sufficiently large, with the constants in (13) adjusted before setting $C_\eta$. Equivalently $C_2$ can be chosen first from the uniform row bounds after requiring $D^2 e^{-c_2 k}\le1$.

Consider $m$ specified blocks with pairwise disjoint $\mathcal N_{\mathcal D}$. If all are bad choose one witnessing cell $a_{\mathcal D}$ for each failure of $Z_{\mathcal D}\le k$. Put $d_{\mathcal D}=\mathrm{dist}(a_{\mathcal D},\mathcal N_{\mathcal D})$. Repeated witnesses are allowed. For any one cell $a$ the nearest points to $a$ in the disjoint neighborhoods are distinct, giving
$$
  \sum_{\mathcal D:a_{\mathcal D}=a} e^{-\rho d_{\mathcal D}}\le C_\rho,
 \qquad
  \sum_{\mathcal D:a_{\mathcal D}=a} e^{\rho d_{\mathcal D}}
               \le C_\rho\max_{\mathcal D:a_{\mathcal D}=a}e^{2\rho d_{\mathcal D}} .
$$
For these choices apply (5) to the distinct witnesses. Their squared maxima sum to at least $c k^2\sum_{\mathcal D}e^{\rho d_{\mathcal D}}$. Hence the probability for the choices is at most
$$
            (C D^4)^m\prod_{\mathcal D}\exp(-c k^2 e^{\rho d_{\mathcal D}}).
$$
Sum separately over the choices for each neighborhood, using the polynomial growth of the terminal grid. This gives
$$
            \Pr(\text{all bad})\le (C D^4 k^4 e^{-c'k^2})^m.          \tag{15}
$$
This bound holds uniformly on the allowed periodic boxes as well as intervals. All neighborhoods have size at most $C k^4$.

## 8. Exchange and uniformity

The intersection graph of the enlarged neighborhoods has degree at most a fixed constant, since the blocks have side comparable to $k$. Call an upper bound for one plus the degree $d_*$. Fix $p$ so small that $d_*(2p)^{1/d_*}<1/2$. Choose $A$ and $C_\eta$ so (15) is bounded by $p^m$ and $2a_k\le p$. These choices also allow the fixed geometric enlargements and spectral tail requirements above. Enlarge the minimum spatial period constant in (1) after fixing $A$.

Use the exact decomposition
$$
       F_{\mathcal D}=e^{-a_k}\mathbf1_{\rm good}+
                     (F_{\mathcal D}-e^{-a_k}\mathbf1_{\rm good}).
$$
The second term is the active term and nonnegative. Given the two samples and the record the choices are conditionally independent, with activation probability at most $p$ on good blocks. Thus $m$ specified disjoint neighborhoods are all active with probability at most $(2p)^m$ by expanding $\prod(p+\mathbf1_{\rm bad})$ and using (15) on each subset. Take boundary regions always active and include every $u$ on which the corresponding endpoint readings and boundary densities depend. The boundary thickness lost is $O(k)$ in terminal cells. Any connecting path has a simple subpath with at least $c n/k-C$ interior blocks and at least one in $d_*$ pairwise disjoint neighborhoods. The number of starts is $O(M)$ and the number of choices at each step is at most $d_*$. For the two-arm case use both routes. The geometric series bounds the connection probability by $C M e^{-cn/k_0}$.

On disconnection negate all $u$ vectors in the component of the right boundary region, or the exterior region in the two-arm case. At fixed $V,z$ and fixed labels this is a measure-preserving involution. Every active factor includes its entire $u$ support within its neighborhood, and is unchanged by simultaneous negation there. This includes the $J$ rows, every chart constraint and the true nonlinear prices even at singular polar averages. Every inactive factor is unchanged by individual sign changes. Consequently (9) and (6) swap the two endpoint samples on that side alone. Averaging the coupling with one endpoint originally from each replica proves (2), exactly as in [the one-step exchange](WILSON_PIN_TRANSMISSION.md#8-exchange-and-consequences). On the cylinder there are separate outside Perron weights, and on a circle both possible exits from the central region have a pinned arm.

Finally apply the [two-ended martingale proof](WILSON_PIN_INFORMATION.md#3-reveal-the-middle-in-opposite-orders) with stride $D$ in place of two. Its residual uses (2) directly and the squared $L^2$ norms of the two increments are bounded by four times the relevant shorter variation. The factor of two in the exponent is absorbed into $c$. This proves (3). For the periodic [one-box test](WILSON_PIN_SCREEN.md) the two conditional variations together are at most $C M e^{-cr/k_0}$ for terminal half-width $r$ about the opposite cuts, after dropping fixed margins. Thus widths of order $(1+j)\log(2+M)$ suffice for any fixed positive tolerance. One must still bound the dependence **between** the two terminal records on the same box. Nothing in the conditional exchange bounds that term.


[Lean audit of selected inequalities](UnifiedTheory/Audit/WilsonApeCascade.lean) · [Axiom replay](scripts/CheckWilsonApeCascade.lean) · [Finite stencil and two-stage checks](scripts/wilson_ape_cascade.py). The Lean statements concern local and scalar steps, including the parent chain, power budget and witness charge. They do not formalize the conditional law or the exchange.
