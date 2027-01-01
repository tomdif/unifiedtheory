# Comparing arbitrary classical histories at small maximum output curvature

23 December 2026 · Research proof for review · [Regular action construction](WILSON_SYM27_CLASSICAL.md) · [Localized pin energy](WILSON_SYM27_NOISE.md) · [Masked integrals](WILSON_SYM27_MASKED.md)

## 1. Goal

Use the stationary actions $A_j$ and the exact constrained minimum $\mathcal T_j$ in [the classical construction, (1)–(2)](WILSON_SYM27_CLASSICAL.md#1-statement). We give an argument for replacing the small **total** energy condition in (3) there by small **maximum** curvature, independently of the volume and the depth. As before take fixed finite $\alpha\ge4$ and the Wilson input. For simplicity take final periods at least a sufficiently large fixed constant. The fine lattices are their successive doublings.

There are constants $\delta_0,\varepsilon,c>0$ such that, whenever $\delta(V)=\max_p|V_p-1|\le\delta_0$,
$$
     \boxed{\displaystyle
        \mathcal T_j(V)=A_j(V),\qquad
        \text{cost of any history}\ \ge A_j(V)+c\,|\Gamma|.}          \tag{1}
$$
Here $\Gamma$ is defined from that history. It consists of the final sites whose fixed-size backward neighborhoods carry more than $\varepsilon$ in original Wilson and pin costs, with the leading coefficient removed. The estimate includes any number of overlapping marked neighborhoods. If $\Gamma$ is empty, all levels are regular and the fixed-group comparison gives uniqueness of the minimizing history in the tree gauge. In particular this is a deterministic statement about minima. The entropy of the high-dimensional variables in these neighborhoods is a separate question.

The proof uses local estimates for one fixed group of levels. It permits an error proportional to the oscillation of a spatial weight times the **actual local energy**, with no error independent of the weight in a regular bulk. Towards finer scales we let the weight increase slightly so that this error is paid for by positive energy. It stays zero on the original costs in the marked neighborhoods. After the sum over scales only the part of the prescribed output near $\Gamma$ still needs to be paid for.

## 2. Local prices and conventions

Use the large fixed group from [§6 of the classical proof](WILSON_SYM27_CLASSICAL.md#6-closing-the-classical-induction) plus at most one initial shorter group. All groups have size $2\le l\le L$ in lattice length, with $l=L$ except possibly the first from the fine end. Constants for this finite list of sizes are uniform. In a group write $U$ for the input, $V$ for the output and $W$ for the whole integrated stack including $U$. Assign all input sites and pin links to their projected output cells by integer division. A face is assigned by its initial vertex.

For any field put $e_x(V)=\sum_{p\ {\rm based\ at}\ x}|V_p-1|^2$. We use an extension of $A_i$ by real clipping as in [§2 of the classical proof](WILSON_SYM27_CLASSICAL.md#2-algebra-of-closed-paths-with-insertions). It has a decomposition $A_i^{\rm ext}=\sum_x a_i(x)$ with
$$
 c_0 e_x(U)\le a_i(x;U)\le C\sum_y e^{-\sigma d(x,y)}e_y(U).          \tag{2}
$$
At level zero take just the Wilson prices. We recall how to arrange the lower bound pointwise. The positive reference has a Wilson component of fixed size. Assign its elementary positive plaquette costs to their starting vertices before any symmetry average. Assign the other nonnegative reference squares to their bases. The upper bound for these squares follows by the exponential transport weights and Cauchy–Schwarz. For a clipped signed word with $k\ge3$ leaves based at $x_1,\ldots,x_k$, its absolute value is bounded by
$$
       |c(w)|(r/2)^{k-2}(|U_{p_1}-1|^2+|U_{p_2}-1|^2)/2 .
$$
Add both counters at the word's base and subtract each from the elementary price at the corresponding leaf base. The total subtraction per plaquette is at most $C M r$ times its squared chord by the coefficient bound. Here $M,r$ refer to the classical series. The remaining Wilson component is still uniformly positive for small $r$. The changes are redistributions over exponentially bounded distances. This proves (2). They preserve all derivative majorants of fixed order, since the counter coefficients per translate have the same summability. In particular the two derivatives of these extra terms have small absolute sums $O(Mr)$.

Use the notation
$$
 \begin{split}
    E_x&=\sum_{y:\ \pi y=x} e_y(U)+
        \sum_{\substack{\text{pin links }h\\\pi h=x}} |B_h-U_h^{\rm next}|^2,\\
    P_x(W,V)&=\sum_{y:\ \pi y=x} a_i(y;U)+
        \frac\alpha2\sum_{\substack{\text{pin links }h\\\pi h=x}}
                                                   |B_h-U_h^{\rm next}|^2 .
 \end{split}
$$
Thus $P_x\ge c_1 E_x$. All action prices are gauge invariant, even before the tree gauge. We may estimate directly in that gauge. Write $K_\sigma f(x)=\sum_y e^{-\sigma d(x,y)} f(y)$ for nonnegative functions and
$$
    \omega_\sigma(\theta)(x)=\sum_y e^{-\sigma d(x,y)}
                                                 |\theta(y)-\theta(x)|.
$$
We may decrease $\sigma>0$ a fixed number of times in estimates over **one** group. All kernels have bounded sums. For example
$K_{2\sigma}K_{2\sigma} f\le C_\sigma K_\sigma f$,
$K_{2\sigma}\omega_{2\sigma}(\theta)\le C_\sigma\omega_\sigma(\theta)$ and
$K_{2\sigma}\theta\le C_\sigma\theta+\omega_{2\sigma}(\theta)$ for $\theta\ge0$, by the two triangle inequalities. These estimates hold uniformly on the periodic lattices. For incidences of a finite stencil we also write $Nf$ for a bounded multiple of a finite neighborhood sum.

## 3. The comparison for one group

Take a fixed $\delta_1>0$ sufficiently smaller than $r$ and the radii in the fixed-group construction. Let $D=\{x:\text{some output face based at }x\text{ has chord}>\delta_1\}$. For every real field and $0\le\theta\le1$, we will prove
$$
 \boxed{\displaystyle
   \sum_x\theta(x)a_{i+\log_2 l}(x;V)
       \le \sum_x\theta(x)P_x(W,V)+
          C\sum_x\omega_\sigma(\theta)(x) E_x+
          C\sum_x\theta(x) K_\sigma\mathbf1_D(x).}                      \tag{3}
$$
In particular the last two terms vanish for constant weights and a regular output. A per-volume truncation remainder at this point would spoil the argument.

### 3.1 Local completion and stationary fields

Define $\widehat W(V)$ by the group stationary word formulas with output face insertions clipped as in §2, using the pullback and exponentials for the actual links. The word-valued shifts are imaginary. On every real field they have norm $O_L(r)$, and squared norms bounded by $C K_\sigma e(V)$ at their initial cell. Indeed they start in degree at least one. Keep one insertion, bounding the others by the clipping radius, and use Cauchy–Schwarz in the absolutely summable coefficients. The same estimate holds for the squared chords of their difference from the pullback. The all-field recovery estimates [of the mask construction, (5)](WILSON_SYM27_MASKED.md#2-two-local-recovery-inequalities) give
$$
       e(V)\le C NE,\qquad
       |W_h-\bar W_h(V)|^2\le C NE(\pi h).
$$
In the second bound $h$ is any integrated free link and $\bar W$ the pullback. Thus in the coordinates $W_h=\exp X_h\,\widehat W_h$, $|X_h|\le\pi$, one has
$$
          |X_h|^2\le C K_\sigma E(\pi h),\qquad
          P_x(\widehat W,V)\le C K_\sigma E(x).                       \tag{4}
$$
For the second use (2), the converse recovery of local costs from link differences and output face chords in (5) there, and exponential convolution. No regularity of the given $W$ is used.

We will extend identities proved on regular configurations to estimates in regions far from $D$. The following completion suffices and avoids a global gauge choice. Lift to the cover. Inside a cube with regular faces, map the whole lattice to the closed cube by folding each coordinate back and forth between its two boundary planes. The projection is periodic with period twice the side in steps. Pull back the oriented links, using inverse links on reversed edges. Every elementary face maps to a face or its reversal with possibly a changed base. Hence the entire periodic completion is regular. The original links inside the cube are unchanged. With the original period and the completed period possibly different, every word anchored in the smaller interior and not leaving the cube takes the same value. Tails reaching distance $t$ have bounds $C e^{-c t}$ by (2) of the classical proof, including any fixed number of derivatives when there is spare radius for the insertions. These bounds concern coefficients on the cover before periodization. They also apply to stationary shifts and finite compositions in the regular region, since a word reaching outside must have large length or be attached to an exponentially small changed argument.

For example the gradient of the total group action at $\widehat W$ in a given free coordinate, at distance sufficiently large from $D$, is bounded by $C K_\sigma\mathbf1_D$ at its projected location. On a regular completion it vanishes. The active neighboring pins are smooth there, because all their stencils lie in the regular region and the stationary shifts are small. Compare to a completed cube of side proportional to the distance and use the exponential tails. For an explicit convolution argument, differences of the shifted fields in the middle half are exponentially small by their word series. Terms reaching outside that half are exponentially small by the absolute derivative sums. The same comparison applies on the cover when the distance exceeds one of the periods. If $D$ is empty use the exact stationarity. In a fixed neighborhood of $D$ we do not differentiate an irregular pin.

### 3.2 Weighted stability around this field

We give details of the inequality
$$
     \sum_x\theta(x)P_x(\widehat W,V)
        \le \sum_x\theta(x)P_x(W,V)
           +C\sum_x\omega_\sigma(\theta)(x) E_x
           +C\sum_x\theta(x)K_\sigma\mathbf1_D(x).                    \tag{5}
$$
It is useful to take $\theta=0$ first on a fixed neighborhood of $D$ containing the finite recovery stencils and all pins which could be singular at $\widehat W$. For a general weight set it to zero there. The left side changes by at most $C\sum_{\rm near}\theta$, since prices are bounded at fixed group size, and the right weighted costs can only decrease. The change of the oscillation term is also bounded by this last charge, with a constant, since $E$ is bounded and the kernel summable. Increase the neighborhood once if needed below.

Use centered costs at $\widehat W$ by subtracting their constant and linear parts in $X$. For the fixed positive local Wilson component and the pin terms in the support of $\theta$, the local reference errors are $O_L(r)$ by the pullback comparison. As in the [two-field recovery](WILSON_SYM27_INTEGRAL.md#2-one-gauge-and-one-comparison-for-the-entire-stack), write $u_i$ for the change in a face or pin error. For each free $h$ with positive $\theta(\pi h)$,
$$
       |X_h|^2\le C\sum_{i\sim h}u_i^2+C_L r^2\sum_{h'\sim h}|X_{h'}|^2 .
$$
All required reference fields in this comparison are in regular stencils. Neighboring weights need not be positive. Also $u_i^2\le C\sum_{h\sim i}|X_h|^2$ on those stencils by Taylor expansion near the reference and boundedness away from it, including arbitrary competing fields. Multiplying by $\theta(\pi h)$, summing, and replacing each weight by that at the relevant cost base produces an error at most $C\sum_x\omega_\sigma(\theta)(x) E_x$ by (4). For the centered square itself use the lower bound by a fixed multiple of $u_i^2$ less $C_L r\sum_{h\sim i}|X_h|^2$ as in [the global comparison](WILSON_SYM27_CURVED.md#5-comparing-every-field-with-the-wilson-saddle). Consequently the sum of these centered terms dominates a fixed positive multiple of $\sum_h\theta(\pi h)|X_h|^2$, less the oscillation error, after reducing $r$.

For a nonlocal reference square based away from $D$, its reference vector is bounded by $C_L r+C K_\sigma\mathbf1_D$: use small local face errors away from the defective neighborhood and the path tail to that neighborhood. Its centered cost is bounded below by minus this factor times an exponentially weighted sum of the nearby $|X_h|^2$, by [the path remainder estimate](WILSON_SYM27_POSITIVE.md#3-rough-fine-fields-around-a-prescribed-regular-output). The part proportional to $r$ is absorbed by the positive term and the oscillation error on moving the weight. In the defect term use bounded $X_h$. The extended signed terms and the redistributions in (2) have second derivative sums $O_{L,s}(M r)$ with exponential weights. Taylor integration along real group paths gives the same absorption by decreasing $r$. Only finitely many such decreases are needed at the fixed group constants, prior to induction.

It remains to restore the linear terms. Move the weight at each cost to the differentiated link. For every nonsingular weighted base the absolute first derivative at $\widehat W$ with respect to link $h$ is bounded by a sum of
$$
       C e^{-c d(x,\pi h)} (K_c E(x))^{1/2}
$$
with a suitably small exponent. For a local square use its reference chord, for a transported square use its reference vector and exponential derivative bounds, and for the clipped words keep at least one face factor after opening one insertion. Equation (4) and the local costs at the pullback give the bound in all cases. Multiplying by $|X_h|$, using $2ab\le a^2+b^2$, and summing the differences of the weights costs at most $C\sum\omega_\sigma(\theta) E$. If a differentiated link has positive weight its entire finite pin stencil is regular, and all its derivatives can be restored including contributions from zero-weight bases. The nonlocal terms are differentiable everywhere. After this replacement the remaining linear terms are bounded by $C\sum\theta K_\sigma\mathbf1_D$ by the gradient comparison in §3.1 and bounded $X_h$. This proves (5).
### 3.3 Relating the two assignments of the stationary value

A global equality of actions at a saddle does not yet compare their local densities. Here we use the specific series from the classical proof. On regular $V$ there are signed transfers $J_{xy}$ between output sites such that, writing $i'=i+\log_2 l$,
$$
   a_{i'}(x;V)-P_x(\widehat W,V)
             =\sum_y(J_{yx}-J_{xy}),\qquad
   |J_{xy}|\le C e^{-c d(x,y)} K_c e(V)(x).                           \tag{6}
$$
The transfers have an extension to arbitrary real fields with the same bound, such that their sum at each base changes by at most $C e^{-ct}$ on replacing the field beyond distance $t$. The displayed equality is initially required only on regular fields. We describe its construction because an error proportional just to $|\Gamma|$ at **each** depth would be too large.

Use a smaller regular radius than the convergence radii of the series. A translated sum of words of degree at least two with exponentially weighted coefficient bound has magnitude per base at most $C K_c e(V)$, by retaining two insertions. If such a term is reassigned from one anchor to another at distance at most a constant times $1+n$ where $n$ is its charged path length, record the term as a signed transfer. Keeping an exponential for the distance gives exactly the bound in (6). This also works for opened sums with a charged length before simplification, for example when a connecting loop cancels on multiplication. The coefficient sums with this original length are what is bounded in the absolute estimates. Finite products, finite convolutions and any fixed number of marks on a word preserve an exponential at a smaller rate. A convenient justification for an anchor path omitted from an otherwise reduced term is to include it and its inverse as additional ordinary steps, using a smaller exponent. If insertion counts enter the length, use the spare radius in addition. For all these transfers a real extension is given by clipping the inserted faces at a fixed fraction of the convergence radius. It agrees at a smaller regular radius. Their stated dependence on the exterior follows by the same summability. This description includes the counter redistributions in §2, which can also be written by local face chords with exponentially decaying coefficients.

Here is the full list of reassignments.

* First consider the unperturbed reference group. Keep the centers of its face, pin and reference-square prices as bases, projected to the output cell. In the reference calculation of [§§3–4 of the classical proof](WILSON_SYM27_CLASSICAL.md#3-a-fixed-stack-in-the-coefficient-algebra), the substitutions into those prices keep the anchor fixed. Each price is a product of two errors of order at least one. Changing ordinary paths on the cover by a sequence of swaps is an identity at a fixed anchor. In comparing the output with $S_{i'}^+$, rotating the two-insertion word to its first face, symmetrizing with the reversed term and moving a transpose to the other slot in the exterior division all reassign such terms. In the division itself first combine coefficients of identical relative offsets with the first face held at the anchor. The equality of ordinary kernels at these offsets is an equality at the fixed anchor. Expanding $d_2^* E'+G'd_2$ moves one face by at most a unit shift in each summand of the differential. Integration by parts on the first slot is just another reanchoring, followed by the exact cube identity at that base. All have the required exponential by the bounds in §4 of that proof. When terms with opposite signs are combined, keep the transfers incurred **before** cancellation. The extra subtractions of the output reference are added back at their original anchors in $A_{i'}$.
* The finite symmetry average used on the reference **value** in that argument has a special interpretation. Before simplifying its words, evaluate the reflected or permuted reference problem at the correspondingly transformed input. Its unique minimizing history is the transformed minimizer up to the tree gauge. The individual elementary and pin prices therefore agree after the symmetry, and the symmetrized input reference squares are permuted as an indexed family. Each of these prices may be based at the transformed original site or its ordinary projected site. The two choices differ by a bounded number of cells: flooring after signed permutation differs from signed permutation after flooring by at most one per axis, and plaquette base changes are bounded. If a rotated path convention requires a face connector, use the transformed square as one indexed term prior to its path expansion. The symmetry average can consequently be accomplished by bounded-distance transfers of the original stationary prices. Only the reference group needs this symmetry step. This avoids attributing local equality to a bare identity between sums.
* For the incoming correction use the stationary family $W_t$, $0\le t\le1$, of [the classical proof, (14)](WILSON_SYM27_CLASSICAL.md#6-closing-the-classical-induction). Denote the price with input $S_i^++tR_i$ at base $x$ by $P_{x,t}$, temporarily before the counter redistributions. Differentiating its stationary value gives the explicitly substituted incoming correction assigned to $x$, plus
$$
                \sum_h \partial_h P_{x,t}(W_t,V)\cdot \dot X_{t,h}.
$$
The first term has exactly the anchor used for (12) in the classical proof. Compressing the paths in that formula and replacing the linear face representative are identities at the fixed projected base. Transfer each summand in the second term to $\pi h$. There the sum is zero by stationarity. The gradient per price starts at order one, and $\dot X_{t,h}$ at order two. To verify the latter, differentiate (14) in the coefficient space. Its right side has derivative in $Y$ of norm less than one, uniformly in $t$. The partial $t$ derivative has degree at least two by the marked-derivative estimate (13) there. The inverse from the geometric series preserves that order. Thus the products used for these transfers have the two required insertions with spare radius. The gradient at $h$ of a price at $x$ has exponential decay in the distance of these bases. For the reference terms this follows directly from the charged path lengths. For the input correction keep a fraction of the spare $e^{-sn/2}$ and geometric count bound in (13) of the classical proof to pay that distance and the reanchoring to $h$. One can transport the two factors to a common base if needed. Integration over $t$ preserves the bounds. This proves that the envelope identity used to obtain the new correction is valid up to transfers of the stated kind.
* Restore the nonnegative price assignments by the counter transfers of §2. Finite shorter initial groups only use the reference part of this argument.

This constructs (6). All statements about transformed fields are on the cover, with the periods transformed at the same time, so equality of different infinite-volume free energies is not assumed.

For a general $V$, complete a regular cube as in §3.1 near sites away from $D$. Extend the transfer expressions by the fixed real clipping just described. The identity in (6) then has a residual of absolute value at most $C K_\sigma\mathbf1_D(x)$. Indeed all terms agree with those on the regular completion up to a tail exponentially small in the distance. For incoming transfers from far away use their direct exponential distance bound. For the others use the common interior and spare exponential, as in §3.1. At sites close to $D$ use boundedness at fixed group size. If $D$ is empty no residual is needed.

Multiply by $\theta$ and sum (6) with this possible residual. The transfer terms cost at most $C\sum_x \omega_\sigma(\theta)(x)E_x$ by $e(V)\le C NE$ and the convolution inequalities. Combining with (5) proves (3). All constants are uniform as groups are iterated. This is because the input series always enters at the fixed norm of [the classical induction](WILSON_SYM27_CLASSICAL.md#6-closing-the-classical-induction), and any reductions of the exponent here are solely for the analysis of one comparison.
## 4. Selecting the sites with large local cost

Index group boundaries from the **output** downwards by $m=0,\ldots,n$. In this section $s_m$ is the ratio of the final lattice spacing to the spacing at boundary $m$, so $s_0=1$, $2^m\le s_m\le L^m$. Here $m=n$ is the original fine lattice. Use the continuous final torus in lattice units with periodic $\ell^1$ distance. A site at boundary $m$ has position $x/s_m$. Assign original Wilson and pin costs to the positions of their bases in the lattice where each price is defined. Each of the original pin prices belongs to exactly one group. Write $\mathcal E$ for the sum of these nonnegative original costs and the initial Wilson action.

Fix a sufficiently large constant $B$. Let $H_z$ be the sum of those original costs based within distance $B$ of final site $z$. For $\varepsilon>0$ small enough put
$$
                       \Gamma=\{z:H_z>\varepsilon\}.
$$
There are two elementary consequences.

* At every boundary, every $x\in D_m$ with a face chord exceeding $\delta_1$ lies within final distance at most four of $\Gamma$. In fact choose a nearest final site $z$ to $x/s_m$. If $H_z\le\varepsilon$, apply the [local pin estimate](WILSON_SYM27_NOISE.md#1-a-bound-independent-of-the-number-of-steps) to the prefix from the original input to that site. Start with a fixed small cube containing the target face. Construct earlier cubes by doubling and adding the fixed collar of that estimate on each side. All of these cubes and all required pins lie in the ball of radius $B$ in final units, since the added radii in these units are bounded by a geometric series. Take final periods large enough for these neighborhoods to embed. Use a fixed $\kappa>18$ in the estimate. The energy in its hypothesis is bounded by $\max(1,\kappa/\alpha)\varepsilon$. Thus $\varepsilon$ can be chosen uniformly so the target face has chord below $\delta_1$. The bare level follows directly. This proves the assertion.
* Let $\mathcal E_{\rm near}$ be the sum of the original costs counted at least once in $\sum_{z\in\Gamma}H_z$. Each cost is counted at most $C_B$ times. Hence
$$
             \mathcal E_{\rm near}\ge c_*|\Gamma|,
                         \qquad c_*=\varepsilon/C_B>0 .                \tag{7}
$$

If $\Gamma$ is empty every group boundary is regular. Then use (3) at $\theta=1$ or the global extended comparison [at fixed group size](WILSON_SYM27_CLASSICAL.md#7-from-the-stationary-construction-to-the-absolute-minimum). The latter gives uniqueness in the equality case. Assume below that $\Gamma\ne\varnothing$.

## 5. Spatial weights at different scales

Let $d_m(x)$ be the distance of $x/s_m$ to $\Gamma$. Choose a large constant $A$ after fixing the group estimates. Define
$$
 \begin{split}
 A_m&=A(m+1),\qquad \lambda=1/A,\qquad R_\infty=B+A+10,\\
 R_m&=R_\infty+\sum_{h=m}^{n-1}(A_h+4)/s_h,\qquad
 \theta_m(x)=1-\exp[-\lambda(d_m(x)-R_m)_+],\quad
 \zeta_m=1-\theta_m .
 \end{split}                                                         \tag{8}
$$
Thus $R_0\le B+C(A+1)$ uniformly in depth. If $y$ projects to $x$ from boundary $m+1$, their final positions are at distance at most $4/s_m$. Therefore
$$
  d_{m+1}(y)-R_{m+1}\ge d_m(x)-R_m+A_m/s_m,\qquad
                           \theta_{m+1}(y)\ge\theta_m(x).              \tag{9}
$$
In applying (3), give all pins in group $m$ the **finer** projected weight $\theta_{m+1}(y)$ at the fine base corresponding to that pin's initial point. Each such pin base is a site in that finer grid and its integer projection to the group's output is $x$. The same rule is used for each input price. In particular the original prices in (7) get weight zero, since the finer position is within distance $B$ of $\Gamma$.

The next inequality pays for the oscillation term using the change of weights. By the Lipschitz property of distance and the exponential function, for large enough $A$,
$$
      \omega_\sigma(\theta_m)(x)
             \le C_\sigma(\lambda/s_m)\zeta_m(x).                     \tag{10}
$$
Indeed the difference over distance $u$ in boundary-$m$ units is at most $\zeta_m(x)(\lambda u/s_m)e^{\lambda u/s_m}$. Take $\lambda<\sigma/2$ and sum. If
$d_m(x)\ge R_m-A_m/(2s_m)$, then (9) gives
$$
    \theta_{m+1}(y)-\theta_m(x)
      \ge \zeta_m(x)\big(1-e^{-\lambda A_m/(2s_m)}\big)
      \ge \zeta_m(x)\lambda A_m/(4s_m)                               \tag{11}
$$
for every $y$ projecting to $x$. The last inequality uses $(m+1)/s_m\le1$. By (2), the lower bound on the pin coefficients and (10), the gain in the weighted input and pin prices at all such cells covers $C\omega_\sigma(\theta_m)(x) E_x$ in (3), for a single large $A$.

At the other cells $\theta_m=0$ throughout a neighborhood of radius $A_m/2$ in boundary units. Therefore $\omega_\sigma(\theta_m)\le C e^{-cA_m}$. Here use only boundedness of $E_x$ at fixed group size. There are at most $C(R_0+1)^4 s_m^4|\Gamma|$ such cells, by covering with balls around $\Gamma$. Thus the total unpaid oscillation cost over all levels is at most
$$
           C(R_0+1)^4|\Gamma|\sum_{m\ge0}L^{4m} e^{-cA(m+1)} .          \tag{12}
$$
The region of positive $\theta_m$ is also separated from $D_m$ by at least $(R_\infty-4)s_m$ in boundary units by §4. Sum the exponential kernel first in the positive-weight cells, using $|D_m|\le C s_m^4|\Gamma|$. The total of the last errors in (3) is at most
$$
                     C|\Gamma|\sum_{m\ge0} L^{4m} e^{-c A2^m}.         \tag{13}
$$
Choose $A$ sufficiently large that (12) and (13) together cost at most $c_*|\Gamma|/4$. There is no circularity with $\varepsilon$ or the original collar $B$ in this choice.

## 6. Summation

Use (3) once at each boundary starting from $m=0$, increasing the input and pin weights by (9)–(11). The weighted input action of each group is now exactly the weighted output action at the next finer boundary. At the finest level only Wilson prices remain. Hence
$$
     \sum_x\theta_0(x)a_j(x;V)
           \le\mathcal E-\mathcal E_{\rm near}+c_*|\Gamma|/4
           \le\mathcal E-3c_*|\Gamma|/4 .                             \tag{14}
$$
The deficit in the final action at $\delta(V)\le\delta_0\le\delta_1$ is bounded by
$$
     \sum_x\zeta_0(x)a_j(x;V)
        \le C\delta_0^2\sum_x\zeta_0(x)
        \le C(B,A)\delta_0^2|\Gamma| .                                 \tag{15}
$$
For the last estimate take the sum of the exponential tails and inner ball indicators around each member of $\Gamma$, using (8). Choose $\delta_0$ last so that (15) is at most $c_*|\Gamma|/4$ and the final extended prices add up to the true regular action $A_j(V)$. Equations (14)–(15) give (1) with $c=c_*/2$ for any history with $\Gamma\ne\varnothing$. For zero depth the assertion follows by taking $\delta_0$ sufficiently small that there can be no marked site for the single prescribed field.

The stationary history constructed in [the classical induction](WILSON_SYM27_CLASSICAL.md#6-closing-the-classical-induction) attains $A_j(V)$, so necessarily has empty $\Gamma$. When $\Gamma$ is empty all group boundary fields are regular. Stationarity and global uniqueness at each extended group, with the incoming action equal to its extension there, prove uniqueness of the minimizing history up to the fixed gauge. This proves §1.

The argument compares actions before integration. A marked neighborhood contains a number of fine variables growing like the fourth power of its fine side. Its **typical** total cost in the normalized path integral can be large even when each fine plaquette is close to identity. The deterministic estimate (7) cannot simply be applied as a probability bound after integrating out these variables. Keeping the correct normalizations and the running coupling in that integral remains necessary.
