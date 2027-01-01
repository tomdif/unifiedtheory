# A fixed-depth Wilson integral with arbitrary rough output regions

23 December 2026 · Proof for review · [Positive references](WILSON_SYM27_POSITIVE.md) · [Path integrals](WILSON_SYM27_PATH_INTEGRAL.md) · [Gemini Route D, Wave 17](mass_gap_swarm_20261221/route_d_rg_bridge/WAVE17_CLOSING_B1B_II_AND_REENTRY_MAP.md)

## 1. Result and scope

Use the [stack integral (1)](WILSON_SYM27_INTEGRAL.md#1-statement-and-limits-of-the-estimate) with input $S_j^+$, $j\ge0$, where $j=0$ is Wilson. Fix the number $J\ge1$ of new finite-penalty steps, $4\le\alpha_l\le A$. Use the simultaneous tree coordinates and the prescribed final field $V$. Write $\Phi$ for the action in units of the common coefficient $b$, $I(V)=\int e^{-b\Phi}$, $M$ for the number of final sites, $m$ for the number of free links, $d_x=|V_x-1|$ for the chord of final face $x$. Distances use the final lattice, assigning all variables to cells as in the stack proof.

Fix $0<\delta\le\delta_*$ and any set $D$ of final faces containing all faces with $d_x>\delta$. There is a modified action $\Phi_D$ with the following properties for $\delta_*$ small enough. Constants depend on $J,A$ and the reference family, uniformly in $j,b,\delta$, the periods and $D$. The set $D$ is held fixed in all derivative statements. The construction includes $D=\varnothing$ and the whole face set.

* The integral $I_D(V)=\int e^{-b\Phi_D}$ has the [volume-uniform saddle expansion](WILSON_SYM27_PATH_INTEGRAL.md#1-result) for $b\ge b_0$ even if some $d_x$ equal two. The saddle and Hessian are those of $\Phi_D$. In general its output Hessian depends on $D$.
* For all real fields there are marks $P_x=e^{-b p_x}$, $x\in D$, such that
$$
   \Phi-\Phi_D=\sum_{x\in D}p_x,\qquad
   \kappa d_x^2\le p_x\le C,\qquad
   I(V)=I_D(V)\,\mathbb E_D\prod_{x\in D}P_x ,                         \tag{1}
$$
where $\mathbb E_D$ denotes the normalized integral at fixed $V$ under $\Phi_D$. In particular
$$
       -Cb|D|\le\log(I/I_D)\le-\kappa b\sum_{x\in D}d_x^2 .
$$
The modification has bounded range from $D$ for Wilson input. For $j\ge1$ the original exponentially decaying paths can extend beyond that range.
* For any nonempty $X\subset D$ let $\mathcal C_D(X)$ be the joint cumulant of the marks with distinct labels $x\in X$. If $\tau(X)$ is the minimum length of a connected lattice graph containing their bases, then
$$
   |\mathcal C_D(X)|\le C^{|X|}\exp\left(-c\tau(X)-\kappa b
                                              \sum_{x\in X}d_x^2\right). \tag{2}
$$
There is an exact expansion
$$
        I/I_D=\sum_{\mathcal P\ {\rm partition\ of}\ D}
                           \prod_{X\in\mathcal P}\mathcal C_D(X).        \tag{3}
$$
No analyticity of the original polar map at a zero average is assumed. For the threshold mask $D=\{d_x>\delta\}$, (2) gives a factor at most $Ce^{-\kappa b\delta^2}$ per marked face, including for $\delta=(\log b)^q/\sqrt b$.
* For Wilson input, $b\ge1$, original volume $V_0\ge \log(2+b)$ and original periods at least three, one also has
$$
      1\le\frac{\int I_D(V)\,dV}{\int I(V)\,dV}\le e^{C|D|}.             \tag{4}
$$
Here $D$ is any **fixed** set and both integrals run over all fields, including fields with other defects. Thus (2) can be used in absolute value under the final integral on an exact mask. The estimate has no $|D|\log b$ loss at fixed depth.

These conclusions treat a fixed number of integrations from the specified inputs. The constants need not stay bounded as $J$ increases. Neither (2) nor (4) asserts that the remaining background, as a function of the mask and $V$, already satisfies the assumptions for another step. In particular (3) uses one common modified action depending on the **entire** mask.

## 2. Two local recovery inequalities

Use $U^l$, $0\le l<J$, for the finer fields in tree coordinates and $\bar U^l(V)$ for the iterated cell pullback. Write $c_i$ for the local costs in $\Phi$, namely the bare face squares with coefficient at least $1/8$ of Wilson and the new pin squares. Use $s_i$ for the other positive squares of $S_j^+$, absent at $j=0$. Thus $\Phi=\sum c_i+\sum s_i$. Index auxiliary costs $r_a$ by free links and final faces as follows,
$$
        r_e=|U_e-\bar U_e(V)|^2,\qquad r_x=d_x^2 .
$$
There is a fixed integer $h$ and fixed neighborhoods of radius at most $h$ and bounded multiplicity such that on **every** configuration
$$
           r_a\le C\sum_{i\in N_a} c_i,\qquad
           c_i\le C\sum_{a\in N_i'} r_a .                             \tag{5}
$$

For the first inequality compare each polar block with its straight two-link transport $S$. The product of the path average with $S^{-1}$ is an average of bounded loops on the cover. Its distance to one is bounded by the sum of nearby face chords times a constant, by interchanging adjacent directions and cancelling backtracks. The distance of its unit polar factor to one is at most twice this bound, also at zero with the straight convention. Therefore every next-level face chord is bounded by a fixed sum of earlier face chords and pin chords. Iterate upwards. Each internal link is a bounded loop in the cell trees and each outgoing link can be closed by two tree paths and the inverse straight transport. So the chord of a link from the cell pullback of the **actual next level** has the same type of bound. Iterate downwards to compare with the final pullback. Squaring finite sums proves the assertion. This proof uses only contractible loops on the cover and imposes no restriction on holonomies.

Conversely, a face in the repeated pullback is trivial or a final face. Varying each of its factors costs at most the sum of the link chords. For a pin, compare each unnormalized path with the pullback of the desired output and then normalize, using $|\operatorname{polar}(A)-Q|\le2|A-Q|$ for unit $Q$ even with the zero convention. On the pullback the path differs from that output by a bounded sum of final face chords. Including the next-level output chord proves the second inequality. Enlarge $N_a$ to include every $i$ for which $a\in N'_i$. This reverse inclusion will be used for partial assignments in §9. Increase $h$ to cover these neighborhoods and the finite recovery comparisons in [the stack proof, (5)](WILSON_SYM27_INTEGRAL.md#2-one-gauge-and-one-comparison-for-the-entire-stack), including all required polar stencils.

## 3. Replacing the interior while retaining a price for curvature

Let $r(y)$ be the distance of a base cell to $D$, infinite for an empty set. Use a constant $R$ much larger than $h$, fixed below. Split the original terms by their bases,
$$
       \rho_i=\begin{cases}
              1&r(i)\le R,\\
              1/2&R<r(i)\le R+2h,\\
              0&r(i)>R+2h .
              \end{cases}
$$
Let $A_D=\{a:r(a)\le R+h\}$. Set
$$
 \boxed{\displaystyle
    \Phi_D=\sum_i(1-\rho_i)c_i+\sum_i(1-\rho_i)s_i+
                                             \kappa\sum_{a\in A_D} r_a .}  \tag{6}
$$
Take a constant $\varepsilon>0$ so small that for each local $i$, the sum of $\varepsilon$ over $a\in A_D$ with $i\in N_a$ is at most $\rho_i$. This uses the collar of half coefficients and bounded overlap. By (5) choose $\kappa>0$ such that
$$
       \varepsilon\sum_{i\in N_a}c_i-\kappa r_a\ge \kappa r_a .
$$
These nonnegative differences, the unused positive multiples of the $c_i$, and the removed multiples $\rho_i s_i$ sum to $\Phi-\Phi_D$. Assign each to a nearest mark in $D$ with a deterministic tie rule, assigning the difference indexed by face $x\in D$ to $x$ itself. There are at most a fixed number per mark and the $s_i$ are uniformly bounded by the path norm. This proves (1), including its pointwise lower price. For the face mark the same argument bounds its **local** part alone from below by $\kappa d_x^2$.

Each removed local term with $r(i)\le R$ has all of $N'_i$ covered by $A_D$. By the second inequality in (5) and finite overlap, for some fixed $0<\eta<1/2$,
$$
       \Phi_D\ge\sum_{r(i)>R+2h}c_i
                       +\eta\sum_{r(i)\le R+2h}c_i
                       +\sum_i(1-\rho_i)s_i .                         \tag{7}
$$
The final-face costs in (6) matter here. Keeping only the masses on the free links would allow a rough exact pullback to pay zero in the interior. The formulas are invariant under final gauge transformations extended by the cell trees. In a simultaneous tree gauge a free link and its pullback have identical endpoint frames under these transformations.
## 4. A single regular expansion for each fixed mask

Start at the repeated pullback, and also consider any real center $U_c$ in the tree slice at linkwise distance at most $t$ from it. All active local face and pin errors there are $O(\delta+t)$ and all active polar averages have norm at least $1/2$ when $t,\delta$ are small. Indeed their bounded stencils and the face comparisons at the pullback stay outside $D$. The auxiliary link errors are $O(t)$. For an active nonlocal square $s_i=|f_i|^2/2$,
$$
             |f_i(U_c)|\le C(\delta+t+e^{-cR}).                       \tag{8}
$$
For terminal faces within distance $R/2$ use the pullback bound and the linkwise perturbation. For the others use the summable tail of the transport kernel. Constants in these estimates and in the following stability argument can be chosen independent of large $R$.

For any real $X$ use $U_e=\exp(X_e)U_{c,e}$. Center each term of (6) separately by removing its constant and linear part in $X$, and add $(|X_e|-\pi)_+^2$ per free link. Call the centered costs $h_i$ and their quadratic parts $q_i$, including all coefficients. For $0\le\theta_i\le1$ from a common function on base cells with sufficiently small nearest-neighbor variation, one has
$$
       \sum_i\{\theta_i h_i(X)+(1-\theta_i)q_i(X)\}\ge c_0\|X\|_2^2 .   \tag{9}
$$
Here first choose $R$ large enough and then $\delta_*,t$ small enough.

To prove it, set $a_e=|U_e-U_{c,e}|$ and $u_i$ equal to the chord of the change of the unscaled face or pin error on a local term. For $e\notin A_D$, all local terms needed in the [two-field recovery](WILSON_SYM27_INTEGRAL.md#2-one-gauge-and-one-comparison-for-the-entire-stack) based there have coefficient at least half their original coefficient. The argument of that comparison is local and gives
$$
       a_e\le C\sum_{i\sim e}u_i+C(\delta+t)\sum_{f\sim e}a_f .
$$
In detail, changes of the conjugating paths multiply a face or pin error of the center. Differences of normalized blocks use the lower bound on the center's denominator only. All center faces at intermediate levels needed here are likewise $O(\delta+t)$. The final fields in the comparison are identical. For $e\in A_D$ one has the exact change of the mass error, of chord $a_e$. These two estimates cover the interface with uniform multiplicities.

For either type the centered square dominates a fixed positive multiple of its squared error change, less $C(\delta+t)\sum_{f\sim i}|X_f|^2$. This follows by expanding the square and Taylor bounding the error against its small center value. Outside a fixed small chart use boundedness and the subtracted linear term as in [the global comparison, (7)](WILSON_SYM27_CURVED.md#5-comparing-every-field-with-the-wilson-saddle). Now $|X_e|\le C(a_e+(|X_e|-\pi)_+)$, and each $u_i^2\le C\sum_{f\sim i}|X_f|^2$ by the same two chart cases. Multiply the recovery inequalities squared by $\theta_e$, sum, and move weights over the bounded neighborhoods at a cost $C\operatorname{Lip}(\theta)\|X\|^2$. This proves a lower bound $c_1\sum_e\theta_e |X_e|^2-C(\delta+t+\operatorname{Lip}(\theta))\|X\|^2$ on the weighted local and auxiliary centered costs. For the active nonlocal squares use (8) with [the path remainder bound (5)](WILSON_SYM27_POSITIVE.md#3-rough-fine-fields-around-a-prescribed-regular-output). They subtract at most $C(\delta+t+e^{-cR})\|X\|^2$. Apply the same bound with $1-\theta$ at $\lambda X$, divide by $\lambda^2$ and let $\lambda\to0$. Addition proves (9).

At the pullback this proves a uniform positive Hessian bound. The gradient there is $O(\delta+e^{-cR})$ in supremum norm. The joint Hessian has exponential row and column bounds by the path estimates, so its inverse has such bounds at a smaller exponent by exponential conjugation. All active terms are analytic in a common small complex neighborhood of the pullback with uniform sup-norm gradient and Hessian variations there. In applying this statement, vary only the links, keeping $D$ and hence the coefficients fixed. Active pins have regular denominators on that neighborhood. Nonlocal paths acquire at most $e^{C l t'}$ growth on a complex neighborhood of radius $t'$, absorbed by the path norm. The inverse function argument with the pullback Hessian frozen is then a contraction on a fixed small ball for sufficiently large $R$ and small $\delta_*$. It gives a stationary field $U_*$ with linkwise displacement $O(\delta+e^{-cR})$ and exponentially localized derivatives by the inverse derivative formula. At this center (9) with $\theta=1$ gives global minimality and uniqueness in the tree slice, since the total linear part vanishes.

The result is
$$
 -\log I_D(V)=b\,\Phi_D(U_*,V)+\tfrac12\log\det H_D(V)
     +\tfrac{3m}2\log\frac b{2\pi}+m\log(2\pi^2)+\mathcal R_D(V),       \tag{10}
$$
where $H_D$ is the free-link Hessian. For $b\ge b_0$,
$$
      |\mathcal R_D|\le CM/b,\qquad |\partial_e\mathcal R_D|\le C/b,
       \qquad |\partial_e\partial_f\mathcal R_D|\le(C/b)e^{-c d(e,f)} .
$$
For the log determinant replace $1/b$ by one. To check applicability of [the integral proof](WILSON_SYM27_PATH_INTEGRAL.md), use cutoffs in the shift of a link only for **active** polar maps depending on it. The auxiliary masses are analytic local costs with bounded support, and (9) supplies the required bound for every subset of the averaging boxes. The coefficients of path words are only reduced, and their support and derivative counts are unchanged. None of the marginal Gaussian bounds, inverse estimates or rooted sums needs translation invariance of the action. The derivative of $H_D$ at an external parameter still has exponential bounds in the sum of the two distances to that parameter, since every contributing word visits it or a fixed neighborhood. These are exactly the inputs of §§2–5 of that proof. The estimate of simultaneous excursions there holds under $\mathbb E_D$. No Hessian comparison with the translation-invariant flat output is used inside the holes.

## 5. The volume comparison after final integration

For $j=0$, (7) gives
$$
   \frac{\int I_D}{\int I}
          \le \mathbb E\exp\left((1-\eta)b\sum_{r(i)\le R+2h}c_i\right),
$$
where the law on the right is the **unmodified** stack including the output. All $c_i$ in this law are gauge invariant. Thus undo the tree gauge and integrate the pin variables from the top down. With $w(t)=\int e^{-t(1-\operatorname{Re}U)}\,dU$, each affected pin contributes exactly $w(\eta\alpha_l b)/w(\alpha_l b)\le C_\eta$ by the ordinary one-link integral. The remaining problem is on the original Wilson torus.

For any set $F$ of original plaquettes, the [axial repetition estimate](WILSON_RG_EXIT_AUDIT.md#2-repeating-one-layer-and-choosing-a-signed-vertex) gives
$$
 \log \mathbb E_b e^{(1-\eta)b\sum_{p\in F}(1-\operatorname{Re}U_p)}
             \le |F|\,[f(\eta b)-f(b)] ,
$$
where $f$ is the homogeneous log integral divided by original volume $V_0$. Indeed, each orientation samples a uniformly chosen face of its orientation. The event that any coefficient changes has probability at most $|F|/V_0$, and on it prices are nonnegative and all coefficients at least $\eta b$. In this step one needs axial repetition only on the original law with its coefficient changes.

Gauge a spanning tree to identity and restrict the remaining $3V_0+1$ links to caps of chord $b^{-1/2}$. Each face costs at most $8/b$, so $f(b)\ge-\frac32(3+1/V_0)\log b-C$. Conversely, retain the [triangular family of $3(V_0-1)$ faces](WILSON_EXIT_MASKS.md#1-a-triangular-set-of-faces) and integrate each pivot in reverse order. This gives
$$
    f(\eta b)\le3(1-1/V_0)\log w(\eta b)
               \le-\tfrac92(1-1/V_0)\log b+C_\eta .
$$
Hence the difference is bounded by $C_\eta+6\log(b)/V_0$. Since the number of affected faces and pins is at most $C|D|$, this proves (4), including the lower bound from (1). In particular there is no minimum **side** condition involving $\log b$ in this estimate.
In fact (1), (5)–(7) hold on all fields regardless of whether $D$ covers the defects. Thus for Wilson input the actual final marginal satisfies, for **any** prescribed set $X$ and thresholds $t_x\ge0$,
$$
 \boxed{\displaystyle
     \mathbb P(\forall x\in X,\ d_x\ge t_x)
                  \le \exp\left(C|X|-\kappa b\sum_{x\in X}t_x^2\right).} \tag{11}
$$
Take $D=X$ and integrate the upper bound in (1) using (4), without imposing any condition on the other faces. This conclusion alone also follows from (5) and the axial estimate. The use of (6) is that the regular integral (10) can be retained for the expansion on an exact mask.

## 6. Local marks and arbitrarily long paths

We give the details for (2) because a pointwise bound on a positive square does not justify an absolute path expansion of its exponential. For fixed $D,V$ as in §1 use the **real** center $U_*$ in (10) and coordinates $U_e=\exp(Y_e/\sqrt b)U_{*,e}$. Put $\widehat P_x=e^{\kappa b d_x^2}P_x$. Its local part is bounded by one, by the assignment in §3. This part may be merely measurable on rough fields, and has bounded support in a fixed neighborhood of $x$. Consider
$$
        \mathcal G(z)=\mathbb E_D\prod_{x\in D}(1+z_x\widehat P_x).
$$
The coefficient of $\prod_{x\in X}z_x$ in $\log\mathcal G$ is the desired cumulant of the normalized marks. We will use a fixed polydisk $|z_x|\le z_0$ sufficiently small, independently of $b$.

For Wilson input all marks are local. For $j\ge1$ a mark also has at most a fixed number of factors
$$
                  \exp(-b|f_i(U)|^2/2),\quad
      f_i(U)=\sqrt{\rho_i}\,([T_j]_U F(U))_i
$$
with possible symmetry terms. Constants from a finite symmetry average are included in $f_i$. Expand the vector $f_i=\sum_p f_{ip}$ in **single** paths as in [the positive action](WILSON_SYM27_POSITIVE.md#2-a-uniformly-positive-extension-from-exact-two-forms), including the terminal face. For a large constant $L_0$, fixed independently of $b,\delta$, write
$$
 \sqrt b f_i(U)=A_i(Y)+\sum_{l_p>L_0}Z_{ip}(Y),\qquad
 Z_{ip}=\sqrt b(f_{ip}(U)-f_{ip}(U_*)).
$$
Thus $A_i$ contains the short paths and the values of all long paths at the center, multiplied by $\sqrt b$. Only the short paths in $A_i$ depend on $Y$. For some $\sigma>0$, decreasing it to absorb fixed powers of length,
$$
                 |Z_{ip}|\le C e^{-5\sigma l_p}\|Y_{P_p}\| .           \tag{12}
$$
Here $P_p$ includes the path and face. Differentiate along $\exp(tY_e/\sqrt b)U_{*,e}$, $0\le t\le1$, and use real unitarity even outside the principal ball. The derivative contributes the reciprocal $\sqrt b$, cancelling the prefactor. The bound holds with repeated coordinates and winding paths because length powers are summable.

With independent standard real Gaussian three-vectors $g_i$ per such square, its exact representation is
$$
  \mathbb E_{g_i}\ e^{\,\mathrm i g_i\cdot A_i(Y)}
          \prod_{l_p>L_0}\left(1+
                   (e^{\,\mathrm i g_i\cdot Z_{ip}(Y)}-1)\right).        \tag{13}
$$
The first factor has modulus one. Expand only the product. Each mark label consists of its base and the finite subset of long paths selected from its squares. At most one label per base can be selected. Include in its support the bounded local neighborhood, all the short paths there and the selected long paths. Include the cells connecting these pieces to the base. Its weight is $1+\sum l_p$ for the selected paths. The auxiliary $g_i$ are private to this mark and may be integrated in the label.

Here is an absolute bound for any set of distinct selected marks. For a selected long path use
$$
 |e^{\,\mathrm i g_i\cdot Z_{ip}}-1|
     \le C e^{-4\sigma l_p}\,
               e^{-\sigma l_p}|g_i|\,\|Y_{P_p}\| .
$$
For any $\zeta>0$, bound the last three factors by
$C_\zeta\exp(\zeta e^{-\sigma l_p}(|g_i|^2+\|Y_{P_p}\|^2))$.
Absorb $C C_\zeta$ into $e^{\sigma l_p}$ by increasing $L_0$. The sum of $e^{-\sigma l_p}$ over paths visiting any fixed coordinate is bounded uniformly and tends to zero with $L_0$, by the polynomial counts of types and translates on the cover. Each square belongs to one mark. Choose the remaining tilt small and integrate the auxiliary Gaussians. For $n_m$ marks and total selected length $L_m$ this proves the pointwise majorant
$$
    (C z_0)^{n_m} e^{-3\sigma L_m}
                             \exp(\zeta'\|Y_P\|^2),                    \tag{14}
$$
where $P$ is the union of the selected supports and $\zeta'$ may be as small as needed. The case of no long paths requires no tilt. This bound has no factor $e^{b\sum_p O(e^{-\sigma l_p})}$ and no support growing with $b$. The subtraction at the center in (12) is essential to that conclusion.

## 7. Connected estimates

We detail the combination of (14) with [the path integral proof, §§3–5](WILSON_SYM27_PATH_INTEGRAL.md#3-small-determinant-cost-for-long-supports). The Gaussian expansion is for the numerator of $\mathcal G$ before dividing by the integral with no marks. Real centers are fixed, so there is no motion of any mark in a parameter. The complex variables used for decoupling change only the Gaussian covariance. In particular (13) is used only for **real** $Y,g$.

Let $n_o$ count ordinary selected labels, $L_o$ their long-word length. The marginal covariance perturbation estimate in that proof remains valid and gives the majorant
$$
          (K/\sqrt b)^{n_o}(K z_0)^{n_m}
                                    e^{-\sigma'(L_o+L_m)}              \tag{15}
$$
for some $\sigma'>0$. Indeed include the short part of each mark in the short-coordinate set $Q$ there, so $|Q|\le C_{L_0}(n_o+n_m)$. The full coordinate count is at most $C_{L_0}(n_o+n_m)+C_*(L_o+L_m)$ with $C_*$ independent of $L_0$. Use (14) with a small enough tilt, and apply the conditional Gaussian estimate (4) of that proof. The tilt and covariance perturbation can cost less than half the length decay on the long coordinates and less than the stability margin from (9) on $Q$. The extra determinant cost on the short part goes into $K$ per label. The unmarked singleton gain $K/b$ in expectation is unchanged. For a marked singleton use $K z_0$. The same argument justifies passing from finite path selections to (13) in each finite volume by absolute summation.

For every $\lambda>0$ the mark labels satisfy
$$
       \sup_y\sum_{a:\ y\in P_a}e^{-\lambda w_a}<\infty ,
       \qquad w_a=1+\sum_{p\ {\rm selected}}l_p .
$$
At one base the sum over subsets is bounded by the product of $(1+e^{-\lambda l_p})$, finite by the path counts. For a specified site one can also sum over each selected path meeting it, keeping the other choices unrestricted. The translate count at each length is polynomial, and there are boundedly many mark bases capable of owning any one square. The same reasoning covers the added connecting cells. Different choices at the same base are declared incompatible. Equivalently, their simultaneous choice is forbidden already in the initial support component, since they share a base. This restriction is internal to such components and is preserved by factorization. Dropping it only in the positive tree sums is an upper bound.

Use the support-distance expansion of the covariance from that proof with (15). A connected term can be joined by a graph of length at most
$$
        C_{L_0}(n_o+n_m)+C_*(L_o+L_m)
                         +C\sum_{\rm chosen\ covariance\ edges}d(u,v).
$$
Indeed join each label internally along its paths and local box, join adjacent labels by bounded paths and use shortest paths for the designated covariance edges of a spanning tree. This proves the same estimates with a **tree length** in place of the diameter there. After extracting a sufficiently small exponential of that length, the remaining geometric sums are bounded by $\exp(\eta_0 |P|)$ with $\eta_0$ small by increasing the separation threshold. The tree-edge cost is still
$$
   J(a,a')=\mathbf1_{\operatorname{dist}(P_a,P_{a'})\le D_0}
                       +C\sum_{u\in P_a,v\in P_{a'}}e^{-\lambda d(u,v)} .
$$
For every fixed sufficiently small $s>0$ we have $\sum_{a'}J(a,a')e^{-s w_{a'}}\le C_s w_a$ by the support count. The rooted branch recursion now has vertex smallness $K\max(b^{-1/2},z_0)$ with a remaining exponential in weight. First fix the geometric cutoffs, then take $b_0$ large and $z_0$ small. The recursion and the log tree bound of [§5 of the path integral proof](WILSON_SYM27_PATH_INTEGRAL.md#5-logarithm-localization-and-excursions) give a bounded absolute log sum rooted at any given site with an exponential in total connecting length. In the log step, incompatible supports add at most a fixed distance per connecting edge, covered by the spare weight. No lower estimate on the probability of the full mask is used.

Division by the unmarked normalization subtracts exactly the clusters with no marks. For the coefficient with distinct marks $X$, every remaining term under consideration joins all their bases, so its length is at least $\tau(X)$. Root at any one of those bases and remove $z_0^{|X|}$ from the absolute majorant. Restoring $e^{-\kappa b d_x^2}$ proves (2). Exponentiating and extracting the multilinear coefficient gives (3). These are **joint cumulants**, with no additional factorial in their bound for distinct marks.
## 8. Locality at changing masks

Two derivative consequences will be useful. The conditional cumulant proof permits one or two additional bounded local marks with no small exponential prefactor. Give each a separate small source and include it in the same majorants. It also permits one or two insertions of a path square $s_i$, with base $i$. Expand the square itself into two-path words with their original exponential bounds. Take one such word as part of the support of the insertion. Its bounded coefficient pays for the length and the determinant perturbation just as in (15), with no $\sqrt b$ factor needed. Therefore the connected estimate still holds, including all inserted bases in $\tau$ and charging the original exponential only on the original marks.

The same bounds hold along a convex interpolation between two masks admissible for a common $V$. At every center in §4 use linearity of (9). A pin active for either endpoint has its regular stencil, and the uniform gradient and analyticity argument at the pullback applies to the interpolation. Use real centers for the cumulant estimates. This avoids any differentiation of a sharp field cutoff.

Suppose two pairs $(D,V),(D',V')$ agree within distance $L$ of the bases of $X$, with $L$ larger than a fixed multiple of $R+h$. This includes agreement of all links needed there. The same tie rule is used, based on the relative offsets and orientations of the eligible faces. Then
$$
 |\mathcal C_D(X;V)-\mathcal C_{D'}(X;V')|
   \le C^{|X|}\min(1,b e^{-cL})
                    e^{-c\tau(X)-\kappa b\sum_{x\in X}d_x^2}.           \tag{16}
$$
Here and below exponents may be decreased. To prove it first enlarge the masks to their union together with every face incident to a changed link. Then join differing links by geodesics, then remove the extra masks. All changes to action coefficients take place far from $X$. Use one convex interpolation for each change of mask, and move all changed links in parallel at speeds at most $\pi$. The common enlarged mask is admissible throughout that motion. All mark functions at $X$ are unchanged as functions of the **original integrated links**. Indeed their allocation depends only on the mask in a fixed neighborhood. The tails of assigned squares use the integrated input field and involve no external $V$. Differentiating a joint cumulant under the normalized integral inserts $-b\dot\Phi$ into its connected cumulant, by differentiating the logarithm of the source integral. This can be done directly in the integrated links before changing to centered coordinates. External $V$ derivatives of the action are bounded local functions, even at a zero polar average, since $V$ only occurs in final pins and auxiliary costs. Changes of a mask give bounded local functions and the path squares just considered.

Sum the insertion estimates over the affected sites $y$. The joining length is at least both $\tau(X)$ and $d(y,X)$. Split the exponent between these bounds and a summable tail. The sum outside distance $L-O(1)$ is at most $C|X|e^{-cL}$. Absorb $|X|$ into $C^{|X|}$ and also use (2) at both endpoints. This proves (16) including the minimum. The argument also applies to expectations of fixed bounded local insertions, with a factor $Cb e^{-cL}$ and no marked-face price. It applies to a local change of action including its assigned path squares since those are permitted insertions.

There is a useful representation of the remaining background. Start from the mask of **all** faces, where
$$
       \log I_{\rm all}(V)=m\log w(2\kappa b)-\kappa b\sum_x d_x^2 .
$$
Delete the faces outside $D$ in random order, for example by independent continuous priorities. For each face $x$ let $g_x(V,D)$ be the expected change of the log integral when that face is deleted, zero if $x\in D$. Then
$$
        \log I_D(V)=\log I_{\rm all}(V)+\sum_x g_x(V,D),\qquad
         |g_x|\le Cb.                                                 \tag{17}
$$
In fact for a deletion the change is $-b$ times the integral over the convex interpolation of the mean of the action difference. This difference uses boundedly many terms with bases within fixed distance of $x$ and coefficients determined there. Couple the priorities on two inputs agreeing inside distance $L$ of $x$. The two pairs of intermediate masks, just before and after deletion, coincide locally. Apply the preceding expectation comparison at each interpolation parameter. To compare two such interpolations enlarge each endpoint mask by the same exterior faces, keeping the local deletion unchanged, then vary the links, then remove the extra exterior masks. Every intermediate action is a convex combination of admissible masks and all changes are distant. This proves
$$
       |g_x(V,D)-g_x(V',D')|\le Cb^2 e^{-cL}.                            \tag{18}
$$
Mask coefficients can depend discontinuously on the fields when $D$ is chosen by a threshold. Equations (16) and (18) concern actual agreement inside the indicated neighborhood, including the mask, and do not differentiate that choice.

## 9. Keeping the other defects inside the exact integral

Now use Wilson input and the volume assumption in §1. Take $D(V)=\{x:d_x>\delta\}$ and write $Z=\int I$. For any fixed subset $S\subset D(V)$, leave all marks outside $S$ inside the expectation. Pointwise in $V$,
$$
     I_D(V)\mathbb E_D\prod_{x\in D\setminus S}P_x
       =\int e^{-b\Phi+b\sum_{x\in S}p_x}
       \le\int e^{-b\Phi+(1-\eta)b\sum_{i\in F(S)}c_i}.                 \tag{19}
$$
Here $F(S)$ is a **fixed** neighborhood in the local cost labels, of size at most $C|S|$, independent of the remaining defects. To prove the bound, write the exact partial sum
$$
      \sum_{x\in S}p_x=\sum_i q_i c_i-\kappa\sum_{a\in A_S}r_a ,
$$
where $A_S$ denotes the assigned auxiliary indices and $0\le q_i\le\rho_i$. The coefficients $q_i$ are zero outside $F(S)$ by §3 and $j=0$. If $q_i>1-\varepsilon$ then $\rho_i=1$ and **every** $a\in N_i'$ belongs to $A_S$. Indeed $a\in A_D$ by the collar, and $i\in N_a$ by the reverse inclusion in §2. If that auxiliary index were assigned elsewhere, its reserved coefficient $\varepsilon$ of $c_i$ would be absent. Consequently the sum of $c_i$ over these high coefficients is bounded by $C\sum_{a\in A_S}r_a$ by (5) and bounded overlap. On all other terms $q_i\le1-\varepsilon$ already. Decrease $\eta$ to $\min(\eta,\varepsilon,\kappa/C)$ if necessary. This proves (19) without any assumption on the shape of $S$ or on how the neighboring terms were assigned.
By the same axial and pin calculation as in §5, the integral of the right side of (19) is at most $Z e^{C|S|}$. For an additional event $E$ on the fields one can retain a factor $\mathbb P(E)^{\eta/2}$, increasing $C$ if necessary. Apply Hölder with powers $1/(1-\eta/2)$ and $2/\eta$, and use the axial estimate with the still positive retained fraction $1-(1-\eta)/(1-\eta/2)$.

Here is an application to a change of **any collection of interaction blocks at once**. Let $\mathcal C'_D(X)=\mathcal C_D(X)+e_X(V,D)$ and evaluate (3) with these new blocks and the original $I_D$, calling the resulting possibly signed density $I'$. Suppose that on the threshold masks
$$
        |e_X|\le u_X
$$
with deterministic bounds for each nonempty set of faces. Then
$$
 \boxed{\displaystyle
       \frac1Z\int|I'-I|\,dV
            \le \exp\left(\sum_{X\ne\varnothing}e^{C|X|}u_X\right)-1 .}  \tag{20}
$$
Expand the difference in (3) according to the unordered nonempty family of disjoint blocks where $e_X$ was selected. For any such fixed family with union $S$ the remaining sum over partitions of $D\setminus S$ is **exactly the positive expectation** in (19), by the moment and cumulant identity. The contribution vanishes unless $S\subset D$. Bound the selected changes, use (19) and integrate over $V$, dropping this last constraint. There is no sum over the possible other defects because $D(V)$ is determined by $V$. Finally drop disjointness in the majorant and sum the exponential series. Taking absolute values before summing the untouched blocks would have introduced a cost from every small block in the lattice.

## 10. A finite-range approximation with an integrated error

For $L$ above a sufficiently large fixed constant, delete all blocks of joining length greater than $L$. For the remaining blocks evaluate (2)'s defining cumulant using a completion agreeing with $(V,D)$ within distance $L$ of $X$. One can retain the links there, set the others to one and take the threshold mask of the completed field, using an extra layer to preserve the mask at the prescribed sites. Likewise evaluate $g_x$ in (17) with a completion inside distance $L$ of $x$. This gives functions only of links in a range $O(L)$, with constants independent of volume. Gauge invariance can be imposed by averaging local site frames on the retained links before completion. The original conditional quantities are gauge invariant and the estimates uniform in these frames. Use the same torus for the completed functions. Volume-independent identification between different tori would need a further comparison.

Write $\widetilde I$ for the resulting expression, including the localized background. If $b\delta^2\ge C_0$, then for $j=0$
$$
 \boxed{\displaystyle
       \frac{\|\widetilde I-I\|_1}{Z}
                    \le \exp(C M b^2 e^{-c L})-1.}                    \tag{21}
$$
If the background is kept exact the exponent can be replaced by $C M b e^{-cL-\kappa b\delta^2}$. Indeed the change to each interaction block by (2) and (16) is at most
$$
     C^{|X|} b e^{-cL}e^{-c\tau(X)-\kappa b\delta^2 |X|}.
$$
For each root face $x$, $\sum_{X\ni x,\ |X|=k}e^{-c\tau(X)}\le C_1^k$. To see it, traverse a minimum joining graph along a tree, visiting its terminals in order. There is an ordering starting at $x$ whose sum of consecutive distances is at most $2\tau(X)$. Sum the exponential with coefficient $c/2$ over all ordered lists, bounding each step by the summable lattice kernel including the six orientations. Thus (20) sums geometrically for $b\delta^2$ large. The change of the logarithm of the background costs at most $C M b^2 e^{-cL}$ uniformly by (18). Multiply this factor into the previous $L^1$ estimate by the triangle inequality to obtain (21).

For example, for prescribed $0<\epsilon\le1$, it suffices to take $L\ge C'(1+\log(M b^2/\epsilon))$ to make (21) at most $\epsilon$. Any later **normalized** soft blocking steps are Markov kernels and are contractive in $L^1$ for signed densities. Thus this particular error does not increase in those steps, at the same normalization. The partition functions differ by at most $\epsilon Z$, and when $\epsilon<1$ their log integrals differ by at most $-\log(1-\epsilon)$. These are finite-volume estimates. The approximation includes arbitrary densities of defects via (3) and (17). It can have signs, has a range growing with the requested accuracy and volume, and is not a proposal to fit the blocked law by a single Wilson coefficient.

## 11. What can be reused

The proof of (20) uses a local exponential-moment estimate on the input, applied with the still positive retained fraction from (19). The geometric argument needs local positive costs with (5), including the reverse allocation. The fluctuation argument uses (9), localized analyticity near the masked saddle and the long-path majorants. These are distinct inputs. An arbitrary coarse action need not have them even if its Hessian at flat fields has the correct symbol.

In particular, the third derivative assertion in [Route D, Wave 17, §2.1](mass_gap_swarm_20261221/route_d_rg_bridge/WAVE17_CLOSING_B1B_II_AND_REENTRY_MAP.md) does not by itself give the $O(1/b)$ singleton improvement of the integral proof. One needs control of the remainder after the odd cubic term, and analytic parameter estimates require a separate argument for smooth cutoffs. Multiplying an extensive action by a single cutoff requiring regularity everywhere would also lose locality. The mask in (6) is fixed during expansion. The final choice $D(V)$ is used only in the real integration and the integrated stability estimate (20). The next steps require estimates on the evolution of the actual regular action, on the reinsertion of the signed terms, and on the coupling flow and exit. This is a fixed-depth result.
## 12. Finite checks

The [Lean module](UnifiedTheory/Audit/WilsonMasked.lean) proves the reserved-share and partial-assignment inequalities and the scalar error iteration, as well as two [finite reveal](WILSON_SLICE_REVEAL.md) inequalities. In the partial-assignment statement use $W_{ia}=C\,\mathbf1_{a\in N'_i}$, so the high-share inclusion gives the required recovery hypothesis and bounded overlap gives the column budget. For the signed iteration, expose changed blocks one by one. Let the error at removed set $S$ be the normalized $L^1$ change on the remaining marks divided by $e^{C|S|}$. A new block $X$ contributes at most $u_X e^{C|X|}$ times one plus the previous error for $S\cup X$, or contributes zero on overlap. Equation (19) supplies the one. The iteration then gives the product of $(1+u_X e^{C|X|})$ minus one, bounded by (20). The [axiom check](scripts/CheckWilsonMasked.lean) returned only the standard three axioms for all eight deductions. The analytic hypotheses, geometric construction and integral identities are outside this formal check.
