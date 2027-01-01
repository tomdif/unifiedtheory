# A local energy with dissipation at every scale, including rough regions

23 December 2026 · Research proof for review · [Finite square calculation](WILSON_SYM27_NOISE.md) · [Original rule and persistent stars](WILSON_SYM27_ISOLATED.md) · [Classical action](WILSON_SYM27_CLASSICAL_LOCAL.md) · [Gemini Route D, Wave 20](mass_gap_swarm_20261221/route_d_rg_bridge/WAVE20_SELF_CONTAINED_UV_FLOW_AND_MASK_REENTRY.md)

## 1. Result

The ordinary sym27 map has exact persistent stars at total Wilson price 24. Consequently no bound on the sum of rough visits over *all* levels by the original action can hold for that map on arbitrary fields. There are two results here.

* On the **original** map with maximum face chord and pin error sufficiently small at the input of a step, we obtain local dissipation of the sum of cubed face amplitudes. There is **no smallness condition on total energy**. The difference from the older estimate is a cubic correction to the energy used in the proof.
* A normalized auxiliary blocking kernel, with discrete marks retained between scales and a repair at sufficiently isolated marks, gives an **all-field** local inequality. In particular for every history and every number of doublings,
$$
 \boxed{\displaystyle
  \sum_{j=0}^k\ \sum_p (1-\operatorname{Re} U^j_p)^{3/2}
       + \sum_{j=0}^k|\Gamma_j|
       \le C_\kappa\left(S_W(U^0)+\kappa\sum_{j<k}W_j\right),
                                     \qquad \kappa>18 .}              \tag{1}
$$
Here $\Gamma_j$ is the set of centers of marked regions, and $W_j$ is the pin price relative to the actual centers in this rule. All constants are independent of the number of steps and the volume. We take periodic four-dimensional lattices with all final periods greater than a sufficiently large fixed number, and double each side towards the fine end. There is also a version on selected sets with nested collars. The deterministic estimate is homogeneous in the sense that it contains no constant times the volume on the right.

For (1) the auxiliary map is changed only near marked input regions. The original Wilson measure, all partition functions of the original links, and the regular branch of the block map are preserved. The distribution of auxiliary coarse links outside the regular branch need not be the one for ordinary sym27. In particular the result includes the cost of *new* marked regions originating in unmarked curvature. It is an estimate of action before integration. The entropy of regular fluctuations on large refining lattices remains a separate issue.

## 2. A cubic correction for the unmodified map

Write $e_p=(1-\operatorname{Re} U_p)^{1/2}$, $v_p=(1-\operatorname{Re} V_p)^{1/2}$, $V_l=Z_l B_l(U)$, $w_l=(1-\operatorname{Re} Z_l)^{1/2}$, with $B$ the usual polar average. A site index counts all six positive faces based there, a link index counts a single positive link. Set
$$
  E_D=\sum_D e_p^2,\quad C_D=\sum_D e_p^3,\quad
  \Phi_D=E_D-K C_D,\qquad W=\sum_{l\in J} w_l^2 .
$$
Use primes at the output. Fix $\kappa_1>18$. There exist $K>0$, $c>0$, a finite collar $h$, and an arbitrarily small fixed $\tau>0$ such that for **any** set $A$ of output sites and $D$ of input sites containing the $h$-neighborhood of $2A$,
$$
 \boxed{\displaystyle
  \Phi'_A + c C_D + c H_D
          \ \le\ \Phi_D+\kappa_1 W .}                                \tag{2}
$$
Here $J$ consists of the links on the faces of $A$, $H_D$ sums squared scalar differences of $e$ on neighboring faces of the same orientation in $D$, and we require $e_p\le\tau$ on $D$, $w_l\le\tau$ on $J$. No regularity is required elsewhere. On the input and on the tested output the price $e^2-Ke^3$ (or its primed version) is at least $e^2/2$ after reducing $\tau$. Indeed the tested $v$ are bounded by $C\tau$ by the one-step local estimate. Constants in this section are fixed before the size of the torus.

Choose $18<\kappa_0<\kappa_1$. Use the [transported square estimate (4)](WILSON_SYM27_NOISE.md#3-the-nonlinear-step), with $f=\mathbf1_D\operatorname{Im}U_p$, $g=\mathbf1_A\operatorname{Im}V_P$, zero extensions and
$$
        Q=\|f-R_U^*g\|_2^2+\|\nabla^U g\|_2^2,
                  \qquad J_3=C_D+\sum_{l\in J} w_l^3 .
$$
That proof uses only a fixed stencil collar. In particular the cost of a transport discrepancy is paid by nearby amplitudes, the zero extension supplies all boundary differences, and $f$ may include additional sites in $D$. The same proof gives, with fixed $a>0$,
$$
       E'_A + a Q + a H_D \le E_D +\kappa_0 W+C_0 J_3.               \tag{3}
$$
Here one uses $H_D\le C(Q+J_3)$ and keeps part of the positive term. The estimates hold for any such sets. Small connected components and unused interior sites require no boundary condition.

The key inequality is
$$
                    C_D\le \tfrac12 C'_A+C_1\tau(Q+J_3).              \tag{4}
$$
We give the details. For every orientation and every fine parity the constant coefficient sum of $R^*$ is $1/4$ in that orientation and zero in all others, by the [alias calculation](WILSON_SYM27_ACTION.md#3-recovering-the-fine-differences). For site $x=2y+\nu$, $\nu\in\{0,1\}^4$, and orientation $o$, put
$$
                 m(x,o)=\tfrac14\,\mathcal U_{x,y} g(y,o),
$$
where $\mathcal U$ transports by a fixed bounded path from $2y$ to $x$. Then
$$
       \sum |m|^3=\tfrac14\sum |g|^3,\qquad
       \|f-m\|_2^2\le C(Q+J_3).
$$
In fact there are 16 parities, giving $16/4^3=1/4$. For the second assertion subtract the common transported value in each orientation of the stencil for $R_U^*g$ and telescope along bounded coarse paths to $y$. The differences cost $C\|\nabla^U g\|_2^2$ after squaring and summing. The errors from changing routes are bounded at a site by $C(\sum_{\rm near}(e+w))^2$ by the small-loop transport bound and the local upper estimate on $v$. Their squared sum is at most $C J_3$. All these comparisons occur in a fixed enlargement of $2A$. Enlarge $h$ once to include it. Elsewhere both $m,R_U^*g$ vanish, so only the residual in $Q$ is needed.

The elementary inequality $|x+y|^3\le(3/2)|x|^3+C|y|^3$ and $\|f-m\|_\infty\le C\tau$ now give
$\sum |f|^3\le(3/8)\sum|g|^3+C\tau(Q+J_3)$.
For a unit quaternion with amplitude $e$, its imaginary part has length $\sqrt2 e\sqrt{1-e^2/2}$. Thus on the input this costs at most a factor $(1-\tau^2/2)^{-3/2}$ in the conversion, and on the output only the upper bound $\sqrt2 v$ is needed. This proves (4).

In particular $C'_A-C_D\ge C_D-2C_1\tau(Q+J_3)$. Subtract $K(C'_A-C_D)$ from (3) in difference form. First choose $K>C_0+2$, then $\tau$ so small that $2KC_1\tau\le\min(a/2,1)$ and $(C_0+1)\tau\le\kappa_1-\kappa_0$. Since $\sum_J w_l^3\le\tau W$, this proves (2), reducing $c$ if needed. The negative cubic term is strictly a comparison device. It does not change the Wilson weight.

In particular an ordinary history with maximum amplitudes through step $k-1$ and the selected noise below this threshold satisfies
$$
          \Phi_k+c\sum_{j<k}(C_j+H_j)
                       \le S_W(U^0)+\kappa_1\sum_{j<k} W_j
$$
on full tori or nested sets. The final amplitude need only satisfy the resulting single-step bound. Thus even spatially extended smooth curvature cannot repeatedly use a cubic error for free.


## 3. Marked regions and a collar repair

Fix $\kappa>\kappa_1$ and choose $K,c,h,\tau$ as above, with $h\ge4$. Distances are periodic maximum distances. Take a fixed integer $B_0\ge 4h+16$, $R_0=4 B_0+12$, and periods larger than $10R_0$. A state consists of $U$ and a set of sites $\Gamma$ satisfying the invariant
$$
      e_p\le\tau\quad\text{when its base belongs to }
         G=\Lambda\setminus\bigcup_{x\in\Gamma} B_{B_0}(x).           \tag{5}
$$
Boxes can overlap. At initialization take every base where some amplitude exceeds $\tau$ as a center. We are free to retain a mark even if the field happens to be small there.

Call $x\in\Gamma$ isolated if no other center lies at distance at most $R_0$. Its shell is the cubical boundary at radius $B_0+1$. Count all elementary squares lying in this boundary, with price measured in the original input. Their positive bases all belong to $G$. Let $S_x$ denote their total $e^2$. Repair each isolated center with $S_x\le\zeta$, for a sufficiently small fixed $\zeta>0$. Denote their set by $\mathcal R$. The following elementary construction gives a gauge-covariant field $U^*$ coinciding with $U$ except on edges incident to the interiors of the corresponding cubes. In each such cube all faces changed, and all faces based in the removed box, have total new $e^2$ at most $C_B S_x$. Here and below constants indexed by $B$ are finite and may depend on the fixed geometry.

Choose a vertex $a$ on the boundary. For each interior vertex $u$ choose an original field transport $P_u$ from $u$ to $a$, inside the cube. Join $a$ to each boundary vertex $v$ along a chosen boundary path with original transport $D_v$. On interior edges use $P_u P_{u'}^{-1}$, on outgoing edges to boundary vertices use $P_u D_v$, and keep boundary edges unchanged. Reversals use inverses. This has the correct transformation at both ends. The interior gauges telescope. Every face touching the interior has all vertices in the closed cube and reduces, up to conjugation, to a bounded loop of boundary edges. The boundary is a subdivided three-sphere. Its two-skeleton is simply connected, since attaching the three-cells does not affect the fundamental group. Equivalently every edge loop is a product of conjugates of square boundaries and backtracks. There are only finitely many paths needed in this fixed cube. Fix fillings once and use the triangle inequality on unit quaternions followed by Cauchy–Schwarz. This proves the bound, also for the boundary faces themselves. A positive face based at an interior vertex cannot leave the closed cube. Isolation makes all repaired cubes disjoint and separates them from the retained boxes.

Let $G^*$ be the complement of just the boxes of the retained centers $\Gamma\setminus\mathcal R$. Take an initial center cost $\eta>0$ sufficiently small compared with $\tau^2$, and then choose $\zeta$ so small that $C_B\zeta<\min(\eta/8,\tau^2)$. The repaired amplitudes are at most $\tau$ on $G^*$. For **any** input set $D$ containing the $B_0+2$ boxes of the relevant repairs, we have
$$
  \Phi_{D\cap G^*}(U^*)-c C_{D\cap G^*}(U^*)
       \le\Phi_{D\cap G}(U)-c C_{D\cap G}(U)+\tfrac\eta8|\mathcal R\cap D|.
                                                                         \tag{6}
$$
Reduce $c$ so the input difference of prices is nonnegative. Unchanged terms agree, erased terms are nonnegative, and the total new price in the altered cubes is at most the stated amount.

For use with an arbitrary $D$ which cuts some cubes we use the following more precise convention in (6). On the left one need only count the repaired field on a subset $D^*\subseteq D\cap G^*$ avoiding the entire $B_0+2$ boxes of centers in $\mathcal R\setminus D$. Then all new terms in that sum can be charged to centers in $D$ even if their cubes are cut by $D$. We use this convention below.

## 4. Propagating the marks

Form $V_l=Z_l B_l(U^*)$ with arbitrary noises. At each retained center $x$ take its projected site $\pi x=\lfloor x/2\rfloor$ componentwise. Select from the projected sites a maximal subset $\Gamma^c$ with distinct centers at distances strictly greater than $d_0=\lfloor B_0/4\rfloor$. Assign each selected site one retained ancestor projecting there. A fixed finite-range rule for this choice is available. Color the graph on all coarse sites with edges at distances $1,\ldots,d_0$ with at most $(2d_0+1)^4$ colors. Fix this coloring without reference to the fields. In successive color classes include all projected sites not already within distance $d_0$ of the accepted sites. Choose the first ancestor in a fixed order within the parent cell. Only finitely many rounds of bounded range are used. No translation symmetry is needed for this auxiliary choice.

The boxes of $\Gamma^c$ cover every output site whose $h$-neighborhood in fine units can see any retained box. Indeed if $|2y-x|\le h+B_0$ then $y$ has distance at most $(h+B_0+1)/2+d_0\le B_0$ from a selected site. In the remaining output sites perform the following tests.

1. If any link on any based face has $w_l>\tau$, add that site as a new center, of type $P$.
2. Otherwise if some output amplitude at the site exceeds $\tau$, add it as a new center, of type $F$.

Add all these sites even if they are near other new centers. The output $\Gamma'=\Gamma^c\cup P\cup F$ is a disjoint union of sets of centers, though their boxes may overlap. Condition (5) holds at the output. The type $P$ sites charge at most six sites per large pin. A type $F$ site is admissible for the estimate (2), including that site in its tested set, and has output price at least $\tau^2/2$.

Define the truncated distance and the local comparison energy by
$$
 \begin{aligned}
    l_\Gamma(x)&=\min\big(R_0+1,\ \operatorname{dist}(x,\Gamma\setminus\{x\})\big),\\
    L_D(U,\Gamma)&=\Phi_{D\cap G}(U)+
                    \sum_{x\in D\cap\Gamma}(\eta+\lambda l_\Gamma(x)).
 \end{aligned}                                                       \tag{7}
$$
For a singleton take the cap $R_0+1$. Use a small positive $\lambda$ below. The mark gets a slightly higher price if it is farther from its nearest neighbor. Thus even before a merger there can be a strict decrease.

## 5. The local inequality, with no regularity hypothesis on the field

There exist fixed $\lambda,\sigma>0$ and a fixed integer $h_*\ge h$ such that for arbitrary output sites $A$ and **any** fine site set $D$ containing the $h_*$-neighborhood of $2A$,
$$
 \boxed{\displaystyle
 L_A(V,\Gamma')+\sigma\big(
   |\Gamma\cap D|+ C_{D\cap G}(U)+|(P\cup F)\cap A|\big)
        \le L_D(U,\Gamma)+\kappa\!\!\sum_{l\in J(A)} w_l^2 .}          \tag{8}
$$
Here $J(A)$ again consists of the links on all faces based in $A$. Take $h_*=3R_0+3h+20$ for example. We explain the allocation including at boundaries.

Let $A_0$ remove from $A$ the boxes of $\Gamma^c$ and the sites of $P$ only. In (2) use $U^*$, $A_0$ and $D^*$ given by $D\cap G^*$ with the $B_0+2$ boxes of repairs centered outside $D$ deleted. This contains the required collar. A retained box cannot meet that collar by the coverage just proved, and a repair centered outside $D$ would be too distant. With (6) and the positive price at type $F$ sites we obtain
$$
 \Phi_{A\cap G'}(V)+\tfrac{\tau^2}{2}|F\cap A|
 \le \Phi_{D\cap G}(U)-c C_{D\cap G}(U)
          +\tfrac\eta8|\mathcal R\cap D|+\kappa_1\sum_{l\in J(A)} w_l^2 . \tag{9}
$$
Removing further sites of $A_0$ under the new boxes costs nothing by nonnegativity. Choose $\eta>0$ so that $3\eta<\tau^2/2$ and $18\eta<(\kappa-\kappa_1)\tau^2$. Provided $\lambda(R_0+1)\le\eta$, each new center costs at most $2\eta$, leaving at least $\eta$ in reserve from its type $F$ price or the unused large-pin budget.

It remains to pay for $\Gamma^c\cap A$. Let $S\subset D\cap\Gamma$ consist of its chosen ancestors, and $M=(D\cap\Gamma)\setminus S$. Every repair in $D$ belongs to $M$. The initial prices of $M$ supply at least $\eta |M|$ and the repairs just used at most $\eta |M|/8$. For each $x\in S$ there are three possibilities.

* If $x$ is isolated, it was retained only because $S_x>\zeta$. All its shell face bases lie in $D\cap G$. If $n_B$ denotes the number of shell squares, these faces contribute at least $\zeta^{3/2}/\sqrt{n_B}$ to $C_{D\cap G}$ by Hölder. The shells for such centers are disjoint. The distance price of $x$ cannot increase, since it was at the cap.
* If $x$ has a nearest neighbor $z$ at distance $d\le R_0$ and that neighbor belongs to $S$, their projections are distinct and separated by more than $d_0$. In particular $d\ge2$. The output distance to the nearest center is at most $\lceil d/2\rceil\le d-1$. This saves at least $\lambda$.
* Otherwise fix a nearest neighbor $z$ at distance at most $R_0$. It belongs to $D$ because $x$ projects into $A$. By this case $z\in M$. The possible increase is at most $\lambda(R_0+1)$ and there are at most $n_R=(2R_0+1)^4$ assignments per such $z$.

Take $\lambda>0$ so small that $\lambda(R_0+1)n_R\le\eta/8$. After the increases and the repairs there is still at least $3\eta |M|/4$ available, which also supplies a fixed positive price per center in the third case. Reserve half of $c C_{D\cap G}$ for the first case. The second case has already saved a positive amount per site. Taking $\sigma$ smaller than each available constant proves (8).


## 6. Summing the prices and preserving normalization

Initially $L_D(U^0,\Gamma_0)\le E_D(U^0)$ for every $D$. Each center under the initial rule has at least one face of price greater than $\tau^2$ at its own base, omitted in $\Phi$, and its cost is at most $2\eta$. At an arbitrary level, all six cubed amplitudes at a masked site sum to at most $6(\sqrt2)^3$. Each center covers at most $(2B_0+1)^4$ sites. Thus for the full lattice
$$
       C_\Lambda\le C_G+6(\sqrt2)^3(2B_0+1)^4|\Gamma|,
    \qquad E_\Lambda+|\Gamma|\le C L_\Lambda.
$$
Sum (8) forward over full lattices, using the terminal $L_\Lambda$ for the last level and these two inequalities. This proves (1). For selected $A_j$ with $A_j$ containing the $h_*$-neighborhood of $2 A_{j+1}$ the same sum gives
$$
 \begin{split}
 L_{A_k}(U^k,\Gamma_k)
 &+\sigma\sum_{j<k}\big(
       |\Gamma_j\cap A_j|+ C_{A_j\cap G_j}(U^j)
                       +|\mathrm{new}_{j+1}\cap A_{j+1}|\big)\\
 &\le E_{A_0}(U^0)+\kappa\sum_{j<k}
                              \sum_{l\in J(A_{j+1})} w_{j,l}^2 .
 \end{split}                                                        \tag{10}
$$
Count ordinary cubed amplitudes in sets at distance greater than $B_0$ from the exterior of $A_j$ if all the covering centers are to be paid from that level's restricted sum. The count applies equally to a union of neighborhoods with common sites counted once. There is no factor for repeatedly reusing the same marked ancestors.

The modified procedure is an auxiliary integration with a finite bit per site describing $\Gamma$. Its transition is given by drawing $Z_l$ independently with density proportional to $\exp(-t_l w_l^2)$ and taking the deterministic $V,\Gamma'$ of §§3–4. Equivalently, the new link density relative to Haar is the product of the normalized radial pin densities at the chosen centers, multiplied by the indicator of the correct outgoing marks from $U,\Gamma,V$. Its sum over marks and integral over output links is one for every input. This argument also holds at singular polar averages with a fixed straight-path fallback. The repairs are gauge covariant and the price and marking tests are gauge invariant. The initial marking is deterministic, so every original-link expectation and partition integral is unchanged. The process depends locally on its input with a fixed finite radius. It may use a specified coloring and coordinate choices. The ordinary regular branch, where there are no marks and all tests are strictly below threshold, uses exactly the same formulas as before.

For an immediate probabilistic corollary, on the four-cubes of [the original Wilson estimate (8)](WILSON_SYM27_ACTION.md#5-a-growing-range-of-simultaneous-defect-estimates), let $t_l\ge c_t b$ with $c_t>0$. Denote the left side of (10) by $X$. For some $c',C'>0$,
$$
         \log\mathbb E\exp(c' b X)
                \le C'\left(|A_0|+\sum_{j<k}|J(A_{j+1})|\right).      \tag{11}
$$
Take $c'\le \min(1/2,c_t/(2\kappa))$. The initial Wilson bound on the tested plaquettes supplies the first term. The conditional pin moment is at most $2^{3/2}$ per tested link by radial scaling. Iterate it over the steps. The sets here must be fixed independently of the fields. The support cost in (11) can be very large for a deep history. Thus (11) does not yet yield a scale-independent small activity estimate for a prescribed final defect.

## 7. A useful lower bound on constrained costs

One can use the same inequality to charge deterministic costs to the **entire history**, while retaining part of the lower bound at the output. For any fixed input coefficient on pin errors $\alpha>0$, set $d=\min(1,\alpha/\kappa)$. With $\mathcal A=S_W(U^0)+\alpha\sum W_j$, (10) on full tori implies
$$
 \mathcal A\ge d L_\Lambda(U^k,\Gamma_k)
        +d\sigma\sum_{j<k}\big(|\Gamma_j|+C_{G_j}(U^j)
                                   +|\mathrm{new}_{j+1}|\big).
$$
For example a prescribed price of order $\log(2+b)$ at *each* marked site of *each* level can be subtracted from $b\mathcal A$ while still retaining half of this bound for sufficiently large $b$. This applies before integrating the fluctuations and with no bound on the number of marked sites. If coefficients $b_j$ are nonincreasing, insertion of $b_j$ in (8) at step $j$ produces additional nonnegative terms $(b_{j-1}-b_j)L_{\Lambda_j}$ at the intermediate steps.

The residual price $d L$ is generally smaller than the classical stationary action. Replacing that action everywhere by $d L$ in an integral comparison would lose a bulk contribution. In particular the sum of cubic amplitudes on typical regular fluctuations is also extensive. Estimate (8) is useful in the vicinity of defects, where part of the original cost has to be retained. In a large regular exterior the stationary expansion and its correct normalization must be kept. No control of a many-step quantum effective action or of a continuum spectral gap follows from (1) alone.

