# A comparison test for the rectangular pressure under blocking

1 January 2027 · Analytic proofs for review · [Formal pressure implication](WILSON_RECT_PRESSURE.md) · [Finite transfer comparison](WILSON_COUPLED_CORNERS.md)

Use the ordinary defining $SU(2)$ Wilson law with half-trace coefficient $\beta>0$, including every sector. At one retained pair keep this same $\beta$ for all original tori. Let $L(n)$ be twice the log partition on $((2n)^3,n)$ minus the log partition on $((2n)^3,2n)$. Here and below $n$ counts ticks. Thus $L_R=L(2RD)$ in the formal implication.

[WilsonFlexibleGap](external/yang_mills/ThreeReadings/WilsonFlexibleGap.lean) now verifies the variable even clock argument directly at the smaller threshold $16/700$. The [common slab](WILSON_MARKED_CUT.md) has also been proved. For even $n\ge12800$, the [44-step Lean proof](WILSON_PACE.md) now gives the starting threshold $0.052$. The larger threshold $.24729$ in this note still uses the separate coupled-corners argument.

The sufficient test below allows a dyadic clock chosen at each mesh, has a completely explicit terminal estimate and charges **only the change of the mean error density under time doubling**. Its intermediate-scale bound is open. Sections 3–4 give obstructions to two shortcuts to that bound.

## 1. A flexible clock and a summable comparison

At arbitrarily late retained periods and then arbitrarily late retained meshes there, it suffices to have an even $8192\le n\le K D$, $K$ fixed, with
$$
                      L(n)\le .24729.                                      \tag{1}
$$
Indeed the purity $e^{-L(n)}$ exceeds $(1+.14315^2)/(1+.14315)^2$. The largest normalized weight at time $n$ is at least the purity, hence above $1/2$. Merging the other weights gives the reverse bound $(1+u^2)/(1+u)^2$ with $u=\operatorname{Tr}Q^n-1\le1$ and $Q$ the Perron-normalized transfer. Thus $u<.14315$. Apply [coupled corners (1)](WILSON_COUPLED_CORNERS.md#1-result) at $t=2RD$ and spatial sides $2t$, with any fixed integer $R\ge1981 K$. This gives
$$
  L_R\le 2\log\operatorname{Tr}Q_{(2t)^3}^{t}\le2e^{-.017t/n}<16/1500 .
$$
The first inequality uses the unit Perron eigenvalue at time $2t$. This reaches all three formal rows. The use of coupled corners here is an analytic input distinct from the formal pressure implication. One may instead work at $n=2RD$ with the formal threshold directly. For that choice $D$ is odd in the construction, so division of all lengths by two can be repeated at most $1+v_2(R)$ times. The flexible clock avoids this obstruction.

Take $n=2^J m$ with $m\ge 3$. At coarsening $j=1,\ldots,J$ let $s_j=n/2^j$. On each of the two tori push the preceding **unnormalized** weight to the new variables by any probability kernel. Suppose its log density relative to the new base measure is
$$
              W_j+ c_j V + \sum_{x} r_{j,x}.
$$
Here $W_j$ is the trial log weight used for the next step, $V$ is the new volume and $c_j$ is common to both geometries. Use bounded log weights and residuals at each finite step. The starting $W_0$ is the exact Wilson log weight. Write $d_j(v)$ for the short minus long difference of the site averages of $\langle r_{j,x}\rangle$ in the trial laws tilted by $v\sum_x r_{j,x}$. These averages need no translation invariance. Write $L^{(J)}$ for the terminal trial loss. Then
$$
             L(n)= L^{(J)}+16\sum_{j=1}^J s_j^4\int_0^1 d_j(v)\,dv.            \tag{2}
$$
Pushing preserves each partition. Differentiating each tilted log partition, the volume terms cancel since the short volume is $8s_j^4$ and the long volume is twice that. Telescope. In particular, for any $\eta>0$,
$$
 \int_0^1 d_j(v)\,dv\le C s_j^{-4-\eta}
 \quad\Longrightarrow\quad
 L(n)\le L^{(J)}+\frac{16 C m^{-\eta}}{1-2^{-\eta}}.                        \tag{3}
$$
Only an upper bound is needed. Large extensive terms shared by the two geometries are harmless. A one-sided error of order $s_j^{-4}$ at every scale would instead accumulate a factor $J$.

For example, take $m=64$, $\eta=1$, $C=.49$, with terminal ordinary Wilson coefficient $0\le b\le\tfrac12\log(641/640)$. By §2 the right side is at most $.245+1.63\cdot10^{-11}$, sufficient for (1). This is a conditional test on local mean differences when a blocking with local residuals is available. The existence of any such good sequence of blockings on the actual family is unresolved. In particular an arbitrary nonlocal residual in (2) can contain the entire original problem.

## 2. An unconditional terminal estimate

For ordinary Wilson coefficient $b$ in the interval just given and $m\ge3$,
$$
             0\le L(m)\le384\log(22/21)\,m^4 2^{-m}.                        \tag{4}
$$
Nonnegativity follows from the [finite pressure argument](WILSON_RECT_PRESSURE.md). Drop a common per-face factor and use $1+g_f$ with $g_f=e^{b(1+\mathrm{Re}\,U_f)}-1\in[0,1/640]$, writing $\mathrm{Re}$ for the scalar quaternion part. For a set $A$ of faces define $Z_A(z)=\mathbb E_{\rm Haar}\prod_{f\in A}(1+zg_f)$, with independent link Haar. Face adjacency by shared link has degree at most 20. For $|z|\le 2$ we claim that all $Z_A$ are nonzero and
$$
             |Z_A/Z_{A\setminus\{f\}}-1|\le 1/22 .
$$
Induct on $|A|$. In the expansion of the product, separate the connected component $B$ of the chosen face $f$ whenever $f$ occurs. Its contribution to the ratio beyond 1 is
$$
    z^{|B|}\mathbb E\prod_{e\in B}g_e\,
    Z_{A\setminus N[B]}/Z_{A\setminus\{f\}},
$$
where $N[B]$ includes $B$ and its neighbors. This uses independence on disjoint links. By deleting at most $21|B|$ faces the inductive bound controls the last ratio by $(22/21)^{21|B|}\le e^{|B|}$. There are at most $80^{k-1}$ connected sets of size $k$ containing $f$, by encoding a rooted ordered spanning tree by its contour of length $2(k-1)$ and at most 20 choices per child. The resulting bound is $(e/320)/(1-80e/320)<1/22$. The base case is $Z_\varnothing=1$. The analytic log vanishing at zero is therefore bounded by $|A|\log(22/21)$ throughout the disk, by summing the logs of successive ratios.

Coefficients of degree $k<m$ of the log per site agree on the two tori. To see this, give each face its own indeterminate. A monomial in the log has connected support, since restricting the variables to disconnected components splits the log into a sum. Root its support at a face, compensating by division by the support size. Connected supports of at most $k$ faces lift uniquely after fixing the root in the cover. Each adjacency changes the face base by at most one in each coordinate. Each simple cycle has length at most $k<m$, so it has zero winding. Conversely a connected lifted set of this size has no accidental identifications or extra link coincidences on projection, by the same path and cycle bounds. The local Haar integrals and all multiplicities in the log coefficient thus agree per root of each orientation. This proves cancellation, including repeated powers. Cauchy's coefficient bound on the disk and $2\cdot48m^4+96m^4=192m^4$ total weighted faces now give (4) by summing $\sum_{k\ge m}2^{-k}$.

## 3. The scalar saving and the actual scale

[YangMillsL2NonperturbativeSaving](UnifiedTheory/Audit/YangMillsL2NonperturbativeSaving.lean), theorem `l2_nonperturbative_all_beta_saving`, takes as input `hLTV`, namely $H_{SF}\le(5/12)xM(6x)$ with $M$ the one-spin mean. The normalized conclusion uses
$$
       xM(6x)\le f(x)=\sqrt{x^2+1/16}-1/4.
$$
This yields neither a closed map on actions nor an estimate on $d_j$. There is also a quantitative obstruction even if the scalar bound could be iterated. For the [actual defining family](WILSON_CONTINUUM_BRIDGE.md#2-what-the-local-source-supplies),
$$
 x_0=\beta=\xi\log D+o(\log D),\qquad \xi=11/(3\pi^2),\qquad
 d_*=\xi\log 2=0.2575118\ldots .
$$
The recurrence $x_{j+1}=f(x_j)$ loses strictly less than $1/4$ per doubling. Its time to any fixed positive small threshold is
$$
          J=4\beta+\tfrac12\log\beta+O(1).
$$
Indeed $x-f(x)=1/4-1/(32x)+O(x^{-3})$, so $4x+\tfrac12\log x$ drops by $1+O(x^{-2})$ and the errors sum to $O(1)$ by a uniform positive drop away from zero. Even iterating the sharper equality $x_{j+1}=x_j M(6x_j)$ allows $J=4\beta+o(\beta)$. Under the tilted sphere law $s=6x(1-\cos\psi)$ has density proportional to $e^{-s}\sqrt{s(2-s/(6x))}$ on $[0,12x]$. Dominated convergence gives mean tending to $3/2$, hence limiting drop $1/4$. Each of these permitted scalar trajectories requires
$$
                     2^J/D=D^{0.0300472\ldots+o(1)} .
$$
They exceed the length budget of (1). This is a limitation of the proposed upper bounds and gives no lower bound on the true running stiffness.

In the other direction, a persistent drop $d>d_*$ to the small-coefficient regime within $J\le\beta/d+O(1)$ steps **together with** (3) with fixed constants, applicable on a fixed physical $n=2RD$ with terminal sizes comparable to $n/2^J$, would imply $L_R=o(1)$ by (4). This reasoning requires an actual blocking compatible with the periods, or an estimate replacing the indivisible steps. Under the final record and nonzero spectral support of [rect_floor](WILSON_RECT_PRESSURE.md#recovering-the-full-mass-bound), such convergence along cofinal retained pairs is impossible. The same obstruction applies directly on flexible even clocks $n\asymp D$ under (1) if the bound tends to zero. Indeed the purity inequality forces $u\to0$, and the full coupled-corners estimate at $t=2RD$ gives $L_R\le2[(u/.14315)e^{-.017}]^{t/n}\to0$. Thus a strict saving at every scale plus errors vanishing with terminal size would overshoot the physical requirement. A small **fixed** residual budget at fixed physical radius remains possible.

## 4. An extensive obstruction to a plaquette-only replacement

Here is an exact local elimination valid at all $\beta>0$ on four-tori of even sides at least six. At every all-even vertex integrate its eight incident links. No face meets two centers. The surviving log density is the sum of the untouched plaquette terms, constants and one $\log J_c$ per center. For a center, label the eight directions by $i=\pm1,\ldots,\pm4$. Each unordered pair from different axes gives one two-link exterior path $g_{ij}$ between the corresponding neighbors. Orient it from $i$ to $j$ and set $g_{ji}=g_{ij}^{-1}$. The 24 paths have distinct edge interiors. With the incident links $u_i$ oriented outwards,
$$
          J_c(g)=\int \exp\bigg(\beta\sum_{ij}\mathrm{Re}
                        (u_i g_{ij} u_j^{-1})\bigg)\prod_i du_i ,
$$
where each pair occurs once. Write $A(\beta)=\operatorname{osc}\log J_c$ on this exterior support. Then $A(\beta)>0$ and $A(\beta)\ge c_0\beta$ for all sufficiently large $\beta$, with $c_0>0$ absolute. For positivity, weight exterior Haar by $J_c$ and normalize. Given $u$, the $g$'s are independent with means $M(\beta)u_i^{-1}u_j$, so the expected scalar holonomy of a triangle is $M(\beta)^3>0$, versus zero for exterior Haar. For the large coefficient estimate, $\beta^{-1}\log J_c$ tends at every fixed exterior to the maximum of the displayed sum by continuity, compactness and full support. This maximum is 24 at the identity and strictly smaller if one triangle has nonidentity holonomy. Both choices are realizable by the disjoint paths.

More precisely, for $V$ original sites, the uniform distance of the surviving log density to any constant plus a sum of arbitrary continuous functions on individual surviving elementary plaquettes is at least
$$
                        \frac{V}{16\cdot 82}\,A(\beta).                     \tag{5}
$$
One can average the trial over vertex gauges without increasing this distance. Each resulting plaquette term and each $\log J_c$ is separately gauge invariant. Under product Haar on surviving links, averaging any such term over all except a forest of its supporting edges gives a constant. The conditional average is gauge invariant on the forest, and vertex gauges are transitive there.

Select centers at mutual lattice distance at least six. Greedy selection keeps at least $(V/16)/41$, since in units of two steps a closed ball of radius two has at most $1+8+8+24=41$ centers. Condition product Haar on the union of their exterior supports. Each other center shares edges with at most one selected center, since a shared edge forces distance at most two between even centers. The intersection at displacement $2e_i$ consists of spokes at the midpoint, hence is a forest. An elementary plaquette also meets at most one selected exterior in edges, since each shared edge has an endpoint one step from its center and the plaquette has diameter two. That intersection is a forest because each exterior subdivides every edge of a simple graph into two and has girth six. Thus after conditioning, all terms except the selected $\log J_c$ are constant. These retained terms have disjoint supports and can attain their extrema independently. The oscillation of the conditional residual is at least $(V/16)A(\beta)/41$, proving (5).

This is a concrete obstruction at the star elimination stage. It rules out closing that step by a Wilson action on the surviving elementary plaquettes with a small uniform log-density error. It leaves open richer interactions, a different blocking, cancellations after further integrations and the signed comparison (2). Uniform control of that comparison along the physical family is the missing analytic step.

## 5. Why the improved pinned saving cannot be spent at every doubling

Write $P_L(x)=\beta_{\rm SF}(L,x)$ in the active-face normalization of the [pinned calculation, §§3–5](WILSON_PINNED_SAVING_AUDIT.md). Use its analytic fixed-size expansions $P_L(x)=x-s_L+O_L(1/x)$, with $s_2=39/80$ and $s_4=22668216000491362187/31320670465112555520$. Two different iterations arise.

**Matching the measured response.** Already at the next size,
$$
 P_4(x)-P_2(P_2(x))=2s_2-s_4+O(1/x)=.2512538073\ldots+O(1/x).
$$
Even iterating the sharp-through-constant upper envelope in §3 of that calculation gives the same discrepancy. It exceeds the entire nominal surplus $s_2-d_*=.2299881931\ldots$. To match $P_2(y)=P_4(x)$ requires
$$
                 y=x-(s_4-s_2)+O(1/x).
$$
Indeed $P_2$ is continuous, unbounded and bounded on compact intervals, so a solution exists for large $x$, every solution tends to infinity, and substitution gives the estimate. No uniqueness is needed. Continuing this fixed matching rule to a sufficiently large fixed cutoff takes $J=x/(s_4-s_2)+O(\log x)$ steps. The decrement is bounded below away from zero there, so the reciprocal errors sum harmonically. At the actual initial $x=\beta$ this requires $2^J=D^{1.0900146\ldots+o(1)}$ before even reaching that cutoff. An additive $o(1)$ matching tolerance leaves the exponent unchanged. This rules out this particular matching prescription within the length budget.

**Direct substitution in the periodic pressure.** Here there is a quantitative obstruction even to a logarithmically small additive error. Write $L(n,x)$ for the original periodic loss at coefficient $x$. Put
$$
 E(s,x)=L(2s,x)-L(s,P_2(x)),\qquad
 H_* = \log\frac{(1+.14315)^2}{1+.14315^2},\qquad
 \kappa=d_*/s_2=.5282293473\ldots .
$$
Under the same nonzero support and final-record hypotheses as in §3, using the finite coupled-corners implication,
$$
 \limsup_{s\to\infty}(\log s)\sup_{x>0}E(s,x)
 \ \ge\ \frac{H_*\log 2}{\log(1/(1-\kappa))}
 = .22816087\ldots .                                                       \tag{6}
$$
Here $s$ ranges over integers. In fact the lower bound is forced along comparisons drawn from direct iterates at the actual initial coefficients.

To prove this, the flexible-clock argument of §1 implies that $L(n,\beta)>H_*$ eventually on every sequence of even clocks with $8192\le n=o(D)$, in the retained period-then-mesh sense. Otherwise the exact purity comparison gives $u\le .14315$ on cofinal pairs and at fixed $t=2D$ the exponent $.017t/n$ tends to infinity. This contradicts the positive floor for $L_1$ under the stated hypotheses.

Iterate $x_0=\beta$, $x_{j+1}=P_2(x_j)$ to the first $J$ with $x_J\le\tfrac12\log(641/640)$. Positivity and strict saving from the pinned bound give a bounded number of steps on every compact interval above this endpoint. The expansion gives $J\log2=(\kappa+o(1))\log D$. Choose $0<\alpha<1-\kappa$, $m=\lfloor D^\alpha\rfloor$, $n=2^Jm$. The terminal loss tends to zero by (4), whereas $n=o(D)$. Telescoping gives
$$
 \sum_{j=1}^J E(2^{J-j}m,x_{j-1})\ge H_*-o(1),\qquad
 \sum_{r=0}^{J-1}\frac1{\log m+r\log2}
 \longrightarrow\frac{\log((\alpha+\kappa)/\alpha)}{\log2}.
$$
Bound the first sum by the largest weighted error times the second sum, then let $\alpha$ increase to $1-\kappa$. This proves (6). Thus a uniform comparison with error $o(1/\log s)$ would violate the nontriviality floor. In (2) for this particular Wilson-to-Wilson trial, $E(s,x)$ is exactly $16s^4$ times the integrated signed mean difference. This identifies a required cost of direct substitution without assuming a local representation of that difference. It leaves open a different action or a comparison calibrated at physical size.
