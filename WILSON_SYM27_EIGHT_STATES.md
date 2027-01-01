# Eight low transfer levels on the refining spatial torus

23 December 2026 · Conditional research proof for review · [Center changes](WILSON_SYM27_CENTER_RUNS.md) · [Time integrals](WILSON_SYM27_TIME_BLOCKS.md) · [Potential](WILSON_SYM27_FLAT_POTENTIAL.md) · [Companion result on small bare lattices](../yang_mills_mass_gap/circle/plaquette_gap_20261211/physical/bare/README.md)

## 1. Proposed result and hypotheses

Take the ordinary isotropic four-dimensional periodic $SU(2)$ Wilson model, Wilson coefficient $B$ multiplying $1-\tfrac12\operatorname{Tr}U_p$, with all electric sectors included. On spatial side $n$, divide the one-tick physical transfer by its largest eigenvalue. Denote the negative logarithms of the eigenvalues, counted with multiplicity, by $0=E_0<E_1\le E_2\le\cdots$. In particular $\gamma_B(n)=E_1$.

Use the auxiliary reduction at fixed pin parameter and sufficiently high order, with $k$ steps, terminal coefficient $b=b_k\to\infty$, and
$$
                     n=2^k m,\qquad m\ge m_0\text{ fixed}.
$$
All steps must be in the allowed large-coefficient range. The conclusion is conditional on the analytic arguments of the [fixed spatial cylinder](WILSON_SYM27_FIXED_CYLINDER.md), the [terminal comparison](WILSON_SYM27_BRIDGE_COST.md) and the three notes linked above. They include the proposed marked integration at early scales. These proofs have not been fully checked independently. No bound on a sum of errors proportional to the fine spacetime volume is assumed small without the reduction.

Write
$$
 \begin{split}
 S_n&=\int_0^\pi\sqrt{2v_n(x)}\,dx,\qquad
 v_n(x)=2n\sum_{p\in(2\pi/n)(\mathbb Z/n)^3}
               [h(p+2x e_1/n)-h(p)],\\
 h(p)&=2\operatorname{arsinh}\sqrt{\sum_{\mu=1}^3\sin^2(p_\mu/2)}.
 \end{split}
$$
The proposed conclusion is
$$
 \boxed{\displaystyle
     -\frac{\log(n E_i)}{\sqrt b}=S_n+o(1)\quad(1\le i\le7),
        \qquad\limsup\frac{-\log(n E_8)}{\sqrt b}\le0 .}             \tag{1}
$$
All the errors are uniform in $k$ at that fixed $m$. In particular along $k\to\infty$ the coefficient is the integral with the limiting Fourier potential in (8) of the potential note. Its value is approximately $6.23186228$ by the [companion integral comparison](../yang_mills_mass_gap/circle/plaquette_gap_20261211/physical/transfer/valley.md). The coefficient here multiplies $\sqrt{b_k}$. The length $n$ can be on the leading exponential scale in $B$. This uses the gap of the **original** transfer without any identification of eigenvectors under blocking. Equation (1) counts seven excitations plus the vacuum. It does not, by itself, identify their individual characters.

This proof also proposes a lower bound uniform through arbitrary depth at a sufficiently large **fixed** terminal threshold, since all estimates with a fixed positive tolerance hold for all $b$ above a threshold depending on $m$ and that tolerance. It has no lower bound uniform as $m\to\infty$ at that threshold. It does not prove the infinite-volume or continuum mass gap.

## 2. What is needed from two time circles

For $s=2^k T$ put
$$
 \mathcal R(T)=\frac{Z_B(s,n,n,n)^2}{Z_B(2s,n,n,n)}
                =\frac{z_n(s)^2}{z_n(2s)},\qquad
                 z_n(s)=\sum_i e^{-s E_i}.
$$
We prove the following two limits for $\log T/\sqrt b$ in any fixed compact subinterval of $(0,\infty)$, with $\delta>0$ fixed:
$$
 \begin{array}{ll}
 \mathcal R(T)=8+o(1)&\quad \log T\le(S_n-\delta)\sqrt b,\\
 \mathcal R(T)=1+o(1)&\quad \log T\ge(S_n+\delta)\sqrt b .
 \end{array}                                                         \tag{2}
$$
The factor-of-two change from $T$ to $2T$ can be absorbed by halving $\delta$ in the inputs. The marked comparison, removal of terminal marks and the time truncation of [§2 of the time integrals](WILSON_SYM27_TIME_BLOCKS.md#2-boundaries-and-locality) give
$$
              Z_B(2^k t,n,n,n)=K_k(t)\,Z^{\rm r}(t)e^{o(1)}
                         \qquad(t=T,2T).                              \tag{3}
$$
Here $Z^{\rm r}$ integrates the regular weight of that argument with time range $D_0=\lceil C_0\sqrt b\rceil$, $C_0$ chosen large enough on the compact range. Use the same $D_0$ on both periods. In fact the extra log error from truncation is $O_m(b t e^{-cD_0})$, and the error in the cylinder estimate is $O_m(t(e^{-c b}+e^{-c t}))$. The scalar satisfies $K_k(T)^2=K_k(2T)$ since the switch and all spatial sizes are common. The spatial winding density is retained in $Z^{\rm r}$.

Regard either domain as two lists of $T$ slices. The two $T$ rings close separately, while the $2T$ ring crosses lists at the wraps. Use a prescribed list of matching candidate intervals, one in each list, with lengths $D=\lceil L\sqrt b\rceil$, where $L$ is as in (3) of [the center-run argument](WILSON_SYM27_CENTER_RUNS.md#2-lower-estimates-with-prescribed-endpoints). We can increase it. Success at a candidate requires **all links** based at times within $2\ell$ of its midpoint to have chord at most $b^{-9}$ from identity in both lists. It is tested directly in the given frames. It does not test any other part of the intervals. Use the first success in a fixed order of all candidates, including all offsets used below.

On success exchange the two lists at every base time from that midpoint up to $T-1$, inclusive, and change the closure convention. The map is an involution on successful data, since the success of every strip is invariant under exchanging the two entries at arbitrary times. In particular it also works for **overlapping** candidate strips. It preserves the product Haar measure and the regular cutoff, and the log weight changes by $o(1)$ uniformly. Indeed [§6 of the original switch](WILSON_SYM27_SWITCH.md#6-the-switch-and-its-inverse) compares all anchors beyond $\ell$ by the common-neighborhood tail, also across the unchanged physical wraps. It compares anchors within $\ell$ by clamping into the successful neighborhoods and comparing to identity. Use the [fixed-side version](WILSON_SYM27_BRIDGE_COST.md#5-closing-the-estimate) also for $h_k$. Equivalently perform that comparison before the $o(1)$ time truncation. The only new adjacencies are inside the strip. The full product-measure step for a symmetric flag rule is proved in [Lean](UnifiedTheory/Audit/WilsonMarkedFlow.lean). Neither a factor $T$ nor an integration over an unrecorded change of gauge occurs here.

## 3. Providing the candidates

Take integer spacing $w=D+6D_0+20$ and allow all integer interval starts $l$ with $w\le l\le T-w-D$. Partition these starts by residue modulo $w$. Within one residue the two lists of candidate intervals have exterior gaps longer than $4D_0$, also at their ends. A candidate is qualified if both intervals have guards of width $3\ell$ with all exterior chords $\le u$, including spatial endpoints, and every endpoint angle triple is within $2\xi$ of some center. We may also specify the particular center zero at all endpoints when used below. For one residue, qualification is measurable in the common exterior of all its intervals. Qualification without the zero requirement is invariant under independent center transformations of the exterior gaps.

The density assertion in [§1 of the center-run calculation](WILSON_SYM27_CENTER_RUNS.md#1-two-estimates-on-a-whole-time-ring) implies that with probability $1-o(1)$ at least one residue has at least $cT/w$ qualified candidates, on the two independent rings or the single $2T$ ring. Indeed take a sufficiently small fixed nonseed fraction, say $1/1000$. Remove times within $4\ell$ of the seed-partition boundaries as well, at relative cost $O(\ell/R)$. Every remaining seed time is usable as an endpoint. Each bad time forbids at most a fixed number of paired starts, as it can only be an endpoint in either list. The excluded end zones have length $O(w)=o(T)$. This leaves a positive fraction of all starts and averaging over residues gives the claim. If the whole pair or whole ring is inside the angular tube of center zero of §4, all seed endpoints necessarily have that center when $2\xi+a<\pi$. Thus the assertion with the zero requirement applies on that restriction, up to a set of **unrestricted** probability $o(1)$.

In estimates of failure it suffices to bound, for each residue, the probability of many qualified candidates and no success among them. The union cost is at most $w=O_m(\sqrt b)$ with the fixed choices of constants. Once a success exists we use the full list in the reversible exchange, irrespective of the residue or qualification. This distinction is essential for invertibility.

## 4. Below the transition time

Under the first condition of (2), each $T$ or $2T$ ring has probability $1-o(1)$ of staying for every spatial slice in the tube of one of the eight centers, by the center-run estimate with margin $\delta/2$. Let $A_t$ denote the integral of $w$ restricted to the tube around zero at period $t$. The tubes have equal mass and are disjoint. Thus
$$
                             A_t=(1+o(1))Z^{\rm r}(t)/8.
$$
Choose $\epsilon>0$ smaller than one tenth of the fixed lower bound on $\log T/\sqrt b$. Apply (3) of the center-run argument with this $\epsilon$ and a sufficiently small $\xi$ to the zero-qualified candidates. For either closure convention, conditional on the full exterior of the pair of intervals the probability of simultaneous success is at least $e^{-4\epsilon\sqrt b}$ for large $b$, decreasing the input tolerance first if needed. The two intervals cannot share an interaction since they are well separated. The matching zero signs allow the strip lower bound in both. The common exterior terms beyond $\ell$ in each comparison change by only $o(1)$ in log. This conditional assertion is for the **unrestricted regular measure**. We impose no tube on the conditional interior.

For a fixed residue condition on its common exterior. Multiply the bound on the conditional probability of failure given all other interiors by the failure indicators for the remaining qualified candidates and repeat. The probability of failure on at least $cT/w$ such candidates is at most
$$
                        (1-e^{-4\epsilon\sqrt b})^{\lfloor cT/w\rfloor}.
$$
The union over residues still tends to zero. It follows by §3 that the successful part has relative mass $1-o(1)$ in the product of two zero tubes and also in the single zero tube. These restrictions have probabilities tending to $1/64$ and $1/8$, respectively, so the use of unrestricted error estimates is justified.

The exchange of §2 preserves the property that every spatial slice lies in the zero tube. It is bijective on these successful sets. Thus $A_T^2=(1+o(1)) A_{2T}$, proving the first limit of (2) by (3).

## 5. Above the transition time

The signs of the two independent rings no longer have to be specified. We only need a one-sided exchange from two $T$ rings to a $2T$ ring. To prove a typical successful pair we use exact summation over the finite center group in the exterior gaps.

### 5.1 Conditional weights of changes

For each fixed residue decompose **one** $T$ ring into its interval interiors and exterior gaps. The endpoints of the interiors belong to the adjacent gaps, except for the time links between the two prescribed spatial endpoints, which belong to the interior. Average the integration on each exterior gap over all eight spatial center operations $g_j\in G$. This is an exact insertion of a Haar-preserving permutation average on each gap. Work at fixed untransformed exterior data in the resulting integral. Qualification without a specified center in §3 is independent of these new signs.

By the time cutoff no interaction reads two interiors, or exterior gaps further apart than neighbors. In particular choose $L>4C_0+10$, so each interval is also longer than the range of dependence on both sides combined. Assign all anchors whose dependence can meet an interior to that interval, using the deterministic distance cutoff including the endpoint convention. Each such collection lies in that interval and adjoining end portions of the gaps. The remaining anchors and the wholly exterior restrictions are invariant under all gap transformations. For interval $j$ its integral over interior variables depends on the adjacent signs only through
$$
                           r_j=g_{j+1}-g_j\in G ,
$$
by a common flip of the whole neighborhood and the corresponding change of integration variables. Denote this nonnegative function by $K_j(r_j)$, using cyclic indices. This scalar $K_j$ is local to this section and distinct from the volume normalization of (3). All comparisons are on exteriors having positive summed weight.

For a qualified interval in one of the rings, let $r_j^*$ be the unique difference that makes its two endpoint centers equal. With $p_j(r)=K_j(r)/\sum_a K_j(a)$, for each of the three single-coordinate changes $e_i$ we have
$$
        p_j(r_j^*)\ge e^{-2\epsilon\sqrt b},\qquad
        p_j(r_j^*+e_i)\ge e^{-(S_n+2\epsilon)\sqrt b}.               \tag{4}
$$
If the incoming center has been transformed to zero, the first bound holds even for the joint event of that change and success of the strip on this ring. Use the estimates (3) of the center-run proof, there with tolerance less than $\epsilon/2$. The anchors assigned to the interval but farther than $\ell$ in the gap contribute a common exterior factor up to log error $O_m(b e^{-c\ell})$, by clamping inside their own gap. This factor is unchanged by either gap sign. The sum over eight choices in the denominator costs at most 8 in addition to the upper bound. This proves (4). No positivity or comparison of individual $K_j$ beyond a nonzero sum is needed for an unqualified interval.

After the gap average the exact conditional distribution can now be generated as follows. Take a uniform initial gap sign, independent changes $r_j$ with the indicated laws, and condition on $\sum_j r_j=0$ in $G$. Reconstruct the signs in order. At each interval draw the interior with its normalized conditional weight for the adjacent signs. Indeed the map from cyclic signs to initial sign and changes with total zero is bijective, and the weight factors into the product of $K_j(r_j)$ and a common exterior term. This is true also when certain changes have zero weight. The gap averages justify conditioning at fixed representatives without selecting a gauge quotient or assuming any independence in the original measure. Before imposing the total-zero condition one may let the last interval end at a new copy of the initial gap with its outgoing sign. Only after imposing closure is a periodic field required.

### 5.2 Mixing and a joint successful strip

Fix $0<\epsilon<\delta/16$, with the length, tolerance and angle choices of (4). For every nonconstant character $\chi$ of $G$, $\chi(e_i)=-1$ for some $i$. On a qualified interval the two values $r_j^*,r_j^*+e_i$ have opposite character. Therefore
$$
           \left|\sum_r p_j(r)\chi(r)\right|
                    \le 1-2e^{-(S_n+2\epsilon)\sqrt b}.                \tag{5}
$$
All remaining factors have modulus $\le1$. Fourier inversion on $G$ shows that the sum of independent changes over any stretch with at least
$$
                        N=\lceil e^{(S_n+3\epsilon)\sqrt b}\rceil
$$
qualified intervals has each of its eight probabilities within $(7/8)\exp(-2e^{\epsilon\sqrt b})$ of $1/8$. This holds from any starting sign after a translation of the law. The probability of the closure condition on a ring with this many trials is at least $1/16$ for large $b$.

On two $T$ rings use the same chosen residue and the independent change experiments before closure. Suppose there are at least $cT/w$ jointly qualified candidates. In order, group the qualified positions in batches of $N+1$, ignoring the final remainder. Include intervening unqualified positions when evolving the signs. At the last position of each batch the two incoming centers are both zero with probability at least $1/256$, even conditional on all experiments up to the beginning of that batch, by (5) on each ring. By the strip version of (4) the probability of joint success in the batch is at least
$$
                             2^{-8} e^{-4\epsilon\sqrt b}.
$$
Only the last candidate in the batch is tested for this bound. Since the next batch begins after its end, the conditional failure bounds multiply. Restoring the two closure conditions costs a factor at most $256$. For each residue the resulting failure probability on the indicated exteriors is at most
$$
           256\,(1-2^{-8}e^{-4\epsilon\sqrt b})^{\lfloor cT/(w(N+1))\rfloor}.
$$
This tends to zero even after the union over residues since $\log T\ge(S_n+\delta)\sqrt b$ and $7\epsilon<\delta$. The bound holds after integrating the exterior representatives because the many-qualified condition is invariant under the gap averages. Together with §3 it proves typical success under the original pair of regular rings.

Apply the successful exchange in the forward direction. It gives
$(1-o(1))Z^{\rm r}(T)^2\le e^{o(1)}Z^{\rm r}(2T)$.
The ordinary Wilson transfer has nonnegative spectrum and simple top eigenvalue, so $\mathcal R(T)\ge z_n(2^kT)\ge1$ as in [§7 of the switch proof](WILSON_SYM27_SWITCH.md#7-transfer-back-to-the-actual-wilson-law). This and (3) prove the second limit of (2).

## 6. The number of levels and the exponential rate

Below the transition with a fixed positive margin, the first limit of (2) implies $z_n(s)=8+o(1)$. Indeed
$$
       \log z_n(s)=\tfrac12\big(\log\mathcal R(T)+\log z_n(2s)\big).
$$
For any fixed $J$ all $2^j T$, $0\le j\le J$, are still below the transition with half the margin for large $b$. Iterate $J$ times, using $1\le z_n(2^J s)\le\mathcal R(2^J T)$ for the last term. Let $J$ grow after taking the uniform small-error limit. The same result holds at $2s$. Thus, for $x_i=e^{-sE_i}$,
$$
              \sum_i x_i=8+o(1),\qquad
              \sum_i x_i(1-x_i)=z_n(s)-z_n(2s)=o(1).
$$
Since $|x-\mathbf1_{x>1/2}|\le 2x(1-x)$ on $[0,1]$, exactly eight $x_i$ exceed $1/2$ for large $b$. They tend to one and the sum of the others tends to zero. Above the transition $z_n(s)\le\mathcal R(T)=1+o(1)$, so even $x_1\to0$. Taking integer times near $\exp((S_n\pm 2\delta)\sqrt b)$, with $0<\delta<S_{\min}/4$, bounds all seven $E_i$ on the two sides. Here $n/s=m/T$ and $m$ is fixed. Taking $T$ near $\exp(\delta\sqrt b)$ bounds $E_8$ below on that scale. Since $\delta$ can be arbitrarily small this proves (1).

The proof uses the long circles as a diagnostic of the actual fine transfer. The $2^k$ factor is the elapsed lattice time represented by one terminal step. For all $b$ above a fixed sufficiently large threshold this supplies a positive lower rate on the chosen spatial family in those time units. Under the running estimates the family may refine exponentially in $B$. Nothing in (2) makes the trace small at $T\le m/2$. Extending to arbitrarily large physical spatial volume and identifying the physical continuum length remain necessary.

## 7. Checks on the last deductions

[WilsonEightStates.lean](UnifiedTheory/Audit/WilsonEightStates.lean) contains 16 Lean results on the three-bit group, character inversion and mixing, and the passage from two trace sums to a count of eight. The [axiom checks](scripts/CheckWilsonEightStates.lean) use only `propext`, `Classical.choice` and `Quot.sound` in the union. The [Route E audit](mass_gap_swarm_20261221/route_e_redteam/AUDIT_OPENAI_EIGHT_STATES_SPRINT.md) reports separate checks on the calculation. The analytic estimates and their applicability to the Wilson measure remain outside the formalization.
