# A finite Wilson record that screens the middle cut

Research note · [Thermal increment](WILSON_THERMAL_BOUND.md) · [Two posterior lifts](external/yang_mills/TwoPosteriorWilsonLiftsAndAdjointSlabVariance.txt) · [Neutral comparison](WILSON_NEUTRAL_CLOSURE.md)

**Result for review.** The original periodic four-dimensional $SU(2)$ Wilson measure has a quantitative bound on information that can survive through a slab after a finite observation. Record the adjoint of each link to angular accuracy $c/\sqrt b$ and three corrected winding bits for the whole slab. The remaining information between the complete middle cut and *all* exterior links is exponentially small in slab thickness up to an explicit volume factor. All measurements are under the original law, including on rare configurations. There is no rejection test or auxiliary stationary measure in the observable.

For the logarithmic-time mass-gap criterion [D249](../yang_mills_mass_gap/circle/plaquette_gap_20261211/physical/thermo/loss.md), these records at the three cuts reproduce the information increment with vanishing absolute error in the mesh limit. The local alphabet has $O(b^{3/2})$ values. A separately randomized version in §6 has a total encoding budget of a constant times the number of slab sites. The slab needs $O(\log D)$ ticks if $D$ is the number of ticks per physical unit. The remaining information **between the observed records** is uncontrolled at the required power of the physical volume. The result localizes that difficulty and does not prove the mass gap.

## 1. Finite torus estimate

Use an even side $s$ in every direction, normalized product Haar measure and density proportional to $\exp(-b\sum_p s_p)$ with $s_p=1-\operatorname{Tr}U_p/2$ and $b$ sufficiently large. Use $k\ge2$, $L=8k$, $s\ge64k$ and the closed slab
$$
           B=\mathbb T_s^3\times[-L,L].
$$
It includes the spatial links tangent to its two boundary cuts. Write $X$ for every spatial link at time zero and $E$ for every link outside $B$. Record $R$ as follows.

* Partition $SU(2)/\{\pm1\}$ into Borel cells of angular radius $\rho\le2^{-20}b^{-1/2}$ about chosen representatives. Use the round metric on unit quaternions modulo sign. A maximal separated net and Voronoi cells give $O(\rho^{-3})$ cells. Record the cell of each link in $B$.
* Add the three bits defined in §2 from these cells and the signs of the links. They are well-defined even on the exceptional configurations of the proof.

With total variation equal to the supremum over events, put
$$
 \varepsilon=C s^3 k\left[e^{-bk/8}+
                      (40^2\sqrt{72 b}\,\rho)^k\right] .
$$
Here and below $C$ is absolute and can be enlarged. Then
$$
 \boxed{\displaystyle
 \mathbb E_R\big\|\mathcal L(X,E\mid R)
       -\mathcal L(X\mid R)\otimes\mathcal L(E\mid R)\big\|_{\rm TV}
           \le\varepsilon,\qquad
 I(X;E\mid R)\le 48 b s^3\varepsilon =: e_L .
 }                                                                  \tag{1}
$$
The second base in $\varepsilon$ is less than $1/64$. The mutual information estimate covers the full continuous cut and the complete exterior. The bound averages over true records and allows exceptions at individual conditioning values. In particular the probability of records with conditional relative entropy above $v>0$ is at most $e_L/v$.

The recorded cells refer to a choice of coordinates on the group. For disjoint slabs one can equivalently take independent Haar vertex gauges on each slab orbit and then perform the measurements. Gauge invariance of the original measure makes the joint record law identical. A fixed cell partition by itself need not respect arbitrary site rotations.

## 2. Correcting the winding bits

Use additive sign cochains over $\mathbb F_2$ with coboundary $d$. Write $a_e$ for a chosen unit quaternion at the center of a recorded cell. Choose an assignment of signs to the $a_e$ minimizing $\sum_{p\subset B}s_p$ on the slab, with ties broken in a fixed order. Write the chosen representative as $W_e$. This is a finite function of the cell labels alone. It need not be cheap to compute. Write
$$
             U_e=(-1)^{\sigma_e}z_e,\qquad
              \operatorname{dist}(z_e,W_e)\le\rho .
$$
The sign is unique since $\rho<\pi/2$. For the reference and actual plaquette traces the product rule for differences of unit quaternions gives
$$
    \left|\operatorname{Re}U_p-(-1)^{(d\sigma)_p}\operatorname{Re} W_p\right|
        \le 4\rho ,
 \qquad \operatorname{Re}U=\operatorname{Tr}U/2.                    \tag{2}
$$

In the slab join faces if they share an edge or belong to a common elementary three-cube. The degree is at most 40. Each component of the support of any exact two-cochain is closed, since a three-cube has an even number of marked faces and all of them are joined.

For a component of fewer than $k$ faces meeting a spatial face at time zero, lift to a small rectangular box with one cell of margin. It is interior in time and does not wrap in space. Indeed an adjacency changes each base coordinate by at most one. Following a spanning tree and allowing for face widths gives a box of side at most $2k+4$. The relative group $H^2(\mathrm{box},\partial\mathrm{box};\mathbb F_2)$ vanishes, so the component has a one-cochain primitive supported in that box, zero on its boundary. Extend it by zero. Use a deterministic choice for each individual component in its own padded bounding box.

Let $D_\sigma$ be the support of $d\sigma$. If any component meeting a middle spatial face has size at least $k$, assign the three bits zero. Otherwise add the primitives of all components meeting those faces to form $h_\sigma$. Then $(\sigma+h_\sigma)|_0$ is closed on the spatial cut. Define $H(\sigma)$ to be its three periods in $H^1(\mathbb T_s^3;\mathbb F_2)$. These are the additional bits in $R$. In particular $H$ is unchanged by adding a vertex sign gauge. A large number of small components is allowed. The [known obstruction to a bound on their total size](external/yang_mills/PerimeterThresholdForTheMinimumActionCenterLift.txt) does not require them to form one large component.

### A deterministic bound on the union of defects

Call a configuration good when for every connected set $S$ of slab faces with $|S|\ge k$,
$$
                    \sum_{p\in S}s_p(U)\le |S|/4 .                \tag{3}
$$
For two good configurations $U,V$ with identical cell labels, write $\sigma,\sigma'$ relative to the same $W$. **Every component of $D_\sigma\cup D_{\sigma'}$ has size below $k$.**

First consider a union $T$ of components of $D_\sigma$ that is an absolute coboundary in $B$. Flipping $W$ by a primitive of $T$ is allowed in its minimization, including at its time boundaries. Thus $\sum_T\operatorname{Re}W_p\ge0$. By (2),
$$
                 \sum_T s_p(U)\ge(1-4\rho)|T|.                    \tag{4}
$$
A closed component of nonzero class in $H^2(B;\mathbb F_2)$ has at least $s$ faces. Indeed $B$ retracts onto a spatial torus, and it must pair oddly with all $s$ disjoint parallel translates of some coordinate two-torus. The union of *all* nonzero-class components is exact, since $d\sigma$ is exact. If nonempty, (3) on each such component contradicts (4) for their union. Now (4) applies to each individual component, which therefore has size below $k$. The same holds for $V$. On a component $C$ of the union, summing (4) separately for the two contributing families gives
$$
        \sum_C [s_p(U)+s_p(V)]\ge (1-4\rho)|C|.
$$
For $|C|\ge k$ this contradicts (3) on $C$ for both copies.

### Probability of failure

For any prescribed set of $j$ faces the event $\sum_S s_p>j/4$ costs at most
$$
                 \exp[-bj/4+Cj\log(2+b)] .
$$
To recall the [cell reflection proof](WILSON_NEUTRAL_REDUCTION.md#2-a-spacetime-estimate-for-the-whole-error), extract $e^{-bj/4}$ and erase the $j$ prices. Split each price equally among the four incident four-cells. Reflection in opposite planes of lattice sites and Cauchy–Schwarz bound the erased partition function by the geometric mean over cells of their reflected repetitions. For the finite chessboard bound, divide each cell type by its fully repeated partition to power $1/s^4$, with orientation relative to the alternating reflections. Among maximizing arrangements choose one with the fewest unlike adjacent pairs. A reflection at a boundary with an unlike pair produces two maximizing arrangements with strictly smaller average count, hence a constant arrangement maximizes. Even side ensures the alternating pattern closes. Only $4j$ cells at most have an erasure. Their repeated partitions are at most one. The ordinary partition is at least $(2+b)^{-C s^4}$ by restricting links to identity caps of radius $(2+b)^{-1/2}$. This proves the stated probability estimate.

There are at most $6s^3(2L+1)$ roots and at most $40^{2j}$ choices of a connected $j$-set per root, by traversal of a spanning tree. Summing for $j\ge k$ gives $\mathbb P(\text{failure})\le C s^3 k e^{-bk/8}$ at sufficiently large $b$.

## 3. Swapping continuous residuals

Draw $R$ with its original law, then draw two independent **whole** configurations $U,V$ given that record. Each marginal is exactly Wilson. Write $V_e=(-1)^{\sigma'_e}z'_e$ relative to the same $W$, let $\xi=\sigma+\sigma'$ and let $D$ here denote the support of $d\xi$. Slab faces in $D$ are called disagreeing. The other slab faces are agreeing. Conditional on the common record, the joint density is the product of the two ordinary Boltzmann densities, restricted to that record and normalized.

For a slab face $p$ put $w_p=\exp(b[\operatorname{Re}U_p+\operatorname{Re}V_p])$, omitting the common constant. Mark each disagreeing face open. On an agreeing face split $w_p$ into a closed weight and an open weight.
$$
         w_p^{\rm closed}=\min_{S\subset\partial p} w_p(S),
              \qquad w_p^{\rm open}=w_p-w_p^{\rm closed},
$$
where $w_p(S)$ interchanges $z_e,z'_e$ on the chosen subset of edges, retaining the signs. Sample these marks independently given the paths with probabilities proportional to the two weights. The closed weight is invariant under *any* subset of residual swaps. This construction uses the actual four-link plaquette interaction.

For an agreeing face the two sign products coincide. Apart from that common sign, its half-trace is a real multilinear form of four quaternions of norm at most one on unit inputs. Inversion is linear conjugation on unit quaternions. Expand about $z_e$ with increments $z'_e-z_e$ of norms at most $2\rho$. In the difference between the direct sum of traces and the sum after partial exchange, all constant and linear terms cancel. Only monomials involving both subsets remain. Thus
$$
   |\log w_p-\log w_p(S)|
       \le b\sum_{j=2}^4\binom4j(2\rho)^j\le72 b\rho^2 .
$$
Consequently each agreeing face is open with probability at most $72b\rho^2$. This quadratic estimate is why one can use cells of radius proportional to $1/\sqrt b$.

If the two paths are good, a connected set of $k$ faces cannot have as many as $k/2$ disagreeing faces. On each such face (2) yields $s_p(U)+s_p(V)\ge2-8\rho$, whereas (3) bounds the total on the set by $k/2$. Therefore a prescribed connected $k$-set on the two good paths is all open with conditional probability at most $(72b\rho^2)^{k/2}$. A larger open component contains a connected set of exactly $k$ faces. Counting sets as in §2 proves
$$
 \mathbb P(\text{either path fails (3) or some open component has size}\ge k)
             \le \varepsilon .                                      \tag{5}
$$
No independence of the two path actions after averaging over the records is used.

### An exchange that leaves the record unchanged

Off the event in (5), select every open component containing a face incident to a middle spatial link. Select its entire edge set, and add all remaining middle spatial links to the selected edges. All selected faces and edges are strictly interior in time. Since faces sharing an edge were joined, no unselected open face has an edge in the selected set.

1. Interchange $z_e,z'_e$ on the selected edges. Let $D^\circ$ be the disagreeing faces in the selected open components. They form a union of whole components of $D$, because every face of $D$ was open. For each of those components take a primitive in its own padded box, as in §2, and sum to $h$. These boxes remain interior since each selected open component has size below $k$ and reaches the middle. Add $h$ to **both** sign cochains.
2. At the middle cut the residual relative sign $\xi+h$ is closed. Its periods vanish by the verification below. Choose a vertex function on that cut with coboundary $(\xi+h)|_0$, extend it by zero on other time layers, and add its coboundary to both paths. Choose the same deterministic solution whenever the input is the same.

This exchanges the two middle raw fields exactly. Indeed the first path now has the second path's residuals there, and its sign equals $\sigma+\xi=\sigma'$. Both exteriors are fixed.

To check the periods, partition $D_\sigma\cup D_{\sigma'}$ into its small components $C$ from §2. Every component used to define $h$ is contained in one such $C$, as are the components used in $h_\sigma,h_{\sigma'}$. The indicator of $D^\circ$ agrees with $d\xi$ on all middle spatial faces. Hence $(h+h_\sigma+h_{\sigma'})|_0$ is closed **separately** for the summands belonging to each $C$. Indeed on each middle face all contributions to these three coboundaries belong to a single $C$, or all vanish. For a given $C$ those primitives lie in a common small padded box in space, by taking the coordinate bounding boxes in the same local lift. A closed spatial one-cochain with such support has zero periods, by using the three coordinate loops away from the box. The periods of $(\xi+h)|_0$ therefore equal $H(\sigma)+H(\sigma')=0$.

The new $D_{\sigma+h}$ and $D_{\sigma'+h}$ are subsets of the original union since $D^\circ$ is. Thus their components are still small. Applying the same argument to $h+h_\sigma+h_{\sigma+h}$ shows that the periods defining $H(\sigma+h)$ agree with $H(\sigma)$, and likewise for the other path. The final vertex gauge leaves the periods fixed. This checks that both paths retain their record, including all three bits.

The marked joint density is preserved. On selected open faces the two full trace values exchange, because on each such face the two sign products are interchanged as well. On unselected open faces both values stay fixed. The closed weights are invariant under the partial swaps, and $dh=0$ there. Exterior prices are unchanged. At fixed cells, signs and open pattern the map preserves the underlying Haar measure by permutations and sign multiplications. It is injective since the open pattern and $\xi$ are unchanged, hence so are the selected edges, the primitives and the last vertex gauge. The inverse uses the same choices. The image need not pass the two tests (3).

## 4. Relative entropy on the rare records

For fixed $R$ compare any event in $(X(U),E(U))$ with the same event in $(X(V),E(U))$. The exchange injects the first event restricted to successful paths and marks into the second event without restrictions, at the same weight. The excess probability is bounded by the conditional probability of (5). Apply this to all events and average over $R$. The two copies are independent given $R$ before the marks are drawn, so this proves the total variation part of (1).

Small total variation alone would not suffice for relative entropy on continuous variables. There are at most $6s^3$ plaquettes crossing between the links of $B$ and its exterior, the temporal plaquettes at the two ends. Given all links in $B$, the conditional exterior density relative to the measure from its purely exterior prices is proportional to the product of these crossing factors in $[e^{-12 b s^3},1]$. Normalizing gives ratios between any two such conditional densities in $[e^{-24 b s^3},e^{24 b s^3}]$. Conditioning on $R$, or on $R,X$, mixes these densities, since $R$ is entirely a function of the slab. Thus the joint law of $X,E$ given $R$ has log density ratio against the conditional product bounded in absolute value by $24 b s^3$. For two such laws $P,Q$, the sum of the two relative entropies is $\int\log(dP/dQ)\,d(P-Q)$, bounded by $48 b s^3\|P-Q\|_{\rm TV}$. This proves (1).

For example, take $m$ mutually disjoint slabs, their records $R_i$, middle cuts $X_i$ and any $Y$ supported outside all the slabs. The relative entropy of the conditional law of the $m$ cuts against a product of separate predictors obeys
$$
 \mathbb E_{Y,R}\,D_{\rm KL}\!\left(
  \mathcal L((X_i)_i\mid Y,(R_i)_i)
    \ \Big\|\ \bigotimes_i \mathcal L(X_i\mid R_i)\right)
    = \sum_i I(X_i;Y,(R_j)_{j\ne i},X_{<i}\mid R_i)\le m e_L .
$$
This uses the chain rule and the fact that the other observations are exterior to slab $i$. It gives a product approximation after observing the records. The records themselves may still be highly correlated.

## 5. The information loss at three cuts

Write $X=X_0$, $Y=X_r$, $C=X_t$ with $t=r+u$ and $r,u>2L$, $s-t\ge r$. Use the **symmetric** slabs of width $2L$ centered at the three cuts. Call the corresponding records $A,B',R$ and write $A_*,B_*,R_*$ for the full slabs. The two conditional informations and the displacement price are
$$
   J(r,u)=I(X;Y\mid C),\qquad \widehat J=I(A;B'\mid R),\qquad
                   \tau=LJ(r-2L,1).
$$
Then
$$
       \boxed{\displaystyle
       J(r,u)-2\tau-3e_L\le\widehat J\le J(r,u)+3\tau+e_L .}           \tag{6}
$$
The calculation adapts the [three-cut sandwich](WILSON_THERMAL_BOUND.md#5-proof-of-the-sandwich) to (1). In a periodic Wilson chain, conditional on two full cuts the two arcs are independent. By [D251–252](../yang_mills_mass_gap/circle/plaquette_gap_20261211/physical/thermo/loss.md#1-exact-formulas-on-the-actual-ring), $J(v,1)$ decreases in $v$, $J(v,L)\le LJ(v,1)$ and adding an outer cut on the other arc can only reduce such an increment. To see the last property, first adjoin the extra outer cut to the distant variable. The extra variable is conditionally independent of the nearer reading given the original endpoints. Now discard the information between the extra outer cut and the nearer reading.

For two records $U,V$ the chain rule gives
$$
 \begin{aligned}
 I(U;V\mid R)-I(U;V\mid C)
     ={}& I(U;R\mid V,C)-I(U;R\mid C)\\
        &+I(U;C\mid R)-I(U;C\mid V,R).
 \end{aligned}                                                       \tag{7}
$$

* For the upper bound enlarge $A,B'$ to their full slabs. The nearest two separating cuts give $I(A_*;B_*\mid C)=J(r-2L,u+L)\le J(r,u)+2\tau$. The inequality follows either from D251 or by enlarging first on the $X$ side and then on the $Y$ side, paying $L$ one-tick increments each. More explicitly if $d_i=H_i-H_{i+1}$ for the expected log kernels of D251, the difference is the sum of $2L$ decrements starting at $r-2L$ less two sums of $L$ starting at $t-L$ and $s-u-L$. Each difference is at most $d_{r-2L}-d_{s-1}=J(r-2L,1)$.
* In (7) the first positive term is bounded by $I(A_*;R_*\mid B_*,C)$. The part of $R_*$ before $C$ is on the independent arc. For the other part use the nearest cuts at $t+L,-L$ with the outer cuts at $t,r-L$. This costs at most $J(s-t-2L,L)\le\tau$. The other positive term is at most $e_L$ from (1).
* For the lower bound use $U=X,V=Y$ in (7). The first negative term has magnitude at most $J(t-L,L)+J(s-t-L,L)\le2\tau$, by revealing first the half of $R_*$ before $C$ and then the half after. The last negative term costs at most $I(C;X,Y\mid R)\le e_L$. Finally
$$
 I(X;Y\mid R)\le\widehat J+
       I(X;Y\mid A,R)+I(A;Y\mid B',R)\le\widehat J+2e_L.
$$
Indeed enlarge the left side of the information first by $A$ and then the right side for the $A$ term by $B'$. Each extra term is bounded by adjoining $R$ to the exterior in (1). This proves (6).

For [the bounded likelihood test](WILSON_THERMAL_EXTENSION.md), write $i(U;V\mid C)$ for the pointwise log of the conditional joint density divided by the product of its conditional marginals, evaluated on the observed trajectory. The corresponding random logs satisfy
$$
 \mathbb E|i(X;Y\mid C)-i(A;B'\mid R)|\le T+4\sqrt T,
                   \qquad T=7\tau+7e_L.                             \tag{8}
$$
To see this, use the pointwise form of (7) and two chain-rule enlargements. In the difference on the left, the four logs occurring with positive sign have arguments
$$
  (X;R\mid C),\quad (X;C\mid Y,R),\quad
  (X;Y\mid A,R),\quad (A;Y\mid B',R).
$$
Their mean sum is at most $2\tau+3e_L$ by the lower-bound argument. The four subtractions have arguments
$$
  (X;R\mid Y,C),\quad (X;C\mid R),\quad
  (A;Y\mid X,R),\quad (A;B'\mid Y,R).
$$
By (6) their mean sum is at most $5\tau+4e_L$. For an individual log density ratio of mean $d$, its negative part has expectation at most the total variation distance and hence at most $\sqrt{d/2}$. Sum and apply Cauchy–Schwarz over the eight terms. In particular the expected capped score at normalization $P^3$ changes by at most $\sqrt{(T+4\sqrt T)/P^3}$.

### Ordered limits and the remaining step

Take $s=PD\in4\mathbb N$, with $D$ ticks per physical unit, $r=D\lceil a\log P\rceil$, $u=D$ and $b/\log D\to11/(3\pi^2)$ at fixed large $P$. Here $D$ again denotes the mesh parameter. Take $\rho=2^{-20}/\sqrt b$, $k=\lceil K\log s\rceil$. For any fixed $A_0>0$ a sufficiently large fixed $K$ gives $e_L=O(s^{-A_0})$. For example $K\log64>A_0+7$ suffices. The alphabet costs $O(\log b)$ bits per slab link in a fixed-length encoding. If the three winding bits are dropped on each slab the mean comparison (6) acquires an additive error at most $9\log2$ by the chain rule.

Only for moving the cuts do we use the reference pressure input of D249. The [one-tick estimate](WILSON_THERMAL_BOUND.md#6-consequence-for-the-weak-coupling-test) gives $\tau=O_P(L/D)$, since the trace at half the shorter distance stays bounded in logarithm at fixed $P$. Thus (6) and (8) give zero difference in the mesh limit at every fixed large physical side, retaining the winding bits. The direct transmission through the unresolved continuous positions inside the cells and through the hidden signs has a power bound of any prescribed order in the **fine side**. This estimate does not bound the information carried by the retained cells. They are numerous and may cooperate over an entire physical box. The open estimate is still a bound $\widehat J\le P^{3-\delta+o(1)}$ for some $\delta>0$ in the upper mesh limit, or the corresponding sufficient bound on the capped likelihood. Thus no physical-volume saving on the full increment or unconditional continuum spectral exclusion follows.

## 6. A constant bit budget per slab site from the kinetic action

Here is a refinement for $s\ge\log(2+b)$, still at the same $\rho=2^{-20}/\sqrt b$. There is a privately randomized record on the slab with at most
$$
                          \exp(C s^3 L)                            \tag{9}
$$
values and with $I(X;E\mid\text{record})\le e_L+e^{-c s^3 L}$. In particular the cost in bits per spacetime site in the slab is bounded by a constant independent of $b$. This is a total alphabet bound, with no assertion that each individual link can be read independently using a fixed alphabet. Equations (6) and (8) apply with the enlarged error.

### Tree gauges preserving the sign exchange

Choose a spanning tree of the slab consisting of all temporal links and a spatial spanning tree on its first cut. Take an independent Haar gauge at the root and independent fair signs on the tree edges. Propagate the gauges along the tree so the transformed link on each tree edge is its prescribed sign times the identity. Specifically, for a positive edge $xy$ with $g_x$ already known put $g_y=U_{xy}^{-1}g_x\epsilon_{xy}$ and use the inverse rule when traversing the other way. Take $g=1$ outside the slab. Measure the same $R$ as in §2 on the transformed field $V_{xy}=g_x^{-1}U_{xy}g_y$, choosing a net containing the identity. The record uses only the original slab and private randomization.

In these variables the prior consists of product Haar on the vertex gauges and on nontree links of $V$, with independent fair signs on tree links. Indeed at fixed tree signs the change of variables from the root gauge and the original tree links to all the gauges is Haar preserving by successive multiplication. All other links use fixed left and right rotations conditional on these gauges. The action is unchanged. In the Wilson law the gauges are therefore independent of $V$ and one another. The tree signs are weighted by the Wilson action along with the other variables.

The proof of (1) applies to $V$ directly. The action event (3) has exactly the original probability. The residuals on tree links are fixed, and every sign update preserves their counting measure. The assignment minimizing the reference action still allows arbitrary link signs. In returning to $U$, the middle cut uses only gauges at time zero and the exterior uses only boundary gauges, both independent of $V,R$. Thus these are separate randomizations and cannot increase conditional information. The arguments in §5 work with this channel since independent private draws can be adjoined to the full slabs without changing their mutual information or their separation by cuts.

### A high-cost event is exponentially unlikely

Let $Z(b)$ denote the ordinary periodic partition function in the stated normalization. A direct kinetic estimate gives
$$
             \log[Z(b/2)/Z(b)]\le C(s^4+s^3\log(2+b)) .            \tag{10}
$$
For the lower bound on $Z(b)$ take an ordinary spanning tree gauge on the whole torus, setting tree links to the identity exactly. The $3s^4+1$ remaining Haar links each have a cap of radius $b^{-1/2}$ and probability at least $c b^{-3/2}$. On their product every plaquette price times $b$ is bounded. This gives $Z(b)\ge e^{-Cs^4} b^{-3(3s^4+1)/2}$. For the upper bound on $Z(b/2)$ put all temporal links except the closing ones to identity by a forest gauge. Keep only the temporal plaquettes between successive nonclosing layers. Their integral is
$$
   \left(\int_{SU(2)} e^{-(b/2)(1-\operatorname{Re}U)}\,dU\right)^{3s^3(s-1)}
           \le (C b^{-3/2})^{3s^3(s-1)} .
$$
Each history integrates from its free end by Haar invariance. For the scalar bound integrate $2\sin^2(\theta)/\pi$ against the exponential and use $1-\cos\theta\ge2\theta^2/\pi^2$ on $[0,\pi]$. This proves (10).

For any set $S$ of faces, the cell reflection argument of §2 applied to halved prices on $S$ yields
$$
          \mathbb E\exp\left(\frac b2\sum_{p\in S}s_p\right)
            \le [Z(b/2)/Z(b)]^{4|S|/s^4}\le e^{C|S|}.               \tag{11}
$$
Indeed every repeated affected cell has all prices at least half the original ones. The last inequality uses $s\ge\log(2+b)$. This moment bound will allow one label for the entire high-cost tail.

### Encoding by successive plaquettes

Use coordinates $x,y,z\in\{0,\ldots,s-1\}$ on space. On the first spatial cut the tree contains all nonwrapping $x$ edges, all nonwrapping $y$ edges at $x=0$, and all nonwrapping $z$ edges at $x=y=0$. Their count is $s^3-1$ and these edges reach every vertex. The temporal edges of the slab complete the tree. Its cells are known. Encode directly the remaining wrap edges in these lists, $s^2+s+1$ of them. Now proceed in this order.

1. At $x=0$ advance the $z$ edges in $y$ using the $yz$ faces. The two $y$ edges and the preceding $z$ edge are known.
2. Advance the $y,z$ edges in $x$ using the $xy,xz$ faces. All $x$ edges are already known.
3. Advance every spatial edge in time using the corresponding temporal plaquette. The temporal adjoints equal the identity.

Each newly encoded edge has its own face $p$ with three known labels. In the projective group let $a$ be the missing edge predicted by setting the face product of the chosen representatives to the identity. For the new cell center $c$ the quotient angular distance obeys
$$
       d(a,c)\le4\rho+\arccos|\operatorname{Re}U_p|,
       \qquad d(a,c)^2/\rho^2\le C(1+b s_p(U)).
$$
This uses the bi-invariant metric and $1-|\operatorname{Re}U_p|\le s_p(U)$. Assign the next cell code probability proportional to $\exp[-d(a,c)^2/\rho^2]$. Its normalizer is uniformly bounded above since a $\rho$-separated net has at most $C(j+2)^3$ elements within $(j+1)\rho$ of any point, by disjoint half-radius balls. Use uniform code probabilities on the direct wrap labels and on the three extra bits. The product defines a reference probability $Q$ on all syntactically allowed records. For some absolute $C_1$,
$$
    -\log Q(R)\le C_1\left(s^3 L+s^2\log(2+b)+ b\sum_{p\in S}s_p\right)
$$
where the prediction faces $S$ are distinct and $|S|\le C s^3 L$. This is an encoding bound, with no assumption that the Wilson conditionals equal these code probabilities. By (11) and $s\ge\log(2+b)$ the event $-\log Q(R)>C_2 s^3 L$ has probability at most $e^{-c s^3 L}$ for a sufficiently large fixed $C_2$.

Retain the records of code cost at most $C_2 s^3 L$ and map all other records to one extra symbol. Call the result $R'$. Counting under $Q$ gives (9). The information lost on the high-cost event satisfies
$$
 I(X;E\mid R')\le I(X;E\mid R)+H(R\mid R')
             \le e_L+e^{-c' s^3 L}.
$$
Indeed conditional entropy is zero off the extra symbol, and at that symbol it is at most $O(s^3 L\log(2+b))$ by the original alphabet size. The bit budget is still $O(s^3 L)$. At $s=PD$ this does not give a bound of order $P^{3-\delta}$ on the information carried between records.

### Why a bound on the total size cannot suffice

The order of this bit budget is necessary to reproduce these records even with the complete exterior available. For the particular compressed observation $R'$,
$$
                H(R'\mid E)\ge
       \frac{312}{19}(\log2)\,s^3 L-e^{-c s^3 L}.                   \tag{12}
$$
This is a statement about the actual Wilson marginal of the chosen record. It makes no assertion about all possible observations.

In the tree variables take the $6s^3 L$ spatial links after the initial cut. None is on the tree. Join two if they belong to a common plaquette. Each link has at most $6\cdot3=18$ neighbors, so a greedy independent set has size at least $6s^3 L/19$. Condition on all remaining transformed links and all vertex gauges. This includes the raw exterior. The selected links are then conditionally independent since no action term contains two. Each has density relative to Haar proportional to $\exp(b A\cdot z)$ for $z\in S^3$, with $|A|\le6$ by its six incident faces.

The maximum of this normalized density is at most $8e^3 b^{3/2}$. Indeed on the cap of radius $b^{-1/2}$ about a maximizer the exponent loses at most three, and the cap has Haar mass at least $b^{-3/2}/8$ from the radial formula in §6. The preimage of a projective cell lies in two caps of radius $\rho$ and has mass at most $4\rho^3/(3\pi)\le\rho^3$. Thus every conditional cell probability is at most $8e^3 2^{-60}<2^{-52}$. The uncompressed record reads all those cells. Add the conditional entropies and use that conditioning on the full remaining links and gauges can only decrease entropy. Finally $H(R'\mid E)\ge H(R\mid E)-H(R\mid R')$, proving (12).

The extensive entropy in (12) is present **even after revealing the exterior**. It gives no lower bound on information transmitted between distant slabs. It does prevent a physical-volume saving by replacing the information in §5 with the total entropy of a single such record.

## 7. Finite verification

Run `python3 -B scripts/wilson_increment_dynamics.py` to reproduce the [record](data/wilson_increment_dynamics.json). Add `--write` to regenerate it. The [script](scripts/wilson_increment_dynamics.py) checks 2,304 partial exchanges of rational unit quaternions, 12,288 pairs of sign assignments and open patterns on a small bank of adjacent and separated face stars, all eight winding classes, 6,675 extreme rays of the decreasing decrement inequalities, and 32,862 predicted edges with their distinct encoding faces on nine slabs. The discrete examples test the exchange and orientation rules. They do not verify the analytic estimates or the full Wilson scaling limit.
