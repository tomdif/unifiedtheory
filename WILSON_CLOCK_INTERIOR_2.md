# Polynomial growth of the clock ratio and the physical mass

31 December 2026, New York · Analytic implication for review · [Five partitions](WILSON_FIVE_PARTITION_FOLLOWUP.md) · [Separated products](WILSON_SHIFT_INFRARED.md) · [Moving compact groups](WILSON_RAY_STAGGER.md)

## 1. A weaker upper test at logarithmic time

Keep the actual coefficient, spatial side $P$, mesh $1/D$, all sectors and ordered extraction of [the staggered argument, §§1–2](WILSON_RAY_STAGGER.md#1-statement). Retain its smeared primary word, repeated-letter, reflection, chamber and selected spectral hypotheses. Write $Q$ for **one physical unit** of transfer in Perron units, $Q_{ii}=e^{-E_i}$ on its positive spectrum, $z(u)=\operatorname{Tr}Q^u$, $Z=z(P)$. Let $m$ be the lower edge of strictly positive energy in the selected theory. Take integral clocks $s\sim\alpha\log P$, $\alpha>0$, with $sD$ even. Define
$$
 h=1-\frac{z(s+1)}{\sqrt{z(s)z(s+2)}},\qquad
 f=\frac{Z}{\sqrt{z(s)z(2P-s)}}.
$$
All scalar transfer factors cancel. Thus the five ordinary Wilson integrals give exactly these ratios.

**Claim.** On common cofinal witnesses suppose for some fixed $A,C\ge0$
$$
               z(P/2)\le P^C,\qquad h/f^2\le P^A .                  \tag{1}
$$
Then
$$
                              m\ge 3/\alpha.                         \tag{2}
$$
Polynomial prefactors or $o(1)$ corrections in the exponents can be absorbed by increasing $A,C$. Here $P$ runs through arbitrarily large retained periods and the bounds hold on arbitrarily late retained meshes at each such $P$. One may replace the first hypothesis by the raw ratio $\mathcal Z(P/2)^2/\mathcal Z(P)\le P^C$ since $z(P)\le z(P/2)$. An upper bound on $z(P/4)$ works by monotonicity. The argument also works with any fixed earlier fraction of $P$ strictly between zero and one by changing the source cutoff below.

The second bound permits polynomial **growth** at the shorter clock. By comparison, the direct three-reading implication uses exponential decay in $s$ but does not require a polynomial half-clock bound. A polynomial upper bound on $z(s)$ implies both bounds by monotonicity and $z(2P-s)\le Z$. The reverse implication fails even for positive finite transfers, as in §6.

The proof addresses the selected physical spectrum using the geometric inputs just specified. It is not a formal derivation of the unselected hypothesis in [the phase-transfer replay](WILSON_PHASE_TRANSFER.md). Neither estimate in (1) follows here for the actual refining family.

## 2. What a polynomial ratio permits

For the contradiction take a sequence of successful boxes on the ordered tails, imposing the first successively many of the countably many fixed-delay estimates used below. Each such estimate must be valid on the full ordered tails before making this choice. This use of sequences only tests already uniform estimates or convergent fixed patterns. Set
$$
 c_P=\tfrac12\log(z(s)/z(s+2))\ge0,\qquad \xi_P=P^{-1}.
$$
For every fixed $B>0$, the number of levels $E_i\le B$ outside $|E_i-c_P|\le\xi_P$ satisfies
$$
 N_{\rm out}(B)\le P^{A+2C+2+\alpha B+o(1)}.                       \tag{3}
$$
Indeed
$$
 \sum_i e^{-sE_i}(1-e^{c_P-E_i})^2
      =2hz(s)=2(h/f^2)Z^2/z(2P-s)\le 2P^{A+2C}.
$$
Each counted level costs at least $e^{-sB}(1-e^{-\xi_P})^2$. There is **no count bound** here inside the moving interval.

Put $p_j=e^{-PE_j}/Z$. For fixed $L>2C+2$, retain the initial states
$$
 J=\{j:E_j\le L\log P/P\}.
$$
Then $|J|\le P^{L+C}$ and $p(J^c)\le P^{C-L/2}$. The first bound follows by summing $e^{-PE_j}$, the second by using $z(P/2)$. More generally the same discarded sum with weight $e^{-(P-u)E_j}/Z$ for any fixed $u$ is at most $P^{C-L/2+o(1)}$.

Suppose $m<a_0<a_1<a_2<3/\alpha$. Choose a sufficiently large **fixed** power of two $k$ such that, for $B=ka_2$ and $b=ka_1$,
$$
             A+3C+L+2+\alpha B<3(k-1).                              \tag{4}
$$
Thus $|J|N_{\rm out}(B)=o(P^{3(k-1)})$. We use this saving twice, on the terminal state of a product of $k$ slots and on the state just before its innermost slot.

## 3. Two independent physical delays

Choose the compact smeared combination $G$ of [the many-insertion proof, §3](WILSON_SHIFT_INFRARED.md#3-a-large-trace-at-a-fixed-delay), with $4k$ spatial differences in each axis and nonzero selected spectral signal in $0<E<a_0$. Use the same phase-to-ordinary support argument as there. Replace the mark by its one-unit **time difference**. In Perron units the resulting slab of fixed integer width $W$ has matrix
$$
                       H=QG-GQ,                                    \tag{5}
$$
with $G$ denoting the padded undifferenced matrix of width $W-1$. The relative continuum multiplier is $1-e^{-E}$ up to sign, so the ordinary reflected lower bound $c e^{-a_0 T}$ at fixed delay $T$ persists with a new positive constant. One can use a closed subinterval of $(0,a_0)$ carrying signal. Spatial reflection commutes with the time difference. Every monomial is still a strictly collared separated word, up to the fixed translations in the finite combination.

Use the oriented $k$ slots, positions and reflection doubling of the cited proof. Use $H$ or its prescribed translated or reflected copy in **every** slot. Distinguish one of those slots, still denoted $H$, and write $R$ for the simultaneous product on the other $k-1$ slots. For nonnegative multiples $u,v$ of $W$ place the distinguished mark starting at time $u$ above the reflection plane and the others starting at $v$. Let $M=P^{3k}$. Denote by $K_P(u,v)$ the sum of the ordinary reflected squares over retained tuples, divided by $M$. All times in this construction are fixed before passing to the limits.

We record the precise estimates borrowed from the spatial arguments.

* Before removing any tuples their number is $O_k(M)$ and their first-coordinate projections are separated by at least $\rho_k P$. Reflection doubling gives $K_P(u,u)\ge c_0 e^{-2ka_0 u}$ on the ordered tails for each large fixed $u$, with $c_0>0$ independent of $u$, before removals.
* The [short-slab Schatten estimate (4)](WILSON_RAY_STAGGER.md#2-two-norm-estimates) bounds every simultaneous block $F$ of width $w$ here by $\|F\|_{P/w}\le C_k Z^{w/P}$, including $G,H,R$ and all $k$ slots together. Consequently each reflected square at the grid delays is bounded by $C_k$ independently of $u,v$ in the limit. Indeed either both blocks are simultaneous or their slabs are disjoint, so Schatten Hölder around the ordinary circle gives this bound with the free lengths filling the unused time. These constants require just first-coordinate separation. The estimate also bounds the operator norms of all the fixed blocks, since $Z\le P^C$.
* For one sufficiently large fixed $u_0$ discard tuples having a pair closer than $\epsilon P$ in either other spatial projection. The cost at $(u_0,u_0)$ is at most $C_k(\epsilon+O(1/P))$. Choose $\epsilon$ after $u_0$ so that the retained lower bound is $(c_0/2)e^{-2ka_0 u_0}$. Use this same family for every other delay. Bounds above independent of $\epsilon$ remain valid.
* For a fixed staggered product $F=H Q^g R$ of width $w=2W+g$ the zero-delay vectors
$$
       V_F(i,j)=\sqrt{p_j}\, e^{wE_j} F_{ij}
$$
satisfy $M^{-1}\sum_{\mathbf x}\|\mathcal P V_F\|^2\le C_{k,g,\epsilon}\operatorname{rank}(\mathcal P)/M$ for any finite-rank projection on pairs of indices. This is [the Gram estimate (5)](WILSON_SHIFT_INFRARED.md#4-the-gram-matrix-at-zero-delay) with fixed time offsets as in [the staggered proof (10)](WILSON_RAY_STAGGER.md#3-staggering-the-times-without-losing-the-lower-bound). The same estimate for $V_R$ uses $P^{3(k-1)}$ in the denominator. Indeed the Gram argument uses only the projected separations and an order of spatial difference larger than the tuple dimension. It uses no power-of-two assumption on the number of slots. Upon deleting the distinguished position any retained outer tuple has at most $O(P^3)$ preimages. The distinction between these two denominators is needed in (4).

For the two uses of the Gram argument, the following detail matters. Changing a slot's time by a fixed offset changes its compact template but leaves its $4k$ spatial differences in place. In a maximally displaced slot the separated axial insertions still admit the independent displacements in the cited proof. In the other slots the two marks at possibly coincident spatial projections remain on opposite sides of the time reflection plane with strict collars. Their time Cauchy–Schwarz bound still involves a fixed number of separated compact groups. Thus in each fixed class the row sum is bounded by a constant times $\sum_{n\ge0}(1+n)^{3k-1-4k}$ for the larger product, and the corresponding smaller sum for $R$. The constants may depend on $g$ here. No uniformity as $g\to\infty$ is claimed for these Gram estimates.

Pass to limits $K(u,v)$ on the countable grid by subselection. The key point is
$$
                       K(u+W,v)\le K(u,v)                            \tag{6}
$$
for every fixed $u,v$, even when the distinguished slot crosses the others in time. For $u\ge W$ form the mixed time reflection pairing using the distinguished mark at $u-W$ on one half and $u+W$ on the other, with all other marks unchanged. Its two distinguished positions, after reflection on the negative side, have common midpoint displaced by $W$ up to sign. Recenter that **pair** in time. The compact-group estimate in [the staggered proof, §2](WILSON_RAY_STAGGER.md#2-two-norm-estimates) makes the change $o(1)$ per tuple since distinct groups are macroscopically separated along axis one. All displacements and shapes are fixed. The recentered value is the ordinary square at $u$. Time reflection Cauchy–Schwarz and arithmetic-geometric mean therefore give
$$
               2K(u,v)\le K(u-W,v)+K(u+W,v).
$$
The resulting nonnegative convex sequence in $u/W$ is bounded above by the same $C_k$ for all fixed grid times. Hence it is nonincreasing. This proves (6) without postulating monotonicity for the unsymmetrized finite-box product.

## 4. Conflicting bounds on the exceptional energy

Put $T=2u$ and $g=v-u-W$ for $v\ge u+W$. Use nonnegative integral multiples of $W$ for $g$. In this order the inner block acts last on a source column. The positive-time insertion is viewed from the exterior toward the plane, so its endpoint at the plane indexes the row. Thus
$$
 K_P(u,u+W+g)
   =\frac1M\sum_{\mathbf x}\sum_{ij}|V_{H Q^g R}(i,j)|^2
                          e^{-T(E_i-E_j)} .                          \tag{7}
$$
The width compensation is $2W+g$ in $V_F$. The exterior gap is $P-2(2W+g)-T$.

Extract $c_P\to c\in[0,\infty]$. On the retained sources the multiplier in (7) is at most $e^{o(1)}$ for fixed $T$. The other sources cost $o(1)$ by §2 with $u$ there equal to $2(2W+g)+T$, using the operator norm bounds. The terminal levels below or equal to $B$ outside the exceptional interval contribute $o(1)$ by (3), (4) and the Gram estimate. Levels above any $D_0>0$ on the retained sources contribute at most $C_k e^{-D_0 T}$ in the limit by the zero-delay bound.

In particular $c\le b$. Otherwise in (7) with $g=0$ the limit is at most $C_k e^{-2bu}$. At $u=u_0-W$ the left side is at least $(c_0/2)e^{-2ka_0 u_0}$ by (6) and the retained lower bound. Since $b>ka_0$ this contradicts the upper bound for $u_0$ chosen large enough. All constants used to choose $u_0$ here are independent of the subsequent removal fraction and of $u_0$ itself.

Let $\Pi$ be the moving exceptional projection and define $A(g)$ by taking the limiting zero-delay sum in (7) restricted to terminal $\Pi$ and sources $J$. Extract further for all $g$ if necessary. Since $c\le b<B$,
$$
 e^{-2cu} A(g)
       \le K(u,u+W+g)
       \le e^{-2cu} A(g)+C_k e^{-2Bu}.                              \tag{8}
$$
In particular $A(0)>0$ by the same choice of $u_0$. For any nonnegative multiple $d$ of $W$, apply (6) with the outer time fixed at $u+d+W+g$. Then
$$
 e^{-2c(u+d)}A(g)\le K(u+d,u+d+W+g)
          \le K(u,u+d+W+g)\le e^{-2cu}A(g+d)+C_k e^{-2Bu}.
$$
Send $u$ to infinity **after** the ordered limits. It follows that
$$
                       A(g+d)\ge e^{-2cd}A(g).                       \tag{9}
$$

The upper estimate goes in the opposite direction. Split immediately between the last mark and the rest of the product. On each source column in $J$ the compensated exceptional vector equals
$$
             e^{(W+g)E_j}\Pi H Q^g V_R(\cdot,j).
$$
Here the prefactor tends uniformly to one for fixed $g$. Apply the following three bounds to the intermediate state of $V_R$.

1. Outside $\Pi$ at energy at most $B$, its mean squared norm tends to zero by the **second** Gram estimate, using (4). The multiplier on its left is bounded.
2. Inside $\Pi$, the norm of $\Pi H\Pi$ is at most $2\xi_P\|G\|_{\rm op}$. Indeed subtract $e^{-c_P}I$ on both sides of the commutator (5) and use the Lipschitz bound of $e^{-x}$ on $[0,\infty)$. Thus this term tends to zero too.
3. Above $B$, the free power costs $e^{-Bg}$ in operator norm. The mean squared norm of $V_R$ is bounded independently of $g$, as is $\|H\|_{\rm op}$.

Triangle inequality for the averaged squared-norm space gives $A(g)\le C'_k e^{-2Bg}$ for all these fixed $g$ after passage to the limit. The constant is independent of $g$. This contradicts (9) since $A(0)>0$ and $B>c$. This proves (2).

## 5. What the half-clock estimate controls directly

At $P/2\le s\le P$ there is a simple upper bound when the quarter-clock trace is bounded. The same calculation works at $s$ whenever an earlier trace at $s/2$ is available. With $\nu_i=e^{-sE_i}/z(s)$ and $x_i=e^{-E_i}$,
$$
 h=1-\mathbb E_\nu x/\sqrt{\mathbb E_\nu x^2}
 \le 1-(\mathbb E_\nu x)^2/\mathbb E_\nu x^2
 \le \sum_i e^{-sE_i}(1-e^{-E_i})^2.
$$
The last inequality uses $z(s+2)\ge1$. Hence
$$
          h/f^2\le z(s)\frac{16}{e^2 s^2}z(s/2)                     \tag{10}
$$
by $1/f^2\le z(s)$ and maximizing $E^2e^{-sE/2}$. At fixed aspect with $z(P/4)\le K$, this is $O(K^2/P^2)$. The scale $P^{-2}$ is sharp already for $1,e^{-1/P}$. This bound is not exponential at time proportional to $P$. At $s\sim\alpha\log P$, monotonicity gives $z(s/2)\ge z(P/4)$, the wrong direction for inserting the quarter-clock upper estimate in (10). A constant that is finite at each fixed $P$ but uncontrolled as $P$ increases also does not establish the first part of (1).

The [transfer worker's strip estimates](wilson_swarm/results/transfer-20270101T023622353733Z.md) concern opposite observations against the product of their same-clock marginals. Independence within each of two clocks need not make the marginals agree between clocks. The worker's integral criterion would already suffice with the separate enlargement hypotheses, but the proved weak and strong observation intervals do not bound the missing integral or compare the three clocks used here.

## 6. Strict gain and obstruction for pressure methods

For an abstract positive control let $N=\lceil e^{BP/2}\rceil$ and $Q=\Pi+e^{-B}(I-\Pi)$ on $N$ points, with $\Pi$ averaging, $B>0$ fixed. Then $z(P/2)=O(1)$, while $z(s)$ grows exponentially at $s\sim\alpha\log P$. The variance formula in (10), or its two-point evaluation, gives $h=O(1/z(s))$, so $h/f^2=O(1)$. This shows why replacing the new hypothesis by a polynomial upper bound on $z(s)$ loses information.

Conversely the [symmetric four-clock heat example](WILSON_DYADIC_TEST.md#4-a-gapless-control-with-exactly-the-same-rectangular-symmetry) has uniformly bounded quarter and half traces and fails the polynomial ratio by more than every power. Its Perron-normalized trace is
$$
 z(u)=\prod_{p\in\mathbb Z^3}(1+e^{-u\omega_p}),\qquad
          \omega_p=2\pi |p+(1/2,1/2,1/2)|/P .
$$
The equal-aspect traces are constant. For $s\sim\alpha\log P$ there are at least $c(P/s)^3$ modes in $[1/s,2/s]$, for instance by inscribing a positive-volume box in that scaled annulus. Each contributes at least $\log(1+e^{-2})$ to $\log z(s)$. Affinities multiply over modes and each factor is at most one. On any one of those modes, the variance formula for $1-\mathbb E x/\sqrt{\mathbb E x^2}$ gives $h\ge c'/s^2$, since both occupation probabilities are bounded below and $1-e^{-\omega_p}\gtrsim1/s$. Thus
$$
              h/f^2\ge c''s^{-2}\exp[c(P/s)^3].
$$
This is a pressure and positive-spectrum control with full rectangular symmetry. It lacks the Wilson plaquette action. The outstanding task is a joint growth estimate (1) on the actual Wilson family or another argument excluding this kind of thermal growth.
