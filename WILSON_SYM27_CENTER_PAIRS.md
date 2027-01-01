# Relative probabilities of a specified net center change

23 December 2026 AST · Conditional proof for review · [Several signs](WILSON_SYM27_DIAGONAL_RUNS.md) · [Gap averages](WILSON_SYM27_EIGHT_STATES.md#51-conditional-weights-of-changes) · [Center excursions](WILSON_SYM27_CENTER_RUNS.md)

## 1. Two probes on the same long circle

Use the assumptions of the three linked calculations, with $b=b_k\to\infty$, $m$ fixed sufficiently large, $n=2^k m$. Write $N=\sqrt b$, $S_n=D_n(e_1)$ and $G=(\mathbb Z/2)^3$. Use $\Delta_0$ of (5) of the several-sign calculation. Fix
$$
      0<a<\tfrac1{20}\min(\Delta_0,\inf_n S_n),\qquad 0<\tau<a/100.
$$
Take $R=\lceil(1+\log b)^3\rceil$ and, rounding up to multiples of $R$, put
$$
       r_1\simeq e^{aN},\qquad r_2\simeq e^{2aN},\qquad
                           T\simeq e^{(S_n+\tau)N}.                   \tag{1}
$$
Here $\simeq$ means the ratio tends to one. Use blocks of exactly $R$ steps in the partition of the $T$-circle. A seed block is clean and has all its angles within $2\xi$ of a center throughout, as in §1 of the center-run proof. Its unique center is denoted $s(l)\in G$ when the block starts at $l$. The tolerance $\xi$ can depend on $\tau$ and is fixed below. For $r=r_1,r_2$ define
$$
 p_g(r)=\Pr\{0,r\text{ start seed blocks},\ s(0)+s(r)=g\}              \tag{2}
$$
in the actual normalized output of the auxiliary transitions on the Wilson torus of time length $2^k T$. The test looks only at the output links. The sum of $p_g$ can be less than one.

We prove uniformly in the earlier run
$$
 \begin{split}
        p_0(r)&=1-o(1),\\
       r e^{-(D_n(g)+6\tau)N}\le p_g(r)&\le
                        r e^{-(D_n(g)-6\tau)N}\quad (g\ne0)           \tag{3}
 \end{split}
$$
for sufficiently large $b$. The same $T,\xi$ and probe are used for the two separations. This matters for identifying rates from the ordinary transfer.

Use the regular measure with time range $D_0=\lceil C_0 N\rceil$ in the proof. We can make its total variation error for the output links at most $e^{-K N}$ for any prescribed fixed $K$ by taking $C_0$ large enough. Indeed (2) of the [cylinder comparison](WILSON_SYM27_CYLINDER.md) bounds the density above everywhere and below on empty marks by the indicated main density with log costs $O_m(T(e^{-c b}+e^{-c T}))$. The removed part of its upper integral has relative cost $O_m(T^2 e^{-c' b})$ by the run bound in §4 of [the switch](WILSON_SYM27_SWITCH.md) and §2 of [the improved bridge](WILSON_SYM27_BRIDGE_COST.md). On the regular part the lower integral is present. Normalize this sandwich. The final time truncation costs $O_m(b T e^{-c''D_0})$ in log uniformly. These estimates give the asserted precision. Choose $K>10+3\sup_n S_{n,3}$. The regular time truncation is by translation-covariant anchors and respects spatial center changes. In this measure every specified $R$ block is a seed with probability $1-o(1)$, by invariance under time translations and the density assertion of the center-run proof. This also follows by taking the expected fraction of nonseed blocks in the uniform partition.

## 2. Upper bound

Use the charge estimates (6)–(7) of the several-sign argument with tolerance $\delta<\tau/20$. Make the seed neighborhoods sufficiently small for both of them, with the same choice throughout. The interval lengths used below for (7) are fixed multiples of $N$ up to rounding. The choice of such a multiple can be made first for the path duration, end adjustments and time range. Then take $\xi$ sufficiently small and $b$ large.

If the two probes are seeds, the sum of the charges of changing nonseed runs between them equals $g$. For $g\ne0$ select a subset of at most three such runs whose charges sum to $g$. This is possible by choosing a basis from the charges in the arc. In the complementary arc select a subset of at most three with the same sum. The union has sum zero. Thus for any specified such selection, at most six runs, the product estimate (6) there applies by the simultaneous exterior change. The endpoint thirds still leave a separating middle part even for two selections sharing an intervening seed.

There are at most $C r$ choices of the start of any selected inside run, and $C T$ on the complementary arc. Given a start, sum the factor $e^{-c_*D}$ in (6) over lengths, at a bounded cost. There are only boundedly many charge and sign patterns to consider for a chosen list. For $j$ inside and $j'$ outside the resulting upper bound is at most
$$
 C r^j \exp[-(D_n(g)+(j-1)\Delta_0-j\delta)N]\,
                       [T e^{-(S_n-\delta)N}]^{j'}.                 \tag{4}
$$
We used (5) of the several-sign proof on the inside, and just the one-sign minimum for each outside charge. Since $1\le j,j'\le3$, $\log r\le 2aN+o(1)$ and $T$ is as in (1), this gives the upper bound of (3), with room in the tolerance.

We will also need that with probability $1-o(1)$ both probes are seeds and **all seeds on the arc from the first to the second have the same center**. If a change occurs, select one changing run starting there. Its charge is a sum of a subset of at most three other charges anywhere on the circle by the zero-sum rule. The same estimate costs at most
$$
           C r e^{-(S_n-\delta)N}
                    \sum_{j'=1}^3[T e^{-(S_n-\delta)N}]^{j'}=o(1).
$$
The probe failure probabilities tend to zero. This proves the assertion, including the first line of (3). Nothing here asserts that the whole long circle stays near one center.

## 3. A conditional product experiment

Place a deterministic collection of test intervals strictly between the probes, and another in the complement. Use lengths $D=L_1 N+O(R)$ and gaps at least $6 D_0+6R$, choosing $L_1>6C_0+10$ also large enough for (7) of the several-sign proof. Align all endpoints with block boundaries, keeping the two probe blocks in exterior gaps. Choose at least $c r/N$ intervals in the first collection and $cT/N$ in the second by using comparable spacing. End spatial slices belong to the exterior, and temporal links connecting them through an interval belong to its interior. Qualify an interval if the entire $R$ block ending at the left endpoint and the entire $R$ block starting at the right endpoint are seeds, and all spatial faces on both endpoint slices have chords at most $u$. They lie in the exterior and supply the guards for (7) since $R\gg\ell$. Here, as in the center-run proof, the guard faces tested are wholly in the exterior. The extra condition on the final slice of the left block is needed because cleanliness tests faces by their base times. It is measurable in the exterior, and fails with probability $o(1)$ since the next block is clean with probability $1-o(1)$. By the specified-block estimate and Markov applied to each fraction, with probability $1-o(1)$ at least half of each collection qualifies. The probe and qualification flags are invariant under independent spatial center transformations of the exterior gaps.

Insert an independent uniform average over the group on each exterior gap as in §5.1 of the eight-level proof. Conditional on the untransformed exterior representatives, every interval integral depends only on the relative sign $X_j$ of its two adjacent gaps. Write its normalized probabilities as $p_j(x)$. Before closure the $X_j$ are independent. Closure conditions their sum to be zero and the initial absolute sign is uniform. This follows by factoring the time-truncated weight, since neither two interiors nor nonadjacent gaps can be read by a single interaction. The local regular indicator has the same property. Only representatives of positive integrated weight are used.

For a qualified interval let $x_j^*$ make its endpoint centers equal. Then for every $g\in G$,
$$
                  p_j(x_j^*+g)\ge e^{-(D_n(g)+3\delta)N}.             \tag{5}
$$
Indeed use the lower integral (7) and the upper bound there for all eight denominator terms. Additional anchors inside the gaps farther than $\ell$ from the interval have a common exterior value up to $o(1)$ in log, by the geometric tail summed from the endpoints. This comparison is for the single interval. There is no product of estimates on distant anchors over the exponentially many intervals in (5).

For every nonconstant character of $G$, a one-bit flip reverses its sign. By (5), a qualified factor has absolute character mean at most $1-2 e^{-(S_n+3\delta)N}$. On exteriors with at least half the far intervals qualified, the sum of the independent far changes has probability in $[1/16,3/16]$ at **every** group element for large $b$. Indeed the product of the nonconstant character means is bounded by $\exp[-c(T/N)e^{-(S_n+3\delta)N}]$, tending to zero, and Fourier inversion gives the assertion. The conditional distribution of all inside changes, after imposing closure, is therefore their product distribution multiplied by a factor proportional to the far sum probability at their negative sum. For any two inside assignments the ratio of these extra multipliers is at least $1/3$. We only compare assignments of positive starting probability.

## 4. A lower bound that counts the possible locations

Consider the event that both probes are seeds of the same sign, at least half of each collection qualifies, and every qualified inside interval has equal endpoint centers. This event has probability $1-o(1)$ by §2 and the counts in §3. Given exterior representatives in the averaged experiment, the event is determined by the inside changes alone. Equality of the probe centers uses just the sum of changes on the inside arc, and equality at each qualified interval means $X_j=x_j^*$.

From an assignment in this event, change a single qualified inside value $x_j^*$ to $x_j^*+g$ for a prescribed $g\ne0$. The probe difference is now $g$. Exactly that qualified interval has unequal endpoint centers among the qualified inside intervals. Thus the images are disjoint over the choices of $j$ and the starting assignments, with the inverse obtained by restoring the one differing value. The inside marginal weight ratio is at least
$$
               \tfrac13\,p_j(x_j^*+g)/p_j(x_j^*)\ge
                                  \tfrac13 e^{-(D_n(g)+3\delta)N}
$$
by §3. This argument integrates out the far changes, which is essential on a closed circle. It does not introduce a second prescribed change of cost $D_n(g)$ there. Summing the disjoint weights and integrating the representatives gives
$$
                   p_g(r)\ge(1-o(1))\,c(r/N)e^{-(D_n(g)+3\delta)N}
$$
in the truncated law. With the transfer error of §1 this proves (3). Both the starting event and its probability used the actual closed-circle distribution of the averaging experiment, including any correlations among the qualification flags.

