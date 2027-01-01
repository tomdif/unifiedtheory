# Exponential upper bounds for Wilson threshold signals

[Progress](WILSON_MASS_GAP_PROGRESS.md) · [Quadratics](WILSON_GROWING_TESTS.md) · [Higher degree](WILSON_BOOLEAN_CUBICS.md) · [Full count differences](WILSON_ORIENTATION_COUNTS.md) · [Finite checks](scripts/wilson_exponential_tests.py) · [Record](data/wilson_exponential_tests.json) · [Lean](UnifiedTheory/Audit/WilsonExponentialTests.lean)

Use the ordinary isotropic periodic $SU(2)$ Wilson cube, $n\ge b$ with $b$ sufficiently large, $X_f=b(1-W_f)$ and $B_f=1_{\{X_f\le t_f\}}$, with one deterministic threshold per face in a fixed interval $[t_-,t_+]\subset(0,\infty)$. Let $S$ have $m$ distinct faces in a slab of width $r$ with $n-2r\ge2$. Use the **ordinary ring variance**, center $F$ in this law and take the positive measure on signed tick energies for touching reflected slabs. The estimates here require no prescribed trajectory or bound on a bulk-subtracted trace.

## 1. Results

For any nonconstant polynomial $q$ of degree at most two in the bits over $\mathbb F_2$, let $s$ be the binary rank of its symmetric zero-diagonal matrix of quadratic coefficients, or the support size of the linear part if affine. For every centered $F$ of positive variance depending only on $q(B)$,
$$
       \boxed{\displaystyle
        \frac{\nu_F(E\le\theta)}{\mathbb E|F|^2}
            \le \min(1,C e^{\theta-cs}),\qquad\theta\ge0.}          \tag{1}
$$
In particular the parity of all $m$ bits has $s=m$. For the **count modulo an integer** $Q\ge2$ put $R=\sum_{f\in S} B_f\bmod Q$. For every centered function $F$ of $R$ with positive variance,
$$
       \boxed{\displaystyle
        \frac{\nu_F(E\le\theta)}{\mathbb E|F|^2}
            \le \min(1,C e^{\theta-cm/Q^2}).}                     \tag{2}
$$
The constants in these bounds are independent of $m,n,b,Q$ and of the amplitude of the reading. For $Q=o(\sqrt m)$ this controls every output of the residue at fixed tick energy, including an indicator of a single residue even when its probability tends to zero.

For a deterministic adaptive tree of quadratic queries, suppose every nonempty sum of queries along each path has $s\ge\alpha m$ for some fixed $\alpha>0$. With depth at most $c_0 m$ every square-integrable function of the transcript satisfies
$$
              \nu_F(E\le\theta)\le C e^{\theta-cm}\mathbb E|F|^2.   \tag{3}
$$
Here $c_0,c,C$ can depend on $\alpha$ and the threshold interval. Sections 5 and 6 give higher-degree versions at a fixed larger separation, including a stretched exponential bound in the partition rank for a single query.

The exponentials decay in the support, rank or number of fair summands. A mass gap would require a common decay in **physical time** for the full observable class. Equations (1)–(3) leave that question open.

## 2. Many exceptions are exponentially unlikely

First, for any deterministic set $A$ of faces in the cube,
$$
              \mathbb E\exp\Big(\tfrac18\sum_{f\in A} X_f\Big)
                                \le e^{C|A|}.                      \tag{4}
$$
Choose a unit four-cell containing each such face and take the set $Y$ of chosen cells, ignoring repetitions. Replace the exponential by the larger product of full marks $\exp(\sum_{f\subset y}X_f/8)$ over $y\in Y$. Apply [the strip Hölder argument](WILSON_MARKED_RECTANGLES.md#2-moment-on-a-rectangular-torus) in each axis. Arbitrary cell patterns are permitted. Within a strip, each marked cell contributes identical extra multipliers on the two static boundaries. A crossing face is in at most four marked cells so its coupling stays positive. Thus each strip is a positive operator and the trace of the product is bounded by the geometric mean of those with a single strip repeated. Upon repetition in each axis one ends with the constant cell pattern at a uniformly sampled original cell. The log weight of the fully marked pattern is therefore $|Y|/n^4$. It changes the coefficient to $b/2$ on every face. The cap and open-chain estimate in the same reference gives $\log[Z(b/2)/Z(b)]\le C n^4$ for $\log b\le n$, proving (4).

Take any deterministic list of $M$ distinct target edges, each assigned an incident face, with no face containing two selected edges. By [the two-ball argument](WILSON_GROWING_TESTS.md#2-randomizing-one-bit-while-fixing-its-neighbors), after freezing the other links the conditional six-bit law at one selected edge has a component of weight $\rho>0$ which makes the assigned bit fair and fixes all the other affected bits. The component can be guaranteed when all six scaled prices are bounded by $K$ and the six scaled imaginary vectors based on the positively traversed link are pairwise separated by $a>0$, for $b$ sufficiently large depending on $K,a$. Real parts are then positive. The constants can depend on $K,a$ and the threshold interval.

For every fixed $\eta>0$ one can choose $K,a$ and hence $\rho$ so that
$$
        \Pr\{\text{more than }\eta M\text{ components unavailable}\}
                                  \le C e^{-cM}.                  \tag{5}
$$
At more than $\eta M/2$ edges with some $X_f>K$, the sum over at most $6M$ distinct affected faces exceeds $K\eta M/2$ because the six-face lists are disjoint. Apply (4) and choose $K$ large enough.

For the separation condition write the six unit quaternions as $u\bar v_i$ where $u$ is the selected link, and $v_i$ is the corresponding product along the other three edges. If $X_i,X_j\le K$ and the scaled imaginary vectors are within $a$, then
$$
            |v_i-v_j|=|u\bar v_i-u\bar v_j|
                   \le a/\sqrt b+K/b\le 2a/\sqrt b .
$$
Call this last event a close pair. For a specified pair choose one link occurring only in the first three-edge path. Two distinct elementary faces incident on one edge share no other edge. Conditional on every other link, the chosen link $w$ has density proportional to $\exp(b\,w\cdot h)$ against Haar with $|h|\le6$. Its normalized maximum is at most $C b^{3/2}$, by integrating on a cap of angular radius $1/\sqrt b$ about a maximizing point. Since the first path is an isometry in $w$, the conditional probability of the close pair is at most $C a^3$.

Each edge neighborhood, consisting of all links in its incident faces, meets at most a bounded number of other distinct edge neighborhoods. If more than $\eta M/2$ targets have a close pair we can select at least $c_\eta M$ of them with disjoint neighborhoods by greedily deleting intersecting neighborhoods. For each specified subcollection and pair choices the probability is bounded by $(Ca^3)^{\lceil c_\eta M\rceil}$, by successive conditioning since the other events do not involve the link used for the current bound. Choose $c_\eta$ smaller if necessary for integer rounding. There are at most $16^M$ specifications, allowing either no choice or one of fifteen pairs at each edge. Taking $a$ small proves (5). The geometric events use sampled links to bound the probability of failure. The existence of the mixture component itself is measurable in the frozen data.

## 3. A single query or a whole transcript

For (1), use [the compatible principal submatrix selection](WILSON_GROWING_TESTS.md#4-selecting-compatible-edges) to obtain $M\ge c s$ compatible edges assigned to $M$ distinct bits with invertible restricted matrix, or active affine bits. Every selected edge belongs to a face in $S$. Let $\mathcal B$ freeze all but these edges, so it includes the record $\mathcal O$ of all links outside the union of the measured face boundaries. By (5) with $\eta=1/4$ and [the conditional bias bound (4)](WILSON_GROWING_TESTS.md#3-simultaneous-randomization-and-rank),
$$
          \mathbb E|\mathbb E[(-1)^{q(B)}\mid\mathcal O]|
                                         \le C e^{-cs}.
$$
For large $s$ both outcomes have probability at least $1/4$. Thus any centered unit-variance function of the answer has bounded sup norm, and the expected absolute conditional mean is at most $C e^{-cs}$. For bounded $s$ the trivial variance bound suffices upon increasing $C$.

For (3), [the same selection for all paths](WILSON_GROWING_TESTS.md#4-selecting-compatible-edges) gives a single compatible list with $M\ge c_\alpha m$ retaining rank or affine support $\ge\kappa m$ for every nonempty path combination when the tree is nonempty and $c_0$ is sufficiently small. Apply (5) with $\eta=\kappa/4$. On the common good frozen event the conditional absolute bias of every combination is at most $Ce^{-c_1m}$. The exceptional event has probability at most $Ce^{-c_2m}$. The constants can be fixed by taking the selection for an initial sufficiently small upper bound on $c_0$.

A leaf $z$ at depth $l$ has fair transcript probability $\pi_z=2^{-l}$. Expand its indicator into the $2^l$ signs of the path combinations with coefficients of modulus $2^{-l}$. On good frozen data the conditional probability of each leaf differs from $\pi_z$ by at most $Ce^{-c_1m}$. On bad data the difference is at most one. Put $p_z$ for the marginal probability and $p_z(\mathcal B)$ for the conditional one. Then
$$
       \mathbb E|p_z(\mathcal B)-\pi_z|\le C e^{-c_3m}
$$
uniformly in the leaf. Take $c_0\log2<c_3/4$. For large $m$ every $p_z\ge\pi_z/2$. For a centered unit-variance function $F$ the supremum norm is at most $\sqrt{2}\,2^{c_0m/2}$. Hence
$$
 \begin{aligned}
  \|F\|_\infty\mathbb E|\mathbb E[F\mid\mathcal O]|
    &\le \|F\|_\infty^2 \sum_z\mathbb E|p_z(\mathcal B)-p_z|\\
    &\le C\, 2^{2c_0m}e^{-c_3m}\le C e^{-cm}.                      \tag{6}
 \end{aligned}
$$
Pass from $\mathcal B$ to $\mathcal O$ by Jensen. This step allows even the least probable leaf to be normalized.

For both bounds, the reflected copy across a gap of one tick belongs to $\mathcal O$, since the other gap is at least one. Pair it with the conditional mean in (6) or its single-query analogue. [Transfer positivity](WILSON_PLAQUETTE_COLLECTIVE.md#2-the-positive-mixed-difference) gives $\nu_F(E\le\theta)$ at most $e^\theta$ times this reflected pairing. The total mass is at most the ordinary variance by Cauchy–Schwarz at touching. This proves (1) and (3).

## 4. Counting threshold crossings modulo a growing integer

Select $M\ge c m$ mutually compatible edges with distinct target faces by greedy packing at bounded distances, and use (5) with $\eta=1/2$. Conditional on good frozen data, draw the mixture choices independently. With conditional probability at least $1-C e^{-cm}$ there are at least $\rho M/4$ fair targets by the bounded differences estimate. After fixing all remaining outcomes and component choices, the count is a fixed integer plus a sum of $j$ independent fair bits. In particular the unconditional probability of a failure to reach $j\ge c m$ is $O(e^{-cm})$. All conditioning records here contain $\mathcal O$.

Write $u=m/Q^2$. For $j\ge c m$ the probability $p_a^*$ of each residue conditionally on these data satisfies, when $u\ge1$,
$$
   |Q p_a^*-1|
      \le 2\sum_{l=1}^{\lfloor Q/2\rfloor}
                     |\cos(\pi l/Q)|^j
      \le 2\sum_{l\ge1}e^{-2jl^2/Q^2}\le C e^{-c u}.               \tag{7}
$$
Use discrete Fourier inversion and $1-\cos x\ge 2x^2/\pi^2$ for $0\le x\le\pi/2$. On the exceptional records use $|Qp_a^*-1|\le Q$. For $u$ above a large fixed constant we have $Q\le\sqrt m$, so the marginal probabilities are all at least $1/(2Q)$.

Normalize $F$ to be centered with unit variance. Then $Q^{-1}\sum_a |F(a)|\le\sqrt2$ by Cauchy–Schwarz and $\|F\|_\infty\le\sqrt{2Q}$. On good records the conditional mean differs from the uniform mean by at most $C e^{-cu}$ by (7). On bad records use twice the supremum bound. Squaring and averaging gives
$$
 \mathbb E|\mathbb E[F\mid\mathcal O]|^2
                \le C(e^{-2cu}+Qe^{-c'm})\le C e^{-c''u},
$$
since the marginal mean minimizes the squared distance to constants and conditioning down is contractive. Cauchy–Schwarz against the unit-variance reflection and the one-tick heat pairing prove (2), after reducing $c$ and using the trivial bound at bounded $u$.

## 5. Higher-degree queries

Fix the degree bound $D$, threshold conditions and rank parameter of [the higher-degree adaptive result](WILSON_BOOLEAN_CUBICS.md#9-linear-depth-under-a-rank-condition). There are fixed positive $c,C,c_0$ and an integer $j_0$ such that for depth at most $c_0m$, $n-2r\ge2j_0$ and every centered function of the transcript,
$$
               \nu_F(E\le\theta)
                     \le C e^{j_0\theta-cm}\mathbb E|F|^2 .         \tag{8}
$$
Here $j_0$ is larger than the maximum box diameter plus two in that proof. Thus a copy reflected across gap $j_0$ lies in its frozen record.

Indeed, with the single packing chosen there, each used box contains at most a fixed number of tested core faces. At most $m$ boxes are used. If more than $\epsilon m$ tested core faces are lost to bad boxes, at least $c_\epsilon m$ used boxes must be bad. Take the boundary bound in that proof sufficiently large. For any fixed $K$, if every price $X_f$ in a box is at most $K$ then each gauged boundary chord is at most $C_{\rm box}\sqrt{K/b}$ by tree-loop filling. The allowed boundary constant can therefore be chosen so every bad box has some face with $X_f>K$. Each face belongs to at most four boxes. Apply (4) to the union of the faces of the used boxes, of size at most $C_{\rm box}m$, and take $K$ sufficiently large. The probability of the stated loss is at most $C e^{-cm}$. This choice only changes the fixed lower bound on the mixture mass. The admissible perturbation of thresholds in that proof is independent of the boundary bound.

The conditional estimate on the good records in the higher-degree proof is exponential already. The leaf estimate (6), with this common frozen record, now proves (8) after shrinking $c_0$. This conclusion still requires the rank or affine-support condition for each nonempty path combination.

## 6. A single higher-degree query without a rank density condition

Let $q$ have fixed degree $d\ge2$ with the threshold hypotheses of [the higher-degree proof §1](WILSON_BOOLEAN_CUBICS.md#1-statement). Let $R$ be the partition rank over $\mathbb F_2$ of its top tensor. There exist constants $a,c,C>0$ and a fixed integer $j_0$ such that whenever $n-2r\ge2j_0$ and $F$ is a centered function of the query,
$$
               \nu_F(E\le\theta)
                    \le C e^{j_0\theta-cR^a}\mathbb E|F|^2 .       \tag{9}
$$
Here $m$ may be arbitrarily large compared with $R$.

Use the finitely many packings and position labels of [the restriction argument](WILSON_BOOLEAN_CUBICS.md#5-restricting-to-at-most-d-targets-per-box). Inclusion–exclusion on the constant number of shifted cores, followed by splitting the $d$ slots by their labels, writes the tensor as a bounded sum of rectangular restrictions of admissible principal restrictions, padded by zero and taken with signs. Hence one admissible set of targets, with at most $d$ per box, retains partition rank $R_0\ge c_0 R$. Fix this set and freeze the complement of its boxes' interiors. Take $j_0$ larger than the maximum box diameter plus two. The reflected copy is then frozen.

For **any** specified subset of $M$ target boxes and any fixed $\eta>0$, the probability that more than $\eta M$ are unavailable is at most $C_\eta e^{-c_\eta M}$ by the argument of §5, with the boundary constant chosen large enough depending on $\eta$. The constants are uniform over subsets. A box is declared available using only the frozen boundary test. The same fixed fair mixture mass works at each available box. We now choose a small fixed $\eta$.

By [Draisma and Karam, Theorem 1.1](https://arxiv.org/pdf/2303.03485), for an integer $u$ of order $R_0^\beta$ with a sufficiently small fixed $\beta>0$, one may retain a principal subtensor of partition rank at least $u$ on at most $C_d u^{C_d}$ target coordinates. Indeed take $u$ with their polynomial bound $G_d(u)<R_0$ and unite the slot sets of the witnessing subtensor. Write $T$ for this smaller tensor and $A$ for the mask of available coordinates. For large $u$,
$$
       \Pr\{\operatorname{pr}(T|_{A^d})\le u^{1/3}\}
                                \le C e^{-cu}.                    \tag{10}
$$

To prove (10) condition on the event on the left, if it has positive probability. Fix $0<\zeta<1/d$ and take $\eta=\zeta/2$ in the subset estimate above. Call a box suspect if its conditional chance of being unavailable exceeds $\zeta$. This set of boxes is deterministic. If there are at least $u/(2d^2)$ suspect boxes, their conditional expected unavailable fraction exceeds $\zeta$. Since this fraction is at most one, with conditional probability at least $\zeta/2$ it exceeds $\eta$. Applying the unconditional subset estimate to precisely these boxes proves (10).

Otherwise delete the suspect boxes. At most $u/(2d)$ coordinates are removed, so at most $u/2$ partition rank is lost. Indeed deleting one coordinate from all slots costs at most $d$ slice terms. Take $k=\lfloor(\log_2 u)/2\rfloor$ independent copies of the mask conditioned on the low-rank event. Each ordered $d$-tuple on the remaining coordinates has probability at most $(d\zeta)^k$ of being missed by every mask, by a union bound within each mask. Choose $\zeta$ sufficiently small in terms of $d,C_d$ from the start. As there are at most $(C_d u^{C_d})^d$ tuples, there exist $k$ masks covering all of them. Inclusion–exclusion then bounds the remaining rank by $2^k u^{1/3}<u/2$ for sufficiently large $u$, a contradiction. This proves (10).

On the complementary event, the independent fair choices contain a fixed positive independent per-coordinate thinning by [the box coupling](WILSON_BOOLEAN_CUBICS.md#6-high-rank-gives-vanishing-conditional-bias). By [Briët and Castro-Silva, Theorem 1.4](https://arxiv.org/pdf/2212.13728) the resulting rank is at least $c u^{1/3}$ except with probability $C\exp(-c u^{1/3})$. By [Milićević, Theorem 3](https://arxiv.org/pdf/1902.09830), the analytic rank is then at least $c u^\gamma$ for a fixed $\gamma>0$. The $d$-fold difference inequality [in (4) of the higher-degree proof](WILSON_BOOLEAN_CUBICS.md#6-high-rank-gives-vanishing-conditional-bias) bounds the conditional absolute bias of the sign by $2^{-c u^\gamma/2^d}$ when these fair bits are exposed last. Averaging over all outcomes gives $C\exp(-cR^a)$ for some $a>0$. For large $R$ both bit probabilities exceed $1/4$. The fixed-gap pairing as in §3 proves (9), increasing $C$ for bounded $R$.

The [finite checks](scripts/wilson_exponential_tests.py) cover marked-cell dissemination, positive matrix traces, binomial residues and normalized transcript estimates. The [Lean declarations](scripts/CheckWilsonExponentialTests.lean) cover finite measure inequalities, including a signed-energy heat bound. The Wilson conditioning, tensor estimates and limiting arguments are analytical.
