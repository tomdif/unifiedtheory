# Smaller Wilson rings and a cycle estimate at spacing sixteen

[Ordinary signed windows](WILSON_MK_WINDOW.md) · [Local link bounds](WILSON_WINDOW_GAUGE.md) · [Spatial propagation](WILSON_ASPECT_SEED.md) · [Arb replay](scripts/wilson_window_cycles.py) · [Record](data/wilson_window_cycles.json)

## 1. Finite targets

Use the full periodic isotropic $SU(2)$ Wilson measure at any fixed $0\le b\le5/2$. On two independent ordinary rings of spatial side $N$ and period $2w$, read the opposite spatial cuts $(x_i,y_i)$ in each ring. Use the [open-kernel log ratios](WILSON_MK_WINDOW.md#3-six-changes-of-open-kernel-with-fixed-sampling-law) $L_j$ with straight spatial product projections, keeping the sampling law fixed. Set
$$
 \phi(u)=\tanh(u/2),\qquad
 B_J=\sum_{j=0}^{J-1}\mathbb E[\phi(L_j)-\phi(L_{j+1})] .
$$
In the following table the column $\eta$ is an **unconditional** upper bound for the squared distance of one conditional gauge-averaged projected density from product Haar in $L^2$, at spatial spacing $D$. Section 3 specifies the conditioning. The column for $B_J$ is a **sufficient input still to be proved**. Each row with a numerical input works independently.

| $N$ | $w$ | $D$ | $J$ | $\eta$ at most | Sufficient upper bound on $B_J$ | Resulting lattice gap at least |
| ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| 32 | 8 | 16 | 4 | 0.033355 | 0.0230 | $1/1000$ |
| 40 | 8 | 20 | 3 | 0.001956 | 0.1140 | $1/1000$ |
| 80 | 16 | 16 | 4 | 0.000668 | **0.1158** | $1/2000$ |
| 160 | 32 | 16 | 4 | 0.004669 | 0.1115 | $1/4000$ |
| 240 | 48 | 16 | 4 | 0.015844 | 0.1000 | $1/6000$ |
| 320 | 64 | 16 | 4 | 0.037963 | 0.0770 | $1/8000$ |
| 400 | 80 | 16 | 4 | 0.075487 | 0.0375 | $1/10000$ |
| 480 | 96 | 16 | 4 | 0.134001 | — | — |

The conclusion is for all spatial rectangles with every side at least $\max(40,N)$. On the $80^3\times32$ ring the **unclipped** log changes give the alternative
$$
 \boxed{\displaystyle
 |\mathbb E L_4|\le0.030397,\qquad
 \sum_{j=0}^3\mathbb E(L_j-L_{j+1})\le0.221
                   \quad\Longrightarrow\quad\gamma\ge1/2000 .}       \tag{1}
$$
The estimate on the mean of $L_4$ holds throughout the stated interval. The proof of the gap needs the additional upper bound on the four changes.

For $N\ge80$ all four moves are the same dyadic moves as in the earlier test. In particular $w=64$ can be used on a $320^3$ cut. The first two rows use a rectangular last tile. At $N=32$ do three dyadic moves, then double only space. At $N=40$ do two dyadic moves, then grow the spatial spacing by five and the temporal spacing by two. Both last moves have just one outgoing temporal step. If the final factors for space and time are $d,e$, respectively, retain temporal plaquettes whose two transverse coordinates are multiples of $d$, raise their weights $f$ to power $d^2$ and remove the remaining faces, including the strictly interior spatial faces. This leaves disjoint tile interiors of size $d\times e$ with fixed spatial paths at the ends. Integrating them gives $(f^{d^2}/\int f^{d^2})^{*de}$ up to a constant. Indeed fix a tree from the strictly interior vertices to the boundary by gauge rotations and integrate the remaining interior edges in the dual tree, successively merging adjacent faces. This is the [open-window construction](WILSON_MK_INTERPOLATION.md#2-actual-window-integrals). The power $25$ in the second row is a larger change of the local weights. Fewer changes alone need not make an estimate easier.

## 2. Exact cost at the half-period and propagation

Write $K$ for the original symmetric transfer in Perron units, $z(t)=\operatorname{Tr}K^t$, and $T=2w$. Define
$$
       D_0=2\log z(T)-\log z(2T),\qquad \Delta=1-e^{-D_0}.
$$
The opposite-cut pair density is $K^w(x,y)^2/z(T)$ in spatial Haar. In the two-copy experiment put $A=K^w(x_1,y_1)K^w(x_2,y_2)$ and let $B$ be the same product after interchanging the two $y$'s. Symmetrization gives
$$
  \mathbb E\phi(L_0)=\frac{1}{2z(T)^2}\int(A-B)^2=\Delta .           \tag{2}
$$
Indeed $\int AB=z(2T)$ by the four-step gluing. Thus at $m=2$ there is no loss in the signed inequality.

Let $h_v(x)=v\log(1+e^{-x})-\log(1+e^{-vx})$. If $D_0\le h_2(x)$ then $z(T)-1\le e^{-x}$ by the [binary comparison](WILSON_ENTROPY_EXTENSION.md#5-carrying-a-power-sum-between-integer-clocks). Equivalently the premise is $\Delta\le2e^{-x}/(1+e^{-x})^2$. For the rows with $N\ge40$ take $x=2.714=6.785T/N$. This gives the [single aspect test](WILSON_ASPECT_SEED.md#1-a-sufficient-condition-at-any-bare-coefficient) directly on multiples of forty.

For $N=32$ take $x=3.4719$ and $T=16$. Change the three spatial sides from 32 to 40 at the same clock. The [axis-exchange inequality](WILSON_SWARM_BRIDGE.md#2-changing-a-single-side) gives the new cost of order 2 at most the old cost of order $40/16$. The binary comparison bounds the latter by $h_{5/2}(x)$ if the old cost of order 2 was at most $h_2(x)$. The successive parameters
$$
                 3.4719,\quad 3.2263,\quad 2.9744,\quad 2.714
$$
satisfy $h_{5/2}(x_i)<h_2(x_{i+1})$. This reaches the $40^3$ input. All these steps include all electric sectors.

If the conditional density bound in §1 holds, the [independent-copy antisymmetry estimate](WILSON_WINDOW_GAUGE.md#5-antisymmetry-removes-the-extensive-factor) gives
$$
                |\mathbb E\phi(L_J)|\le\eta+\eta^2/2 .
$$
It applies because the test is separately gauge invariant on all four projected cuts and antisymmetric at each end. The two projected cuts on one ring are conditionally independent given the exterior below. Adding the signed input in the table now bounds (2) by the indicated threshold. The final row records a density estimate only.

## 3. Conditional Fourier weights at spacing 16 or 20

Let $n=N/D$, $V=n^3$ and $g=\min(n,4)$. Here $n=2$ or $n\ge5$. In the first case the graph is the cubic torus with **both parallel edges** kept on each line, and its shortest cycles have length two. It has no loops. In every case it is regular of degree six.

Apply the [link integration in §§2–3 of the gauge estimate](WILSON_WINDOW_GAUGE.md#3-local-integration-along-the-coarse-edges), replacing 32 by $D$. Reserve every link of each straight projected path at the two sampled times and the six parallel neighbors of path links numbered $2$ through $D-3$, with numbering starting at zero. Condition on all other links. Both time separations are at least eight, so no face joins the reserves at opposite times. The disjointness checks are unchanged. In particular a parallel neighbor of a central path link stays at least two longitudinal units from a coarse vertex plane, while a perpendicular family is within one unit of that plane. Different parallel grid lines are $D$ apart. At the vertices only perpendicular corner links can share a face. This works on the two-edge torus as the actual corners are separated from the next coarse vertex by $D$ fine ticks. All density bounds here also work for other separations of at least eight ticks in both directions.

Use $G$ for the conditional projected density at one end averaged over the coarse vertex gauge group. The computation will bound $\|G-1\|_2^2$ against product Haar. As in the cited proof one may condition further separately for each Fourier block, by convexity of its squared norm. For a chosen support retain the $D-2$ middle links of each chosen path and the parallel neighbors of its central $D-4$ links. Also keep corner links as specified below. The local constants, rounded upwards, are
$$
      p=0.873603,\quad q=0.901789,\quad a=0.842050,\quad b_2=0.842241 .
$$
Here $p$ bounds the central fundamental multiplier, $q$ the single-link fundamental multiplier and $a$ the fundamental multiplier through a corner pair. These three are the maxima from the [gauge replay](data/wilson_window_gauge.json) with upward slack. In representation $k\ge2$ conditioning on all six neighbors bounds the multiplier of a middle link by
$$
           I_{k+1}(H)/I_1(H)\le q b_2^{k-1},\qquad 0\le H\le15 .
$$
Each successive Bessel ratio increases with field strength by the variance formula for its tilted coordinate and decreases with order, with $I_3(15)/I_2(15)<b_2$. See [the ratio proof](WILSON_MK_STRONG.md#2-a-differential-estimate-on-the-original-transfer).

The nonconstant Fourier labels give an edge support, on which no vertex can have degree one. At each vertex the sum of incident labels must be even by the central gauge element $-1$. Thus the odd-labeled edges have **even degree** and decompose into edge-disjoint simple cycles. This holds also for odd spatial periods. Put
$$
 \begin{aligned}
 k_*&=2(D-2),\qquad u=(q b_2)^{k_*},\qquad r=p^{2(D-4)}q^4a^2,\\
 x&=4p^{2(D-4)}q^4+\frac{16u b_2^{k_*}}{1-2b_2^{k_*}},\qquad
 y=\frac{9u}{1-3b_2^{2k_*}} .
 \end{aligned}                                                      \tag{3}
$$

For a connected component with $v$ vertices, $i$ odd edges and $j$ positive even edges, an upper bound on the squared Fourier weight summed over compatible labels of those parities is $q^{2v}x^i y^j$. In fact retain one corner link on an incident selected edge per vertex. They are independently tilted and cost at most $q^2$ each after squaring. A label $k$ costs at most $(k+1)^2$ times the squared norm bound of its mean matrix before gauge projection, by Plancherel. For the odd sum in (3) we include every $k\ge3$ in the tail using successive dimension-squared ratios below two. The positive even sum starts at two, with dimension-squared ratios at most $25/9<3$ on increasing the label by two.

For a **simple cycle** of length $\ell$ retain both corner links at each vertex. Gauge projection forces a common label and the sole normalized invariant is the character around the cycle. The expectation is a trace of products of independent mean matrices, grouping each adjoining pair of corners first. Collinear pairs also satisfy the bound since $q^2\le a$. The sum of squared coefficients is at most
$$
                4r^\ell+\frac{9u^\ell}{1-2b_2^{k_*g}} .
$$
The higher labels in this bound advance by one, so the largest squared dimension ratio is $16/9$. The estimate also applies to the cycle made of two parallel edges. These bounds multiply over vertex-disjoint components because the further conditioning leaves independent retained variables for those components. Summing over blocks is valid with different further conditionings by the squared norm inequality in each block.

## 4. Counting by cycles of odd labels

Here are the details of the small-graph estimate. Let $Z(z)$ count all unoriented simple cycles weighted by $z^\ell$. Let $Z_{\ge j}$ denote restriction to lengths at least $j$ and $R(z)$ the same count with an extra factor $\ell$. By translations the count of cycles through a fixed vertex is $R(z)/V$. A connected set of $e\ge1$ edges containing a specified vertex has at most $6\cdot30^{e-1}$ choices. Choose a starting edge and use the [rooted tree count](WILSON_MK_WINDOW.md#4-the-sixth-open-kernel-on-the-original-samples) on the edge adjacency graph of maximum degree ten. The same bound holds with parallel edges as the graph's vertices are the distinct bonds. Define
$$
     M(t)=\frac{6y e^{2t}}{1-30y e^t},\qquad M_0=M(0).
$$
This bounds the rooted sum of connected positive-even edge sets with weight $y$ per edge and $e^t$ per incident vertex, since an $e$-edge connected set has at most $e+1$ vertices. Throughout, the term “even” on an edge refers to a positive even representation label.

We bound the sum of weights of **connected supports** by $P_1+P_2+P_3+P_4$ as follows.

1. For an isolated simple cycle use
$$
                P_1=4Z(r)+\frac{9Z(u)}{1-2b_2^{k_*g}} .
$$

2. A support entirely of even edges contains a simple cycle because it has no leaves. Remove such a cycle. Each remaining connected component meets the cycle at a vertex, and distinct components cannot meet the same vertex. Assign each to one of its points of attachment. Thus
$$
                  P_2=Z(y(1+M_0))
$$
suffices after discarding the factor $q^{2v}$. Overcounting purely even simple cycles is harmless.

3. Decompose the odd subgraph into edge-disjoint simple cycles, using any fixed rule. Suppose there is only one such cycle and at least one even edge. Each even component attaches at a vertex of that cycle. Keep $q^2$ at every cycle vertex and put $z=q^2x$. If $n\ge5$ and $\ell=g=4$ the cycle is an elementary square. In that case every attached even component has at least three edges. A single edge would be a chord or create a leaf. For a two-edge path both endpoints must be on the square. Adjacent vertices have no common neighbor, and opposite vertices have only their two neighbors on the square, using edges already occupied. For $n=2$ make no such improvement. Write $C_g$ for the number of cycles of length $g$ and put $M_*=(30y)^2 M_0$ for $n\ge5$, $M_*=M_0$ otherwise. A bound is
$$
     P_3=C_g z^g\big[(1+M_*)^g-1\big]
             + Z_{\ge g+1}(z(1+M_0))-Z_{\ge g+1}(z).
$$

4. Finally suppose at least two odd cycles occur in the decomposition. Form a graph of pieces, one per odd cycle and one per connected component of even edges. Join any two pieces sharing a vertex. This graph is connected and no two even pieces are adjacent. Choose a spanning tree rooted at an odd cycle. Choose $t>0$ such that
$$
             X=x\exp(t+M(t)),\qquad R(X)\le Vt .                    \tag{4}
$$
Then the weight of rooted trees with odd root through a specified vertex is at most $t$ and that of trees with even root through a specified vertex is at most $M(t)$. Here ignore the corner factors. To see this, induct on the tree height. At each vertex of an odd parent the sum for possible odd children is bounded by $t$ and that for even children by $M(t)$. A set of children there costs at most $\exp(t+M(t))$ by ordering and dividing by the factorial, then allowing repeated choices for the upper bound. Distinct actual children have distinct edge sets. Assign each child to one of its common vertices with the parent. This gives (4) at the next height. At an even parent only odd children are allowed, giving the bound $M(t)$ as above. The bounds start at height zero and hold for arbitrary finite trees.

An odd root in the last case must have an odd child or an even child with at least one odd child. For the latter child through a fixed vertex the bound is $M(t)-M_0$, using $e^{(e+1)t}-1$ on a connected set of $e$ edges. Mark one of these children, leaving all others unrestricted. Summing over its attachment vertex on the root contributes the factor $\ell$. Each support in this case is counted with at least two possible odd roots. Restore the factor $q^{2g}$ since $v\ge g$. This proves the bound
$$
               P_4=\tfrac12 q^{2g} R(X)\,[t+M(t)-M_0].
$$
The counting only needs an injection into descriptions for each chosen root. The pieces recover all edges and their parities. Extra decompositions, spanning trees or attachment points only increase the bound.

Summing lists of vertex-disjoint connected components, dividing by the factorial and allowing overlaps in the upper sum, we obtain
$$
                \|G-1\|_2^2\le\eta=
                           \exp(P_1+P_2+P_3+P_4)-1 .                 \tag{5}
$$
The constant Fourier block is exactly one.

## 5. Finite counting and the raw logarithm

For the [numerical evaluation](scripts/wilson_window_cycles.py) let $A$ be the adjacency matrix including parallel edges. The numbers $N_j$ of closed nonbacktracking walks of length $j$ from a fixed root are the diagonal entries of $Q_j(A)$, with $Q_0=1$, $Q_1(x)=x$, $Q_2(x)=x^2-6$ and $Q_j=xQ_{j-1}-5Q_{j-2}$ thereafter. Indeed extending a nonbacktracking walk by one step counts the immediate reversals, with five choices of the penultimate step after each prefix of positive length. Only the same bond in reverse is excluded. The code computes adjacency moments by assigning steps to three axes. With $k$ steps on one axis and $i$ having positive direction the return condition is $2i-k=0\bmod n$.

Each cycle has $2j$ oriented rooted descriptions including for $j=2$. Thus the replay uses $VN_j/(2j)$ up to $j=16$, and $3V5^{j-1}/17$ thereafter by counting nonbacktracking walks. For $R$ it uses $VN_j/2$ and $3V5^{j-1}$ respectively. The first count $C_g$ is exact. For the difference in $P_3$ the two evaluations use the same coefficient bounds so the coefficientwise differences remain upper bounds. All positive geometric denominators and (4) are checked by Arb.

For $N=80$ let $F$ be the log of the last open kernel on the two coarse cuts with their spatial end weights removed. Its mixed part $F_{\rm mix}$ discards the constant and both one-end components in product Haar. The [two-end variance argument](WILSON_WINDOW_GAUGE.md#6-an-estimate-for-the-raw-logarithm) gives
$$
        |\mathbb E L_4|\le2\eta\|F_{\rm mix}\|_2
               \le\eta\sqrt{3V}\,\tfrac12\operatorname{osc}\log f_4 .
$$
Indeed every mixed Fourier support uses at least four edges at the first end on this $5^3$ graph. The sum of single-edge conditional variances at that end therefore dominates four times the mixed squared norm. Changing one endpoint edge affects just one temporal face even for one open step, so its log oscillation is bounded by that of the face weight.

The oscillation can be computed at the two central group elements. A nondecreasing radial function of the quaternion coordinate stays nondecreasing under positive powers and convolution with another such nonnegative function. To see the latter fact, compare $\int f(e\cdot z)g(x\cdot z)\,dz$ at $x,x'$ with $e\cdot x\ge e\cdot x'$ on $S^3$. Reflect $z$ across the hyperplane exchanging $x,x'$. On the half with $(x-x')\cdot z\ge0$ both the difference of the two $g$ values and the difference of $f$ from its reflected value are nonnegative. Pair the two halves. Starting from the original Wilson weight this proves the assertion for $f_4$. The [character enclosures](WILSON_MK_INTERVAL.md#2-enclosing-all-modes-on-each-interval) at arguments $\pm1$ give $\operatorname{osc}\log f_4<4.7$, including the full tail. This proves the first part of (1).

For this opposite pair write $p$ for its joint density and $q$ for the product of its marginals. Since $p=K^w(x,y)^2/z(T)$ the crossed log identity is
$$
 \mathbb E L_0=D(p\Vert q)+D(q\Vert p)
       \ge 8\left(1-\int\sqrt{pq}\right)
       \ge 8\left(1-\frac1{\sqrt{z(T)}}\right).
$$
The first inequality uses $(x-1)\log x\ge4(\sqrt x-1)^2$, by differentiating $\log t-2(t-1)/(t+1)$ at $t=\sqrt x$ and comparing to its value at one. The affinity is a matrix element of $K^w/\sqrt{z(T)}$ on the unit square root of the marginal. At $z(T)\ge1+e^{-2.714}$ the lower bound exceeds $0.2525$. The hypothesis in (1) would instead give a value below $0.252$. This proves the second implication by the same aspect test.

Run `python3 -B scripts/wilson_window_cycles.py` or add `--bits 256` to reproduce the [record](data/wilson_window_cycles.json). The local constants use the existing gauge replay. The new checks concern counting, the full step-four face profile and scalar implications. No estimate on the required signed changes at $b=2.5$ is assumed in the density calculation. Proving one of those additional bounds would give a finite-coefficient lattice gap. Passing to a physical continuum gap would still require a sequence of estimates as the coefficient grows.
