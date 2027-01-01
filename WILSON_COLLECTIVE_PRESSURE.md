# Collective prediction from two replicas of the ordinary Wilson field

31 December 2026 · Conditional proof for review · [Collective argument](WILSON_COLLECTIVE_INTERIOR.md) · [Replica extension](WILSON_REPLICA_EXTENSION.md) · [Separated insertions](WILSON_SEPARATED_INSERTIONS.md) · [Ordinary observation](WILSON_POSTERIOR_RESPONSE.md)

## 1. A replacement for the temporal-pair pressure input

Use the periodic isotropic four-dimensional $SU(2)$ Wilson measure $\mu$ at $b\asymp\log N$ on spatial periods $2N$ and time $N$, $128\mid N$, $S=(2N)^3$, all sectors. Take the same coefficient on the actual even reference cube of side $N\le n_0\le C_{\rm ref}N$. Hold the reference index fixed. Assume the following inputs.

* Use the ordinary and diagonal transfer identities, the short central pressure and strip comparisons of [the translation estimate](WILSON_SEPARATED_INSERTIONS.md#2-a-clock-with-two-free-gaps) and [the layer estimate](WILSON_LAYER_CONCENTRATION.md#4-from-motion-to-concentration). In particular these give the two-free-gap holomorphic estimate there with bounded constant, time reflection positivity, and transfer of box events from reference to test with a bounded factor and a fixed positive power of probability.
* On the **actual reference** assume [the opposite-slab estimate S1](WILSON_LAYER_CONCENTRATION.md#1-the-estimate-and-the-extra-input) with power $1.02$. Thus for every event on two opposite time slabs of half-width $n_0/32$, $P_{\rm ind}(E)\le e^{C(1+u)^{1.02}}P_{\rm joint}(E)+e^{-u}$ for all $u\ge1$. The independent law has the true slab marginals.
* Assume the signed linear source [equation (2)](WILSON_COLLECTIVE_INTERIOR.md#2-inputs-on-the-ordinary-field) for $d_e=W_e-w_e$ on one full temporal step of the test torus and on the stated boxes of diameter $10L$ there. Assume it also on boxes of side $o(N)$ of the reference cube, in particular on the boxes of side $O(N/\log N)$ below. Here $W_e$ is a temporal face half-trace with base spatial edge $e$, and each $w_e\in[-1,1]$ is fixed by orientation. For the reference, the assumed bound must use the same $w_e$ as the test, though the centers used for the final concentration estimates can differ. As in that equation, boundedness extends the small-coefficient log bound $C+C\sum a_e^2$ to all real coefficients by clipping, with changed $C$.

For $O_s=\sqrt{s}(X+Y)+G$ in the common temporal frame of the observed step, use independent standard real Gaussian noise. For every gauge-invariant real Hilbert feature $\Phi$ of the full field with $\|\Phi\|\le1$, the conclusion is
$$
 \boxed{\displaystyle
 \sup_{0\le s\le C_1 N^{-.709}}
   \mathbb E\,\|\mathbb E[\Phi\mid O_s]-\mathbb E\Phi\|^2
                    \le N^{-.00025+o(1)} .}                         \tag{1}
$$
Here $C_1$ is fixed. This is an extension of the conditional shrinking [ordinary observation interval](WILSON_POSTERIOR_WINDOW.md). It estimates the pair and supplementary terms for the posterior laws that actually occur after averaging over histories. It leaves the deterministic pressure [test (3)](WILSON_COLLECTIVE_INTERIOR.md#2-inputs-on-the-ordinary-field) for arbitrary arrays unresolved. In particular this argument does not give the proposed $N^{-.645}$ range there, a fixed positive observation strength or a mass gap.

Two temporal faces at different positions need not share a spatial slice in another coordinate clock. Instead, the two replicas below come from **squaring the likelihood of a history**. Its cost in a probability bound is exponential in $s^4 S$, even though the entropy of the history can be much larger. The required concentration is for scalar spatial sums of squares of cell overlaps. The replicas are ordinary independent fields before the history reweighting.

## 2. Cell observables and rates

Partition each spatial circle into intervals of lengths between $L=\lfloor N^r\rfloor$ and $2L$ with $r=.165$. Put $M=L^3$. As in the [collective argument §§2–3](WILSON_COLLECTIVE_INTERIOR.md#2-inputs-on-the-ordinary-field), allocate spatial edges and squares by their base vertices. Write $d_i$ for the vector of temporal face readings on cell $i$, and $P_{a,h}$ for the fixed finite list of conditional supplementary trial probabilities at location $a$ (edge or square), with outcomes $h$. They are bounded gauge-invariant readings on the single temporal step, including its two ends. A prime denotes a second independent full field. Define
$$
 H_2=S^{-1}\sum_i (d_i\cdot d'_i)^2,\qquad
 H_s=S^{-1}\sum_{a,h}P_{a,h} P'_{a,h}.                            \tag{2}
$$
The subscript $s$ on $H_s$ denotes the supplementary list. It has no dependence on the strength. The concentration estimate we will use for both $H$ is
$$
 \Pr_{\mu^2}\{|H-\mathbb E_{\mu^2}H|>C N^{-\theta}\}
                \le C e^{-c_*N^\ell},\qquad
               \theta=.16425,\quad \ell=.1641 .                    \tag{3}
$$
The margins use the following powers. Write $\lambda=s^2\le C N^{-p}$, $p=1.418$ and $\kappa=3-2p=.164$. Thus $\lambda^2 S=O(N^\kappa)$.

| Quantity | Power of $N$ |
|---|---|
| Cell length $L$ | $r=.165$ |
| Even moment order $a$ | $c=.16745$ |
| Radius including the time filter | $h_0=.16755$ |
| Diagonal motion | $v=.167675$ |
| Distance used in each one-dimensional partition | $d=.1678$ |
| First-difference estimate after summing $O(N)$ increments | $-m$, where $m=.5-1.5d-.5c=.164575$ |

In particular $1.02\ell=.167382<c$, $\kappa<\ell$, and $\kappa<\theta<m$. Proof of (3) occupies §§3–5. Section 6 gives the likelihood comparison and §7 proves (1).

## 3. Separating a reading by three projected partitions

Work first on two independent reference cubes. The ordinary and diagonal transfers, closing translations and strip comparisons pass to the product by tensoring, with fixed changes of constants. The complex displacement bound [equation (4) of the separated insertions argument](WILSON_SEPARATED_INSERTIONS.md#2-a-clock-with-two-free-gaps) applies to readings jointly depending on the two copies. Its proof uses kernel domination on occupied strips and trace Hölder on the free powers. The total occupied length needed here is $O(a N^{h_0})=o(N)$. For S1 on two copies, retain the submeasure of the one-copy independent slab law given by its common part with $e^{C(1+u)^{1.02}}P_{\rm joint}$. Its mass is at least $1-e^{-u}$. Tensor two such submeasures to obtain the product bound with $2C$ and $2e^{-u}$.

Let $a$ be the largest even integer at most $N^c$. Use the [polynomial-reproducing filter](WILSON_SEPARATED_INSERTIONS.md#5-a-time-average-that-reproduces-polynomials) $P=1-A$, with stride **16**, order $q=1000000a$, and $D$ the nearest positive odd integer to $N^{.00010}$. It translates both copies by the same time shift. The support radius is $O(qD)=O(N^{h_0})$, the coefficient norm in $\ell^1$ is $O(\log N)$, and the coefficients of $A$ have variation $O(\log N/D)$ in units of the stride. The filter $P$ kills polynomials of degree below $q$ in the time translation.

Take $a$ marks $P W_j$ centered at one common initial time, with unrestricted repeated spatial centers. Before filtering suppose the real gauge-invariant $W_j$ have sup norms at most $N^2$, time extent at most three ticks either side, and spatial radii $O(L)$. At each spatial coordinate $k$ make a graph on the labels $j$ by joining distances at most $R=\lceil N^d\rceil$ on that one circle. Give each label its three component IDs. We claim
$$
 \left|\mathbb E\prod_{j=1}^a P W_j\right|\le N^{-19a}
         \quad\text{if some triple of IDs occurs only once}.       \tag{4}
$$

Fix such a target. For each $k$ take the entire component of the target in that coordinate. Read in the diagonal height $t+x_k$. At the common time the projected centers of the component are a single cluster with both end gaps greater than $R$, unless the component is everything. Indeed the consecutive gaps inside are at most $R$ and $aR=o(N)$, so the component lifts to an interval on the circle. With no outside label the whole translation preserves the integral. Move each of the three chosen groups in turn by a positive integer $s_k\in[N^v,2N^v]$ along $e_t+e_k$. The group memberships are those of the initial marks. The full filtered widths and all earlier translations are $o(R)$, so the free gaps persist with length at least $R/2$ whenever needed. Every other label misses at least one group. The final time difference of the target from it is the sum over the missed groups of their $s_k$, between $N^v$ and $6N^v$. This leaves free gaps of order $N^v$ on the ordinary time circle around the target.

For completeness, restore each displacement from $q$ integer nodes in its stated interval separated by $N^v/(10q)$, possible since $v>c$. Use the [Taylor and interpolation estimate](WILSON_SEPARATED_INSERTIONS.md#4-restoring-the-translations) at each step with the later translations still zero. The absolute interpolation coefficient sum is at most $C_2^q$. The ratio of displacement to complex disk radius costs $O(N^{v-d})$ at each diagonal move. At a leaf leave all other filters as whole marks and apply the last disk bound to the **unfiltered** target at its moved position. The polynomial of degree $q-1$ cancels under $P$, with ratio $O(N^{h_0-v})$. Including the norm bounds, the errors sum to at most
$$
   C N^{2a+1}(C\log N)^a C_3^{4q}
         \big(N^{-.000125}\big)^q \le N^{-19a}
$$
for large $N$, proving (4). The gaps here are gaps between actual components of the one-dimensional projections. Their spatial spans may be larger than $R$. The counting argument below charges those larger spans.

## 4. Averaging the remaining tuples

Group the cells by consecutive intervals on each spatial axis so each group is a Cartesian product with side comparable to $B=N/\log N$. For example, divide the list of intervals along each axis as evenly as possible into $\lceil 2\log N\rceil$ consecutive lists. Embed one group and its fixed margins at the reference. It has $n\asymp (B/L)^3$ cells. Use their lower corners as centers. For either choice in (2), take respectively
$$
   F_i=M^{-1}(d_i\cdot d'_i)^2
       \quad\text{or}\quad
   F_i=M^{-1}\sum_{a_0\in i,h} P_{a_0,h}P'_{a_0,h}.
$$
Here $a_0$ denotes a supplementary location, distinct from the moment order $a$. We will use $W_i$ equal to a bounded linear combination of a fixed number of time translations and time reflections of $F_i$, fitting time radius three at zero. These marks fit §3 since $\|F_i\|_\infty\le CM\le N^2/C'$ for any fixed $C'$ eventually.

### Multiplicities in the local moment bound

For a tuple of cell indices $i_1,\ldots,i_a$, let $m_i$ count its occurrences of cell $i$. We have
$$
 \left|\mathbb E\prod_{j=1}^a P W_{i_j}\right|
                 \le (C\log N)^a\prod_{i:m_i>0}m_i! .              \tag{5}
$$
For supplementary readings boundedness suffices. For the squares expand the filters and finite linear combinations, at total absolute cost $(C\log N)^a$. Condition on the primed field. Each unprimed factor before squaring is a linear form $X$ in temporal faces with coefficient norm at most $C$, by the $M^{-1/2}$ normalization. Choose one such form $X_i$ on each distinct cell occurring. Their face slots are disjoint even with different time shifts or reflections, by allocation of the base edge. All used slots are in a single box of side $O(B)$. The signed source and independent standard normals give
$$
  \mathbb E\exp(\delta\sum_i X_i^2)\le C^{1+\#\{i:m_i>0\}}
$$
for a fixed small $\delta>0$. Indeed the squared norm of the random linearized coefficients is at most $C\delta$ times the sum of the independent normal squares. This bound holds uniformly in the primed field. Within a cell, the product of $m_i$ nonnegative squares is at most the average of their $m_i$-th powers. Apply this separately over cells and bound $|X_i|^{2m_i}$ by $m_i!\,\delta^{-m_i}e^{\delta X_i^2}$. This proves (5).

### Counting the component triples

Write $\rho=R/B=N^{d-1+o(1)}$. Choose the $a$ cell indices independently and uniformly in this group, which normalizes the tuple count by $n^a$. For the three one-dimensional partitions from §3 let their common refinement have $g$ classes, of sizes $b_1,\ldots,b_g$. If no triple is unique, every $b_j\ge2$ and $g\le a/2$. Denote by $g_k$ the number of classes of partition $k$ and put $z_k=g-g_k$.

There are at most $2^a a^{a-g}$ choices for the refinement with $g$ classes, by selecting a representative of each class and assigning the remaining labels to representatives. For fixed refinement, there are at most $2^g g^{z_k}$ choices for partition $k$ with $g_k$ classes by the same argument on its $g$ objects. In each such coordinate partition, a class containing $u$ labels has all its coordinates within $uR$ of the coordinate of its first label, since it is connected. Conditional on that first coordinate, the chance of this restriction for the other $u-1$ labels is at most $(C u\rho)^{u-1}$. The grid has spacing at least $L$, with $R\ge L$ and comparable counts along each axis. For a fixed partition the members of different classes are disjoint, and the three coordinate lists are independent under uniform sampling of cells. Thus these necessary restrictions multiply, without imposing any lower bounds on distances between classes.

For $u\ge2$, $u^{u-1}\le C^u a^{u-2}$. Multiplying over classes of partition $k$ gives a probability bound
$$
 C^a a^{a-2g+2z_k}\rho^{a-g+z_k}.
$$
Also the repeated-cell partition refines the common refinement, hence $\prod_i m_i!\le\prod_j b_j!\le C^a a^{a-2g}$, using $b^2\le C^b$ for $b\ge2$. Combining this weight, the partition counts and the probabilities yields the following upper bound on the normalized tuple count weighted by $\prod_i m_i!$ for fixed $g,z_1,z_2,z_3$,
$$
 C^a\,a^{a-g+4(a-2g)}\rho^{3(a-g)}
                        \prod_{k=1}^3(a^3\rho)^{z_k}.             \tag{6}
$$
This estimate uses the multiplicity weight on tuples with the specified **actual** partitions before enlarging each probability to its necessary within-class restrictions. Put $j=a/2-g$. Relative to $a^{a/2}\rho^{3a/2}$ the powers outside the product in (6) contribute $(a^9\rho^3)^j$. Both $a^3\rho$ and $a^9\rho^3$ tend to zero, since $3c+d=.67015<1$. Sum over the parameters to bound the total weighted fraction by $C^a(a\rho^3)^{a/2}$.

For $Y=n^{-1}\sum_i W_i$, expand the even moment of $P Y$. Tuples with a unique triple use (4), and the others use (5)–(6). Taking roots gives
$$
             \|P Y\|_a\le N^{c/2-3(1-d)/2+o(1)}.                 \tag{7}
$$
There is no loss of $a$ from the ordinary one-cell $L^a$ norm. The spacing and counting here allow unequal cell sizes.

## 5. Recovering motion and concentration

Suppose first the $W_i$ are odd about time zero. Let $Y'=\tau_{16}Y$ and $g_t(x)=\operatorname{sgn}(x)\mathbf1_{\{|x|>t\}}$. Reflection about time eight sends $g_t(Y)$ to $-g_t(Y')$. The two supports fit in opposite halves including the other periodic wall. Time reflection positivity gives $\mathbb E g_t(Y)g_t(Y')\le0$. The [threshold argument](WILSON_REPLICA_EXTENSION.md#reflection-with-a-threshold) uses the pointwise inequality
$$
  \mathbf1_{\{|x|>3t\}}\le
      2\mathbf1_{\{|x-y|>2t\}}+g_t(x)g_t(y).
$$
A negative product forces $|x-y|>2t$, and if $|x|>3t$ with $|x-y|\le2t$ the product is positive. Integrating with $a t^{a-1}dt$ after expectation gives
$$
 \|Y\|_a\le \tfrac32\,2^{1/a}\|Y-Y'\|_a,\qquad
 \|Y-Y'\|_a\le 2\|P Y\|_a+C(\log N/D)\|Y\|_a .
$$
The last term follows from the variation of $A$ and translation invariance. Absorb it to bound $\|Y\|_a$ by a constant times (7).

Let $C_j$ be the average of the original $F_i$ translated to time $j$. Split $F_i$ into even and odd parts about time zero. Apply the last estimate to its odd part and to $\tau_2 F_{i,\rm even}-\tau_{-2}F_{i,\rm even}$, both odd with time radii at most three. The triangle inequality and translations give the bound (7) up to a constant for $\|C_4-C_0\|_a$. Thus for $l$ the multiple of four nearest $n_0/2$,
$$
 \|C_l-C_0\|_a\le N^{-m+o(1)},\qquad
 m=\tfrac12-\tfrac32 d-\tfrac12 c=.164575.
$$
In this step the reflection stride and the displacement of the first difference are fixed because the observables occupy only one step in **time**. The growing spatial sizes enter the component partitions.

Since $\theta<m$, the probability of a difference greater than $N^{-\theta}$ is at most $e^{-c_*N^c\log N}$ by Markov. The two supports fit S1. Apply the product form of S1 from §3 with $u=N^\ell$ to get probability at most $C e^{-c_* N^\ell}$ under independent copies, since $1.02\ell<c$. If one value exceeds a median of $C_0$ by the threshold and the other is at or below the median then this event occurs. The independent probability of the second condition is at least $1/2$. Reversing the inequalities gives the corresponding lower tail bound.

Transfer this median estimate for the group to the test torus using the [single-box strip comparisons](WILSON_LOOP_CONCENTRATION.md#3-from-increments-to-concentration) on the two-copy field. All projections of the event fit in width $O(B)=o(N)$ and the number of period changes is bounded at fixed reference. This preserves a bound $C e^{-c_*N^\ell}$ with changed constants. Since the averages have sup norm at most $CM$, integration permits recentering at the test expectations with a constant change of threshold. There are $O((\log N)^3)$ groups, and the sum of their weights $Mn/S$ is bounded. A union bound and linear recombination give (3).

## 6. Paying for the history by a replica likelihood

Use the enlarged discrete record, wall set $\mathcal B$ and deterministic time placement of [the collective argument §3](WILSON_COLLECTIVE_INTERIOR.md#3-a-sparse-design-and-how-much-it-reveals-about-all-the-walls). In particular the interior laws are conditionally independent across cells given $\mathcal B$, and each cell reads only its own interior and the walls. The primary proposals at each edge have probability $2(256s)^2$ and sign mean $(1+W_e)/32$. Supplementary trials have probabilities $O(\lambda^2)$ and a fixed finite outcome list. The design masks are included.

Fix any deterministic subset of cells already read. Let $\nu$ be the reference law of this history, using the same independent masks, the primary sign means $(1+w_e)/32$, and the uniform distribution on each accepted supplementary trial's finite alphabet. Write $L_U(y)$ for the likelihood at full field $U$ relative to $\nu$, $L_{\mathcal B}(y)=\mathbb E_\mu[L_U(y)\mid\mathcal B]$ and $r_y=\mathbb E_\mu L_U(y)$. The history law is $r_y\,d\nu(y)$. Given the history let $Q_y$ be the law with density $L_{\mathcal B}(y)/r_y$ relative to $\mu$. Thus $Q_y$ first draws the posterior walls and then restores the ordinary conditional interior laws.

For two ordinary fields put $R(U,U')=\int L_U(y)L_{U'}(y)d\nu(y)$. We claim
$$
                  \|R\|_{L^2(\mu^2)}\le e^{C+C\lambda^2 S}.         \tag{8}
$$
Indeed the primary likelihood is a product of $1+\xi_e d_e$ with independent reference coefficients of mean zero and variance $v_e\le C\lambda$, including the probability of the proposal and setting $\xi_e=0$ on unproposed edges. Hence the primary part of $R$ is the product of $1+v_e d_e d'_e$. A supplementary proposal contributes a factor at most $1+C\lambda^2$ since the reference probabilities conditional on proposal are bounded below and it is proposed only with probability $O(\lambda^2)$. The conditional channel noises and the masks are independent across trials. Consequently
$$
     R\le \exp\big(C\lambda^2 S+\sum_{e\ \mathrm{read}}v_e d_e d'_e\big).
$$
Conditioning on the primed field, the squared coefficient sum of $2v_e d'_e$ is $O(\lambda^2 S)$. The signed linear source on the observed step proves (8).

For $0<\delta<1$ the event $r_y<\delta$ has history probability at most $\delta$. On its complement the density of the averaged law of two independent $Q_y$ samples, restricted to those histories, is bounded by
$$
 \int_{\{r_y\ge\delta\}}\frac{L_{\mathcal B}(y)L_{\mathcal B'}(y)}{r_y}\,d\nu(y)
       \le \delta^{-1}\mathbb E_{\mu^2}[R(U,U')\mid\mathcal B,\mathcal B'] .
$$
The right side has $L^2(\mu^2)$ norm at most $\delta^{-1} e^{C+C\lambda^2 S}$ by conditional Jensen. For either statistic $H$ of (2), Cauchy–Schwarz on the exceptional event of (3) and the deterministic bound $|H|\le CM$ give
$$
 \begin{aligned}
 \mathbb E_y\,\mathbb E_{Q_y^2}|H-\mathbb E_{\mu^2}H|
  &\le C N^{-\theta}
      +CM\big(\delta+\delta^{-1}e^{C+C\lambda^2 S-c_*N^\ell}\big)\\
  &\le C' N^{-\theta}.                                             \tag{9}
 \end{aligned}
$$
In the first line $c_*$ can be reduced. Use $\delta=N^{-10}$ and $\ell>\kappa$ in the second. All these bounds are uniform in the deterministic subset. They apply also to each stage of the independent random order of cells, by first fixing the order.

For any real $|f|\le1$ define $\bar f_y=f-\mathbb E_{Q_y}f$. For a fixed history there is an exact identity
$$
 \sum_i\|\operatorname{Cov}_{Q_y}(f,d_i d_i^\top)\|_{\rm HS}^2
   =S\,\mathbb E_{Q_y^2}
      [\bar f_y(U)\bar f_y(U')(H_2-\mathbb E_{\mu^2}H_2)] .
$$
The subtraction is allowed because the two samples are independent given the history and $\bar f_y$ is centered. The same formula with $H_s$ holds for the sum of squared covariances with $P_{a,h}$. Thus
$$
 \boxed{\displaystyle
 \mathbb E_y\left[
  \sum_i\|\operatorname{Cov}_{Q_y}(f,d_i d_i^\top)\|_{\rm HS}^2+
  \sum_{a,h}|\operatorname{Cov}_{Q_y}(f,P_{a,h})|^2\right]
                         \le C S N^{-\theta}.}                    \tag{10}
$$
The estimate allows history-dependent $f$ in this display. In prediction we use it for a fixed bounded function of the walls. The interior restoration costs nothing in (8)–(10) because it acts by conditional expectation on the two-replica likelihood.

## 7. Closing the observation estimate

Here are the substitutions in [the collective prediction proof §§3–5](WILSON_COLLECTIVE_INTERIOR.md#5-the-collective-signal-in-all-cells). Only its use of the two pressure tests in equation (7) there is replaced. In the following $D_y=D(Q_y\Vert\mu)$ and
$$
 I_* = 1+(\lambda S/L+\lambda^2 S L^2)\log(2+b).
$$
For the selected wall placement, [equations (4)–(5) there](WILSON_COLLECTIVE_INTERIOR.md#simultaneous-wall-estimates) give $\mathbb E_y D_y\le C I_*$ by data processing from the entire record. The placement uses the signed source in one box, the finite link boundary information bound and averaging over $L$ possible times. The orders here meet $L=o(N)$ and $\lambda M=o(1)$.

For a scalar wall feature the sum over possible unread cells of the squared gains from reading one cell uses the restored law $Q_y$. Conditional on the walls, the unread cells are independent of the past. The primary likelihood expansion in distinct signs and the lower bounds on the conditional output probabilities give weights $(C\lambda)^k e^{C\lambda M}$ for tensors of degree $k$. A single supplementary trial adds the factor $C\lambda^2$. To make explicit which estimates are needed, the following are bounds on the expected sum at any stage, before dividing by the number of unread cells.

| Contribution | Bound up to constants |
|---|---|
| Primary degree one, by the signed source and [equation (6)](WILSON_COLLECTIVE_INTERIOR.md#linear-directions-and-individual-cells) | $\lambda I_*$ |
| Primary degree two and supplementary alone, by (10) | $\lambda^2 S N^{-\theta}$ |
| Primary degree at least three, by [equation (8)](WILSON_COLLECTIVE_INTERIOR.md#third-and-higher-tensor-moments) | $\lambda^3(S\sqrt M+M^2 I_*)$ |
| One supplementary with positive primary degree, by [equation (9)](WILSON_COLLECTIVE_INTERIOR.md#a-mixed-trial-and-edge-tensor) | $\lambda^3(S+M I_*)$ |
| At least two supplementary trials in the candidate cell | $\lambda^4 S M$ |

The two high-degree sums converge geometrically since $\lambda M=o(1)$. The estimates can extend nonnegative sums to all cells under the same $Q_y$. The next cell is uniform among the unread ones. Orthogonality of successive conditional mean increments therefore costs the harmonic sum $O(\log(2S))$. The [same argument for Hilbert features and interior residuals](WILSON_COLLECTIVE_INTERIOR.md#returning-to-a-full-field-feature) uses the positive arcsine kernel for wall features, then the centered product-channel bound $C\lambda M$ given the walls. The finite-channel comparison on the original one-step observation costs $C S s^5$ for the discarded designs. This gives
$$
 V_\Phi(O_s)\le C\left[
      S s^5+\lambda M+\log(2S)\left\{
       \lambda I_*+\lambda^2 S N^{-\theta}
                    +\lambda^3 S\sqrt M+\lambda^4 S M\right\}\right]. \tag{11}
$$
At $r=.165$ and $p=1.418$, the powers of $N$ in order, expanding $I_*$ and omitting logarithms, are
$$
 -.545,\quad -.923,\quad -1.418,\quad -.001,\quad
 -.924,\quad -.00025,\quad -1.0065,\quad -2.177 .
$$
This proves (1). In particular the [ordinary fixed-prior response identity](WILSON_POSTERIOR_RESPONSE.md#2-a-fixed-prior-identity) bounds the corresponding integrated response for the unit opposite-cut row in this interval.

### Remaining limitation

The averaging argument requires an exceptional probability small enough to survive the likelihood cost in (8). In the exponent choices above one needs $\kappa<\ell$, $1.02\ell<c$, $c<d$, and $\kappa<\theta<.5-1.5d-.5c$. Even with the margins sent to zero, these conditions force $\kappa<.5/(1+2\cdot1.02)$. This is a restriction of this proof. The deterministic pressure estimate for temporal pairs would have different consequences, and has not been derived here. The opposite-slab and signed-source hypotheses are also external inputs. No estimate on the remainder of the observation interval follows.

## 8. Smaller source input and two applications on other shapes

The signed-source assumptions on the **test** can be omitted in (1) if we retain the reference-box signed source and the stated strip comparisons for boxes of side $O(N/\log N)$. The estimate also works on a comparable rectangular test geometry with even spatial periods comparable to $N$, $S$ its spatial volume, and time comparable to $N$, if those same comparisons hold from the reference to that geometry. Only the reference uses diagonal shifts and S1. The temporal direction of a mark can be reversed by reflection. The test needs the ordinary Wilson action, gauge symmetry and box estimates used for the discrete comparison. Here are the details of the changed source constants.

For $X=\sum a_e d_e$ supported on one such small test box, the signed reference source implies $\Pr_{\rm ref}(|X|>x)\le C e^{-c_*x^2/\sum a_e^2}$. Apply strip comparison to obtain the same form on the test with changed constants. Integrating gives the log bound $C+C\sum a_e^2$ on this box. For instance one first integrates $\exp(c' X^2/\sum a_e^2)$ for sufficiently small $c'$ and uses the scalar quadratic inequality. This covers every wall box. Cover the full observation layer by $O((\log N)^3)$ groups and use ordinary Hölder to obtain
$$
   \log\mathbb E_\mu e^{\sum a_e d_e}
               \le C+A\sum a_e^2,\qquad A=C(1+\log N)^3 .            \tag{12}
$$
The same holds for a fixed number of separate layers by Hölder with a fixed further factor. The reference moment estimates in §4 still use a fixed constant. In §6 replace $\lambda^2 S$ by $A\lambda^2 S$ in the exponent in (8)–(9), harmless as $\ell>\kappa$. The one-box wall costs and $I_*$ stay unchanged.

For precision, the two directional bounds in [equation (6) of the collective argument](WILSON_COLLECTIVE_INTERIOR.md#linear-directions-and-individual-cells) now acquire a factor $A$ by applying Gaussian linearization to the vector $d/\sqrt A$. This also gives a factor $A$ in its mixed bound (9). For the remaining third-order bound fix the primed full field and set $u_i=|d_i\cdot d'_i|\le CM$. For any subset $J$ of cells, (12) gives
$$
 \mathbb E_\mu\exp\big(c_*\sum_{i\in J}u_i^2/(AM)\big)\le C e^{C|J|}.
$$
The scalar estimate
$$
 e^{c' u_i^3/(A M^2)}-1
       \le C\sqrt{A/M}\,e^{c_*u_i^2/(AM)}
$$
follows by $e^x-1\le x e^x$, $u_i/M\le C$ and absorption of the cubic power of $u_i/\sqrt{AM}$ in the remaining exponential, with $c'$ small. Expanding the resulting product over subsets and using entropy at cost $2D_y$ gives
$$
 \mathbb E_{Q_y^2}\sum_i u_i^3
        \le C\big(A^{3/2} S\sqrt M + A M^2(1+D_y)\big).
$$
Multiplication by $(CM)^{k-3}$ treats the terms of degree $k\ge3$. Thus only powers of $\log N$ are lost in (11).

### Shorter periodic strip comparison

For the test ring of spatial sides $2N$ and time $N/4$, the [shorter-strip trace hypothesis](WILSON_MIDPOINT_WINDOWS.md#1-result-and-exact-hypotheses) $z(N/8)=O(1)$ supplies the last length change in addition to the reference short pressure. First change the spatial periods to $2N$ at the reference time. Next reduce the time period to $3N/8$ in boundedly many ratios at most $4/3$, so each auxiliary length $2t-s$ in the [strip comparison](WILSON_LOOP_CONCENTRATION.md#3-from-increments-to-concentration) is at least $N/4$ for time changes before the last. In the last change from $s=3N/8$ to $t=N/4$ it is $N/8$ on exactly those spatial sides. All these steps accommodate supports of side $O(N/\log N)$. The preceding result therefore applies to the bounded gauge-invariant feature $\chi_x\beta_y$ of [the strip argument §3](WILSON_MIDPOINT_WINDOWS.md#3-the-initial-interval-uses-one-bounded-feature). By its equations (5) and (7), the whole left-end mutual information in that strip tends to zero through $s\le C_1N^{-.709}$ under these assumptions.

### Two simultaneous outward steps

The same conclusion (1) holds for concatenated independent Gaussian observations of a fixed number of temporal steps with pairwise circular distances at least $12L$. They may be taken with either time orientation. To see this, index cells also by their step. Their four-dimensional interior boxes are disjoint with collars, so the common exterior gives conditional independence exactly as before. One may choose the favorable temporal placement for each layer separately since each box's conditional law given the common exterior equals its law given the entire complement of that box. The estimates of the individual wall moments therefore do not depend on the other placements. Their sum costs a fixed factor. Fresh Haar frame changes on the first cuts of different steps act independently and leave the gauge-invariant feature unchanged. The proposal design and likelihood argument apply to the disjoint union, using (12) over all the chosen layers.

For (10) one needs only the sums in (2) **within each layer**, since the revelation order is over individual cells and steps. The event bound (3) for their sum follows by translation, time reflection and a fixed union bound. It requires no independence of the layers in the prior. In particular this applies to the two steps of [the radial observation experiment](WILSON_RADIAL_OBSERVATION.md#1-what-can-be-proved-on-the-original-measure) on an even cube whenever the reference and strip inputs here hold at that scale. Both time separations there are of order the refinement at fixed retained physical size. With these additional assumptions its initial interval can extend to $s_-=C_1N^{-.709}$ with error $N^{-.00025+o(1)}$. This substitution makes no change to the far-end bound there.
