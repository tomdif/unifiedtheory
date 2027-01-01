# A collective Wilson observation bound through ordinary quadratic moments

31 December 2026 · Conditional analysis for review · [Product comparison](WILSON_INTERIOR_PATCH_PRODUCT.md) · [Ordinary posterior](WILSON_POSTERIOR_RESPONSE.md) · [Strip comparison](WILSON_MIDPOINT_WINDOWS.md) · [Transfer worker](wilson_swarm/results/transfer-20261231T145756905631Z.md) · [Checks](scripts/check_wilson_collective_interior.py) · [Record](data/wilson_collective_interior.json)

## 1. Result and what is missing

Consider the ordinary four-dimensional $SU(2)$ Wilson field $\mathcal U$ with law $\mu$, spatial periods $2N$, time $n_t\asymp N$, all sectors, $b\asymp\log N$ in half-trace units and $S=(2N)^3$. Observe $O_s=\sqrt s(X+Y)+G$ on a single temporal step in the common frame, with independent standard Gaussian coordinates. For any gauge-invariant Hilbert feature $\Phi$ of the **whole field**, $\|\Phi\|\le1$, put
$$
 V_\Phi(O_s)=\mathbb E\|\mathbb E[\Phi\mid O_s]-\mathbb E\Phi\|^2.
$$
In particular this applies to the neutral sector and to the unit opposite-cut row $\Psi$. The prior remains the ordinary periodic law throughout.

This note estimates what the observations can learn **about the common walls themselves**. The calculation isolates two kinds of deterministic pressure tests on the ordinary field. They involve quadratic forms of temporal plaquettes within a spatial cell and a fixed list of readings on at most one spatial square and its time translate. No posterior, terminal feature or random wall appears in those tests. For equal cells one can test just a single repeated pattern on the four-torus.

Let $L$ be a large integer with $L=o(N)$, put $M=L^3$ and $\lambda=s^2$. Use the signed linear source (2) and the nonnegative pressure excess $\Delta_L$ defined in (3) below. Write $I_*=1+(\lambda S/L+\lambda^2 S L^2)\log(2+b)$. For $\lambda M$ sufficiently small the estimate is
$$
 \boxed{\displaystyle
 \sup_\Phi V_\Phi(O_s)\le C\left[
     S s^5+\lambda M+
    \log(2S)\big\{\lambda I_*+\lambda^2 M\Delta_L+
                   \lambda^3 S\sqrt M+\lambda^4 SM\big\}\right].}   \tag{1}
$$
In particular the following numbers concern the **full ordinary observation**.

* At $s\le C_1 N^{-.645}$ and $L\asymp N^{.425}$, all terms independent of $\Delta_L$ are $O(N^{-.005+o(1)})$. It suffices that $\Delta_L=o(N^{1.305}/\log N)$. A bounded pressure excess gives a power bound.
* More generally at $s\le C_1N^{-p/2}$ one can take $p>9/7$ arbitrarily close to $9/7$ under bounded pressure excess at the chosen scale. The detailed constraints are in §7.

These are new conditional ranges with a different input from the [replica interval](WILSON_POSTERIOR_WINDOW.md). The required pressure estimate has **not** been established here for temporal plaquette pairs. The [transfer worker's quadratic estimate](wilson_swarm/results/transfer-20261231T145756905631Z.md) is for a vector of spatial faces on a cut. A general pair of temporal faces on one step need not sit in a common spatial slice of another coordinate clock. That estimate cannot simply be substituted. No quantitative opposite-slab comparison is used in deriving (1). In the absence of the new pressure estimate, (1) gives a necessary deterministic pressure excess for appreciable prediction in the specified window. It gives no fixed positive coupling bound for the full signal and no gap theorem.

## 2. Inputs on the ordinary field

Let $W_e=X_e\cdot Y_e$ be the temporal face half-trace with base at spatial edge $e$ on the observed step, and $d_e=W_e-w_e$ with deterministic $w_e\in[-1,1]$ constant for each orientation. Use the translated version at other steps. Assume
$$
       \log\mathbb E_\mu e^{\sum a_e d_e}\le C+C\sum a_e^2
                         \qquad (|a_e|\le c_0) .                    \tag{2}
$$
Use this on the whole observed step, and separately on the temporal faces in any single box of spatial and temporal diameters at most $10L$ at any translation. Constants may depend on the fixed reference. By bounding the discarded large coefficients at cost $2\sum_{|a_e|>c_0}|a_e|\le (2/c_0)\sum a_e^2$, (2) extends to all real coefficients. The [ordinary source argument](WILSON_PLAQUETTE_SOURCE_ENTROPY.md) uses further hypotheses to obtain bounds of this form. Here (2) is an input on the actual shape.

Partition the three spatial circles into intervals of lengths between $L$ and $2L$. Assign a spatial edge or square to the cell of its base vertex. Write $d_i$ for the resulting subvector on cell $i$ and $m$ for the number of cells, so $m\asymp S/M$ and $|d_i|^2\le C M$. We use two kinds of centered readings.

1. For real symmetric matrices $A_i$ on these subvectors with $\|A_i\|_{\rm op}\le1$, let $P=\sum_i d_i^\top A_i d_i$, with $J(P)=\sum_i\|A_i\|_{\rm HS}^2$.
2. Use the supplementary sign trials of §3 at their eligible locations $a$, with finite outcome probabilities $P_{a,h}(\mathcal U)$. Take $P=\sum_{a,h}c_{a,h}P_{a,h}$, $|c_{a,h}|\le1$, and $J(P)=\sum_{a,h}c_{a,h}^2$. Each location has a fixed finite number of probabilities. None of these probabilities is an estimated posterior quantity.

The test family in the second case is fixed by the finite Haar integrations in §3. The supremum below is over both classes separately, and the cost is for the displayed representation. For fixed constants $a_0>0$ and $C_0<\infty$ define
$$
 \Delta_L=\sup_{P,\ |t|\le a_0/M}
    \left\{\log\mathbb E_\mu e^{t(P-\mathbb E_\mu P)}
                     - C_0 M t^2 J(P)\right\}.                      \tag{3}
$$
This is nonnegative by $t=0$. The statistic includes all cross terms **within** a block. The constants in (1) may depend on $a_0,C_0$ and those of (2). Section 6 reduces the family to repeated patterns when divisibility permits.

## 3. A sparse design and how much it reveals about all the walls

### The finite channels

By [the Gaussian-to-sign comparison and degree-four reduction](WILSON_INTERIOR_PATCH_PRODUCT.md#8-refining-the-weak-intervals-by-conditioning-on-separated-boxes), for $s$ sufficiently small it suffices, up to $C S s^5$ in prediction, to reveal the following independent channels given the field. Include all proposal masks, independent of the field and independent across trials.

* At each spatial edge on the step use a Bernoulli proposal of probability $2(256s)^2$. On acceptance supply a sign with conditional mean $(1+W_e)/32$.
* Use a supplementary proposal at each edge and at each elementary spatial square with probability at most $C s^4$. Each accepted trial supplies all label choices of its type with independent randomness for the different choices.

For an edge, the supplementary choices are all degree-four multi-indices $\alpha$ in four coordinates. Give a sign of mean $(|X_e+Y_e|/4)^4\int_{S^3}u^\alpha\,d\sigma(u)$. For a square they are the choices of one real coordinate on each of its four edges. On each choice use independent Haar vertex gauges on this square. Give conditionally independent signs of means given by these coordinates of the transformed $(X_e+Y_e)/4$, integrating out those gauges. Use the originally oriented positive edge slots. Each trial probability $P_{a,h}$, including products over the label choices, is a gauge-invariant polynomial in the original links with a fixed positive lower bound for each possible outcome. This follows by expanding the finite products, since all the individual sign means have modulus at most $1/2$. The full list can be large, but its size is independent of the mesh.

For this application one needs just the Bernoulli proposals of the cited argument, before its Poisson enlargement. To recall why, the independent degree labels in that comparison have activity $O(s)$ per edge and degree-$j$ probability $O_j(s^j)$. Discard connected components of total degree at least five at total probability $O(Ss^5)$. On the retained graph, leaf gauge averaging reduces tree labels to the listed single-edge signs or fair coins. A cycle must be a square of four degree-one labels. After the degree-two and degree-four masks have been generated, the remaining eligible degree-one indicators are independent of one another at probabilities $O(s)$. Greedily accepting disjoint all-active squares is dominated by independent proposals of probability $O(s^4)$, since prior rejections impose decreasing events on the unfixed bits. Every such square is accepted on the retained designs. The thinning uses only design randomness. Granting the field on the discarded designs costs at most their probability for a norm-one feature. This gives the stated comparison for a general $n_t\asymp N$, since the design graph is spatial.

Write $Y_i^{\rm obs}$ for the collected outcomes including masks allocated to one cell, and $\mathcal Y$ for their list. The second cut $Y$ and this discrete record are distinct.

### Simultaneous wall estimates

Erode each spatial cell by a fixed collar of at least four sites. Take inside it a box of temporal length $4L$ centered at an offset $u\in\{0,\ldots,L-1\}$ relative to the observed step. Use as interior the links with both endpoints in the eroded box and let $B$ be the common exterior of all interiors. No face meets two interiors. Each record $Y_i^{\rm obs}$ reads only its own interior and $B$. The interiors and the output cells are therefore conditionally independent across cells given $B$.

With $m_i=\mathbb E_\mu[d_i\mid B]$ and $C_i=\mathbb E_\mu[d_i d_i^\top\mid B]$ there is one deterministic placement $u$ with
$$
 \mathbb E\sum_i |m_i|^2\le C S \log(2+b)/L,\qquad
 \mathbb E\sum_i\operatorname{tr}(C_i^2)\le C S L^2\log(2+b).
                                                                    \tag{4}
$$
Here is the adaptation of the [transfer worker's §3](wilson_swarm/results/transfer-20261231T145756905631Z.md) and [finite boundary estimate](WILSON_BOUNDARY_RECORD_GAIN.md#2-a-finite-boundary-estimate-and-a-time-shift). For one fixed box $I$ the information with its exterior costs at most $C L^3\log(2+b)$ by rounding the exterior links of crossing plaquettes at mesh $1/b$. The label costs this many nats, and at fixed label the change of the log interior density is at most $C L^3$ from the bounded face derivatives, including normalization. Conditional laws given the full complement and the common exterior agree. Moving the placement back to this box gives $L$ candidate observed steps by time translation.

For wholly interior faces the squared conditional mean of their entire vector summed over these steps costs $O(L^3\log(2+b))$ in expectation. Use (2) with coefficients a small multiple of the conditional mean in the entropy inequality at each fixed exterior. For the second moments choose one unit direction per step. The exponential moment of a small constant times the sum of their squared projections has logarithm at most $C+C L$ by Gaussian linearization in (2), since the face lists at different steps are disjoint. At each fixed exterior choose maximizing directions for the conditional second-moment matrices. Entropy again bounds the expected sum over the steps of their operator norms by $C L^3\log(2+b)$. The $O(L^2)$ fringe entries on each step add $O(L^2)$ to each cost, allowing a factor two for the mixed block in the operator estimate. Since $\operatorname{tr}C_i\le CM$, $\operatorname{tr}(C_i^2)\le CM\|C_i\|_{\rm op}$. Average the normalized costs over placements and select a common placement giving (4).

### Entropy of the wall history

For the primary signs take as reference their product with means $m_e^0=(1+w_e)/32$, keeping their masks. Each likelihood relative to the reference is
$$
         1+\xi_e d_e,\qquad
         \xi_e={\bf1}_{\rm proposed}\,\frac{\sigma_e}{32(1+\sigma_e m_e^0)} .
$$
Under the reference the $\xi_e$ are independent and centered even given the masks, with second moments $O(\lambda)$ before conditioning on the masks. Thus the mean-square likelihood discrepancy on one cell given $B$ is bounded by
$$
     C\lambda |m_i|^2+
     \sum_{k\ge2}(C\lambda)^k
                 \|\mathbb E_\mu[d_i^{\otimes k}\mid B]\|^2 .
$$
This follows by expanding in distinct subsets. Using two independent conditional samples of $d_i$, the tensor norm squared is the conditional mean of their inner product to the power $k$, bounded by $(CM)^{k-2}\operatorname{tr}(C_i^2)$ for $k\ge2$. Relative entropy is bounded by the mean-square discrepancy. Sum over cells by conditional independence and charge the supplementary outcomes by their bounded alphabet entropy times their proposal probabilities. The masks add no information about the field. By (4),
$$
            I(B;\mathcal Y)\le C(\lambda S/L+
                            \lambda^2 S L^2)\log(2+b)\le C I_* .    \tag{5}
$$
This cost can be much smaller than the entropy of the history about the entire microscopic field.

## 4. Four deterministic estimates for arbitrary reweightings

Let $Q\ll\mu$ have entropy $D=D(Q\Vert\mu)$, and let $f$ be a real reading with $|f|\le1$. The letter $Q$ in this section denotes a law, not a transfer. A covariance of $f$ with a matrix or a tensor is taken entry by entry. All squared tensor norms use counting measure on ordered tuples.

### Linear directions and individual cells

The linear source (2) and the entropy inequality imply
$$
 \sum_i\|\operatorname{Cov}_Q(f,d_i)\|^2\le C(1+D),\qquad
 \sum_i\|\mathbb E_Q d_i d_i^\top\|_{\rm op}\le C(m+D).             \tag{6}
$$
For the first bound apply the exponential square estimate to an arbitrary unit linear combination of the full vector, then use scalar Cauchy–Schwarz and duality. For the second choose a maximizing unit direction on each cell. A small constant times the sum of the squared projections has log moment at most $C+C m$ under $\mu$ by the same Gaussian linearization as in §3. These arguments allow the test directions to depend on $Q$.

### The two pressure tests

We claim
$$
 \sum_i\|\operatorname{Cov}_Q(f,d_i d_i^\top)\|_{\rm HS}^2+
 \sum_{a,h}|\operatorname{Cov}_Q(f,P_{a,h})|^2
                   \le C M(1+D+\Delta_L).                         \tag{7}
$$
Write $H_i=\operatorname{Cov}_Q(f,d_i d_i^\top)$. For any list of orthonormal vectors drawn from their separate eigenbases, the sum of the absolute associated eigenvalues is at most twice the sum of the corresponding second moments under $Q$. Gaussian linearization under $\mu$ and entropy bound this by $C(r+1+D)$ for a list of length $r$. Select only eigenvalues of absolute value above a sufficiently large fixed $K$. The count term can be absorbed, so the sum of their squares costs $C M(1+D)$ using $|d_i|^2\le CM$.

For the remaining eigenvalues write $H_i^{\rm lo}$ for that part and set $A_i=H_i^{\rm lo}/K$. In the first pressure test let $T=\sum_i\|H_i^{\rm lo}\|_{\rm HS}^2$. Then
$$
 tT/K=\mathbb E_Q[(f-\mathbb E_Q f)t(P-\mathbb E_\mu P)]
     \le 2[D+\log 2+\Delta_L+C_0 M t^2 T/K^2].
$$
Take $t=c/M$ with $c>0$ small depending on the fixed constants. Absorb the final term to prove the first part of (7). For the second part use the same test with coefficients $\operatorname{Cov}_Q(f,P_{a,h})/2$, already bounded by one.

### Third and higher tensor moments

The following estimate uses only (2),
$$
 \sum_i\|\operatorname{Cov}_Q(f,d_i^{\otimes3})\|^2
                  \le C[S\sqrt M+M^2(1+D)].                        \tag{8}
$$
The same bound multiplied by $(CM)^{k-3}$ holds at degree $k\ge3$. Indeed, for independent full-field samples under $Q$ the left side is bounded by $4\mathbb E_{Q^2}\sum_i|d_i\cdot d_i'|^3$, and the higher powers follow from the pointwise bound on the inner products. We use the logarithmic moment under independent **ordinary** fields before reweighting.

Write $u_i=|d_i\cdot d_i'|\le C M$. Fix the primed field. For every subset $J$ of cells, (2) gives
$\mathbb E_\mu\exp(c\sum_{i\in J}u_i^2/M)\le C e^{C|J|}$ by Gaussian linearization, uniformly in that field. For sufficiently small $c'>0$,
$$
       e^{c' u_i^3/M^2}-1\le C M^{-1/2} e^{c u_i^2/M} .
$$
For this use $e^x-1\le x e^x$, $u_i/M\le C$ and absorb the cube of $u_i/\sqrt M$ in the remaining Gaussian exponential. Expand a product of one plus these nonnegative remainders over subsets. The preceding simultaneous estimate gives
$$
       \log\mathbb E_{\mu^2}\exp(c'\sum_i u_i^3/M^2)
                      \le C+C m/\sqrt M .
$$
Apply entropy with cost $2D$ to prove (8). The improvement over bounding an extra inner product by $CM$ on every term is important at the powers in §7.

### A mixed trial and edge tensor

For $k\ge1$, write $a\in i$ for supplementary locations allocated to cell $i$. Then
$$
 \sum_{i,a\in i,h}
     \|\operatorname{Cov}_Q(f,P_{a,h}d_i^{\otimes k})\|^2
           \le C (C M)^{k-1}(S+M D).                              \tag{9}
$$
Fix the last $k-1$ indices. Covariance with the remaining vector is bounded in squared norm by $C^k\|\mathbb E_Q d_i d_i^\top\|_{\rm op}$ by duality, since the other factors besides that vector are bounded. Sum over $O(M)$ locations and fixed outcome lists, use the number of index choices and then (6).

## 5. The collective signal in all cells

Let $f$ be any real wall reading of modulus at most one. Reveal the output cells $Y_i^{\rm obs}$ in an independent uniform random order, revealing a cell's masks along with its outcomes. Given a history let $Q_B$ be the posterior wall law, and use in §4
$$
                     Q(d\mathcal U)=Q_B(dB)\,\mu(d\mathcal U\mid B).
$$
This restores the original conditional interior laws even in cells already read. It has entropy $D(Q_B\Vert\mu_B)$, of expectation at most $C I_*$ by (5) and data processing. In any **unread** cell it gives exactly the correct conditional law for predicting its outputs jointly with $f$, because the different cells are independent given the walls. This is where the cost in (5) replaces the usually much larger microscopic entropy.

### A sum of possible next gains

At a given history, consider the squared prediction gain from revealing one candidate cell. For a likelihood $L$ relative to a fixed output reference, the formula is
$$
           \int\frac{|\operatorname{Cov}_Q(f,L)|^2}{\mathbb E_Q L}
                          \,d(\text{reference}).
$$
Masks are independent of the field, so one can fix them in this formula first. For the primary signs, if $j$ are proposed the denominator is at least $c_1^j$, $c_1>0$ absolute, by the bounds on the two possible sign probabilities. One additional trial of specified outcome contributes at least a further fixed factor since each $P_{a,h}$ has a positive lower bound. For that trial sum using counting measure on its outcomes.

Conditional on the primary masks, the distinct products in $\prod_e(1+\xi_e d_e)$ are orthogonal in the reference sign variables. On averaging the denominator bound over the masks, the contribution of a specified subset of $k$ distinct indices to the squared covariance has scalar weight at most
$$
             (C\lambda)^k(1+C\lambda)^{C M}\le C(C\lambda)^k .
$$
Indeed each required index costs its probability of proposal and all remaining indices cost at most the mask average of $c_1^{-{\bf1}_{\rm proposed}}$. This is also valid with one supplementary outcome multiplying the likelihood.

Sum over all possible unread cells, using nonnegativity to extend the rhs bounds to the whole partition under the same $Q$.
* With no supplementary trial the degree-zero term vanishes. Equations (6)–(8) give at most
$$
       C\{\lambda(1+D)+\lambda^2 M(1+D+\Delta_L)
                    +\lambda^3[S\sqrt M+M^2(1+D)]\}.
$$
The higher powers in (8) form a convergent geometric bound at sufficiently small $\lambda M$.
* With exactly one supplementary trial use its proposal probability $O(\lambda^2)$. The primary degree-zero term now uses (7), and the positive degrees use (9). The total is at most
$$
                 C[\lambda^2 M(1+D+\Delta_L)+\lambda^3(S+M D)] .
$$
* With at least two supplementary trials in a cell use the bound one for a norm-one target and their total probability. The sum over cells costs at most $C\lambda^4 S M$.

Consequently the sum of all possible next gains is at most
$$
 C\{\lambda(1+D)+\lambda^2 M\Delta_L+\lambda^3 S\sqrt M+\lambda^4 S M\}.
                                                                    \tag{10}
$$
This does not assume that the posterior itself obeys a signed source inequality.

When $j$ cells remain, the next one is uniform over those $j$, so divide (10) by $j$. Take expectations using (5), and sum the expected increments using orthogonality of conditional mean increments. The harmonic sum is at most $C\log(2S)$. Thus the term multiplied by $\log(2S)$ on the right of (1) bounds $V_f(\mathcal Y)$ for **all** wall readings simultaneously in the sense of a common upper bound.

For Hilbert-valued wall readings of norm at most one, extend to unit vectors by one coordinate. The kernel of their inner products is dominated in positive operator order by the kernel of the arcsine of those inner products. This follows by the nonnegative coefficients of the higher odd powers and the tensor-product representation. The latter kernel is $\pi/2$ times the average of products of signs of a common standard Gaussian linear reading. The prediction variance is positive on positive kernels, as is seen by summing scalar prediction variances for Gram coordinates. Hence the scalar bound applies with factor $\pi/2$. The argument extends to separable spaces by the $L^2$ Gaussian series, or by finite projection followed by the same unit extension.

### Returning to a full-field feature

Take the wall reading $f=\mathbb E[\Phi\mid B]$. Given $B$ each cell's channel has an independent empty design with probability at least $1-C\lambda M$. Thus the squared norm of the conditional expectation map on centered cell readings is at most $C\lambda M$ by conditioning on the design and using contraction when it is nonempty. On the conditional product, decompose by the subsets of cells where the reading is centered rather than constant. The squared norm in a nonempty subset $J$ is bounded by $(C\lambda M)^{|J|}$, and the images are orthogonal for different subsets. This is [the product estimate](WILSON_INTERIOR_PATCH_PRODUCT.md#7-a-product-estimate-with-no-multiplicity-loss). Consequently
$$
 \mathbb E\|\mathbb E[\Phi-f\mid\mathcal Y]\|^2
 \le\mathbb E\|\mathbb E[\Phi-f\mid B,\mathcal Y]\|^2
 \le C\lambda M .
$$
The squared triangle inequality, the wall estimate just proved and the $O(Ss^5)$ design exception prove (1).

## 6. Reduction to one repeated local perturbation

This section gives a sufficient pressure hypothesis for (3) involving a single local mark at a time. It applies when $L$ is even and $4L$ divides $2N$, with equal cells of side $L$ and even time period. Otherwise (1) still uses (3) as stated.

Color the cells by the parities of their three indices. Around each cell of one color use a spatial tile of side $2L$ centered at its center. These tiles pave space periodically. Every allocated reading of the cell fits strictly inside its tile in the spatial directions, including the one-step extensions of squares. Temporally the support is one step, including the links on its two end slices. For a single cell take one of the two allowed profiles in §2, denoting its value by $P_*$ and its cost by $J_*$. Let $\mathcal R(P_*)$ be the sum of the centered mark $P_*-\mathbb E_\mu P_*$ repeated by alternating reflections across the tile boundaries in all three spatial directions and across successive time slices. Reflections transform the underlying links with inversion on reversed bonds. The number of copies is $r_*=n_t S/(2L)^3$. A sufficient condition is that for each of the two kinds of profile,
$$
   \frac1{r_*}\log\mathbb E_\mu e^{u\mathcal R(P_*)}
          \le C_2 M u^2 J_*+\epsilon_L,
                   \qquad |u|\le 8a_0/M .                          \tag{11}
$$
Here $C_2$ is independent of $L$, the spatial profile is arbitrary on **one** cell, and $\epsilon_L\ge0$. Then
$$
                  \Delta_L\le (S/(2L)^3)\epsilon_L
                     \quad\text{with } C_0\ge8 C_2 .               \tag{12}
$$

Indeed first use Hölder over the eight colors, with strength $8t$ in each color. In a given spatial direction use the transfer along that axis with rows of width $2L$. Each row is an integral kernel including all the marks in its interior. The even row count and Schatten Hölder bound the normalized trace by the geometric mean of the normalized integrals repeating a row with its adjoint, since the even power of the row Schatten norm is the trace of the corresponding power of the row times its adjoint. The unmarked action has identical half weights and is reflection invariant, so the adjoint reflects that row with exactly its reflected marks. Repeating this argument on the remaining spatial axes gives the geometric mean over single marked tiles reflected throughout space. In time use rows of width one, including their two endpoints in the marked kernels. Each mark is gauge invariant, the endpoints are integrated in the trace, and the adjoint interchanges the endpoint slices. The unmarked geometry and normalizing partition stay unchanged in all four comparisons. This gives the log upper bound for a color as the average over its $S/(2L)^3$ cells of
$$
          \frac1{n_t}\log\mathbb E_\mu \exp(8t\mathcal R(P_i)).
$$
The factor $1/n_t$ occurs because only one of the original time steps was marked. Apply (11), sum the local $J_i$ and average over the colors to prove (12). This reasoning uses no positivity of the marked operators. Even Schatten powers and the integral representation suffice.

In particular a pressure error $\epsilon_L=O(1/L)$ per repeated copy suffices for the example in §1, since $\lambda^2 M\Delta_L\le C\lambda^2 S/L$. A stronger sufficient test is a second derivative bound $C M J_*$ on the left of (11) throughout its tilt interval, with zero error, by Taylor's theorem and the centering at zero. Neither version has been derived from (2). The pressure tests concern neutral perturbations since the sign patterns use the temporal plaquettes and contractible spatial squares, with Haar averaging at all their vertices. A spatial center twist on the square can be removed by vertex signs on that contractible graph.

## 7. Rates and the outstanding step

Write $s\le C_1 N^{-p/2}$ and $L\asymp N^r$. The following are the powers of $N$ in (1), omitting logarithms. The pressure entry in the last row is the factor before $\Delta_L$.

| Term | Exponent | $p=1.290,\ r=.425$ |
|---|---|---|
| $Ss^5$ | $3-5p/2$ | $-.225$ |
| $\lambda M$ | $3r-p$ | $-.015$ |
| $\lambda$ | $-p$ | $-1.290$ |
| $\lambda^2 S/L$ | $3-2p-r$ | $-.005$ |
| $\lambda^3 S L^2$ | $3-3p+2r$ | $-.020$ |
| $\lambda^3 S\sqrt M$ | $3-3p+3r/2$ | $-.2325$ |
| $\lambda^4 S M$ | $3-4p+3r$ | $-.885$ |
| $\lambda^2 M$ | $3r-2p$ | $-1.305$ |

For $9/7<p<3/2$, choose
$$
           3-2p<r<\min\{p/3,(3p-3)/2,(4p-3)/3\}.
$$
The interval is nonempty, and all the first seven exponents are strictly negative. The same conclusion for larger $p$ follows by using any smaller allowed exponent. Condition (11) with $\epsilon_L=O(1/L)$ works throughout on the divisible shapes. Conversely, if prediction stays bounded below along a subsequence at the displayed numerical choice, under (2) the supremum in (3) must be at least $cN^{1.305}/\log N$ there. In the divisible case some **single** repeated pattern must violate the quadratic budget in (11) by at least $cN^{-.420}/\log N$ per copy with $C_2=C_0/8$. This follows by using the maximum positive excess over all profiles as $\epsilon_L$ in (12).

For time $n_t=N$ the conclusion under the stated pressure test is vanishing integrated response up to $C_1N^{-.645}$ for the ordinary opposite-cut feature. For $n_t=N/4$ with the hypotheses on that shorter shape, use the bounded feature $\chi_x\beta_y$ of [the strip comparison](WILSON_MIDPOINT_WINDOWS.md#3-the-initial-interval-uses-one-bounded-feature). Under the additional trace input there this transfers to vanishing mutual information about the left end of the open strip in the same initial interval. Neither application estimates the rest of the integral. The argument does not carry (2) or (11) from one shape to another.

## 8. Checks

~~~sh
python3 -B -W error scripts/check_wilson_collective_interior.py | diff -u data/wilson_collective_interior.json -
~~~

The replay checks the powers, sparse sign likelihoods, cell gain comparisons, reweighting by wall information, and the even Schatten trace comparison on finite examples. It is independent of any claimed Wilson pressure estimate.
