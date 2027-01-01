# Growing Boolean tests of Wilson plaquettes

[Sparse links](WILSON_SPARSE_LINKS.md) · [Gradient matrices](WILSON_GRADIENT_GRAM.md) · [Higher degrees](WILSON_BOOLEAN_CUBICS.md) · [Exponential rates and counts modulo an integer](WILSON_EXPONENTIAL_TESTS.md) · [Finite checks](scripts/wilson_growing_tests.py) · [Record](data/wilson_growing_tests.json)

Use ordinary periodic $SU(2)$ Wilson four-cubes with $b\to\infty$ and $n\ge b$. The direct proof uses [the box estimate](WILSON_SPARSE_LINKS.md) for sparse supports and its fixed-window limit. This includes the prescribed reference sequence. An elementary threshold can be attached to every plaquette on a cut or a slab. We prove exterior decoupling for arbitrary quadratic Boolean polynomials in those bits. With a rank condition one can make a number of adaptive queries **proportional to the number of faces**. In the latter result, even the links immediately outside the tested faces may be recorded.

## 1. Two results

Let $S$ be any deterministic set of $m$ distinct elementary faces. Fix $0<t_-<t_+<\infty$ and deterministic thresholds $t_f\in[t_-,t_+]$, with a common assignment for all queries. Put
$$
       X_f=b(1-\tfrac12\operatorname{Tr}U_f),\qquad
       B_f=\mathbf1_{\{X_f\le t_f\}} .
$$
A query returns the bit $q(B)$, where
$$
 q(x)=q_0+\sum_f l_f x_f+\sum_{f<g}A_{fg}x_fx_g
             \quad\text{over }\mathbb F_2 .
$$
Complete $A$ symmetrically with zero diagonal. Its rank is over $\mathbb F_2$. Define
$$
      s(q)=
      \begin{cases}
           \operatorname{rank} A & A\ne0,\\
           |\{f:l_f=1\}| & A=0 .
      \end{cases}
$$
Write $\mathcal O$ for all links except those belonging to at least one face in $S$. Write $\mathcal E$ for the links at distance at least $d_n\to\infty$ from $S$, using the minimum quotient distance of vertices in ticks. We identify records with their generated sigma fields. Total variation uses tests bounded by one in absolute value.

**Arbitrary quadratics.** Uniformly over the choices just described,
$$
       \mathbb E\big\|\mathcal L(q(B)\mid\mathcal E)
                             -\mathcal L(q(B))\big\|_{\rm TV}\to0 . \tag{1}
$$
The same holds for the entire transcript of any deterministic adaptive tree of such queries with bounded depth, or with depth tight under the Wilson laws. If $s(q)\to\infty$ then the output itself approaches a fair bit, even conditionally on $\mathcal O$ in this averaged sense. This includes parity of any diverging number of distinct bits. Every nonconstant single query has centered variance bounded below by a positive constant, uniformly at large $n$.

**Growing depth.** Fix $0<\alpha\le1$ and let $m\to\infty$. There is a $c=c(\alpha,t_-,t_+)>0$ such that the following holds for every deterministic binary query tree of depth at most $c m$. Along each root-to-leaf path require that every nonempty sum of its query polynomials satisfies $s(q)\ge\alpha m$. Let $T$ be the transcript and $\pi$ the transcript law of the same tree answered by independent fair coins, with the same stopping rule. Then
$$
                 \mathbb E\big\|\mathcal L(T\mid\mathcal O)-\pi
                                      \big\|_{\rm TV}\to0 .          \tag{2}
$$
No separation of the tested faces is imposed. The estimates are averaged over the actual exterior configurations. They do not bound a supremum over boundary conditions.

For instance take $m=2N$ faces in any order and use
$$
           q_a(B)=\sum_{j=1}^N C_{aj} B_{2j-1} B_{2j}
                     \pmod 2 .
$$
If every nonzero combination of rows of $C$ has Hamming weight at least $N/4$, the corresponding query sum has rank at least $m/4$, by the two-by-two blocks. Such matrices exist with $h=\lfloor m^{9/10}\rfloor$ rows, or a sufficiently small positive multiple of $m$ rows. Indeed with independent fair entries any fixed nonzero row combination has independent fair coordinates. The probability of fewer than $N/4$ ones is at most $e^{-N/8}$ by the bounded differences inequality. Sum over fewer than $2^h$ combinations. Taking $h$ also below the depth bound proves (2) for the whole output vector. This permits arbitrary bounded functions of those outputs, with $m$ of order $n^3$ on a cut or $n^4$ on a macroscopic slab.

## 2. Randomizing one bit while fixing its neighbors

An edge belongs to six faces. Extend the thresholds to all faces using the same interval. Fix a positive edge $e$ and a target $f_0$ among its six faces. Condition on all links except $e$. We will use a mixture component of the conditional six-bit law which fixes the other five bits and makes $B_{f_0}$ fair.

For any $\eta>0$ there is a $\rho>0$, depending only on $\eta,t_-,t_+$, such that this component can be given mass $\rho$ except on an event of probability at most $\eta$ for large $n$. Moreover, in **any** deterministic family of $M\to\infty$ distinct target edges, the fraction where such a component is unavailable exceeds $\eta$ with probability tending to zero. We prove both assertions.

Write $u=U_e$. Start each incident face loop at the tail of $e$ in the direction traversing $e$ positively, reversing the loop if needed. Its product is $V_f=u\bar v_f$ for unit quaternions $v_f$ depending only on the other links. The half trace is $u\cdot v_f$. At the sampled $u_0$ put
$$
                 C_f=\sqrt b\,\operatorname{Im}(u_0\bar v_f).
$$
Consider the event that every face has positive real part, all $|C_f|\le R$, and all mutual distances $|C_f-C_g|\ge a$ for distinct faces. For large fixed $R$ and small fixed $a>0$ this event has failure probability less than $\eta/2$ in the limit, uniformly over the edge types. Indeed [the fixed-window limit](WILSON_SPARSE_LINKS.md#6-fixed-windows-without-any-pressure-assumption) gives convergence of the inner products of these vectors, with the reversal signs inserted as in [the edge calculation, §2](WILSON_GRADIENT_GRAM.md#2-edge-variables-and-their-limits). The six limiting vectors have a joint Gaussian realization with nonsingular covariance. Positivity of the real parts holds with probability tending to one by the face moment bound. The cutoff spheres and distance equalities have zero limiting probability.

The same edge calculation for two windows gives convergence to independent limiting events when edge distances in the quotient tend to infinity. Hence the failure fraction in any growing family of distinct edges has variance tending to zero. Indeed for a fixed distance $D$ the fraction of pairs within $D$ is at most $C(1+D)^4/M$, and the supremum of the absolute covariances beyond $D$ tends to zero in the successive limits $n\to\infty$, $D\to\infty$. A contrary sequence would violate the two-window limit. This proves the required concentration for the geometric event.

On this event vary the link to $u=\exp(y/\sqrt b)u_0$ in imaginary quaternion coordinates. For bounded $y$, uniformly over these data,
$$
             X_f(u)=\tfrac12|y+C_f|^2+o(1).
$$
This follows by multiplying the two unit quaternions with $\operatorname{Re}(u_0\bar v_f)=\sqrt{1-|C_f|^2/b}$. In $y$-space the sphere of the target threshold has radius $\sqrt{2t_{f_0}}>0$. Each other sphere intersects it in at most a circle or a point, since the centers are distinct. Choose a point on the target sphere off the other five, and move slightly along both normals. Two small balls about the resulting points have opposite target bits and identical other bits with strict margins. The radii and margins can be bounded below and the locations bounded above uniformly. Indeed each such pair of balls with smaller closed radii works on an open neighborhood of its data, and the allowed $C_f,t_f$ form a compact set. Take a finite subcover. The same balls with their strict inequalities therefore work for all large $b$.

The conditional density on the link is proportional to $\exp(-\sum_{f\supset e}X_f(u))$. Its normalizer is at most
$$
       \int_{SU(2)} e^{-b(1-u\cdot v_{f_0})}\,du\le C b^{-3/2}
$$
by chord distance and the three-dimensional Haar volume element. On each of the two balls the unnormalized integral is at least $c b^{-3/2}$, by the bounded prices and the positive Haar density near zero in the rescaled chart. Thus both six-bit outcomes have conditional mass at least $\rho/2$ for some fixed $0<\rho<1$.

Availability of two such atoms depends only on the frozen links. The geometric event using the sampled link was a sufficient condition for availability. Consequently its failure fraction bounds the fraction of unavailable components, with no conditioning on that event. Choose the first eligible pair in a fixed ordering, subtract mass $\rho/2$ from each atom and divide the remainder by $1-\rho$. This gives a measurable conditional mixture.

## 3. Simultaneous randomization and rank

Call a subset $T_0\subset S$ compatible if an edge $e(f)\subset f$ is specified for each $f\in T_0$, the edges are distinct and no elementary face contains two of them. Freeze all links except these edges, obtaining a record $\mathcal B\supset\mathcal O$. The Wilson action separates over the remaining links, so their conditional laws are independent with the one-link densities of §2. The six-face sets of different selected edges are disjoint. At every available edge independently take the fair component with probability $\rho$. Given the component choices and the other outcomes, the bits at the selected fair components are independent fair bits and every other bit is fixed. In particular no bit is simultaneously determined by two choices.

We use the following elementary rank estimate. For an $M$-by-$M$ matrix $A$ over a field, partition its indices into blocks of size one or two. Retain each block independently with probability at least $p>0$, retaining the same indices $J$ in rows and columns. Then
$$
  \mathbb E\operatorname{rank} A_{J,J}\ge p^2\operatorname{rank} A,\qquad
  \mathbb P\{\operatorname{rank} A_{J,J}<p^2 r/2\}
           \le \exp(-p^4 r^2/(32M)),\quad r=\operatorname{rank}A.   \tag{3}
$$
With independent row and column selections the expectation bound follows by first keeping independent rows of a row basis and then independent columns of the resulting matrix. To couple the row and column selectors of a given block, condition on all other choices. The increase in rank on adding the row block is at least as great with the column block present as without it. Indeed restriction of columns maps the enlarged row span onto the smaller one and takes the original rows onto their original restrictions, so the corresponding quotient dimension cannot increase under restriction. The mixed difference of ranks is nonnegative. Thus replacing independent selectors by a shared selector of the same marginal increases or preserves expected rank. Repeat for every block. Changing a block affects rank by at most four, so the lower tail in (3) follows by the bounded differences inequality. For clarity, this inequality follows by revealing independent blocks successively. The martingale differences have conditional ranges of length at most the individual change bounds $c_i$, hence conditional exponential moments at most $\exp(t^2 c_i^2/8)$ by convexity of the exponential on an interval. Multiplying and optimizing gives a tail at most $\exp(-2u^2/\sum_i c_i^2)$ at deviation $u$.

For an alternating $A$ the average of $(-1)^{q(x)}$ on independent fair bits has modulus at most $2^{-\operatorname{rank}(A)/2}$. Square the average and substitute the pair $x,x+h$. The inner average in $x$ vanishes unless $Ah=0$. This argument permits any linear and constant terms.

Suppose now a collection of queries on $S$ has a **single** compatible subset $T_0$ of size $M\to\infty$ such that each query either has restricted matrix rank at least $\beta M$ on $T_0$, or is globally affine with at least $\beta M$ linear coefficients there. Take $\eta=\beta/4$ in §2. With probability tending to one the frozen record has at most $\eta M$ unavailable edges. On every such record, deleting the unavailable indices reduces any rank by at most $2\eta M$. For a quadratic, apply (3) to the remaining matrix with independent singleton selectors of probability $\rho$. Except with probability $\exp(-c_\beta M)$ the retained matrix has rank at least $\rho^2\beta M/4$. Fixing all other bits changes only its affine terms. The fair-bit bound therefore gives, for constants depending also on the threshold interval,
$$
            \left|\mathbb E[(-1)^{q(B)}\mid\mathcal B]\right|
                            \le C e^{-c_\beta M}.                  \tag{4}
$$
For the affine case at least one active bit is fair except with probability at most $(1-\rho)^{(\beta-\eta)M}$, giving the same conclusion. The good frozen event is common to every query. The exponential bound concerns the conditional biases there. The convergence proof needs only a vanishing exceptional probability. [The marked-cell argument (5)](WILSON_EXPONENTIAL_TESTS.md#2-many-exceptions-are-exponentially-unlikely) gives an exponential bound on this probability as well.

## 4. Selecting compatible edges

Here are two geometric facts for sufficiently large $n$.

* For any pair of distinct faces $f,g$, choose an edge $e$ of $f$ outside $g$. There is an edge of $g$ perpendicular to $e$ with no common endpoint. If $g$ uses the direction of $e$, its two perpendicular edges cannot both meet $e$ since that would make $e$ an edge of $g$. Otherwise $e$ meets at most one vertex of $g$. The chosen disjoint perpendicular edges cannot belong to one elementary square.
* When two edges coincide or lie on the same square, the base points of their two target faces are within sup distance three on the quotient. A fixed-radius neighborhood of any base point contains a bounded number of faces.

These facts also give the claimed variance bound. If $A_{fg}=1$, use the first fact to choose two compatible edges for $f,g$. With $\eta=1/4$ in §2, both fair components are available with probability at least $1/2$, by a union bound. They are simultaneously sampled with probability $\rho^2$ given such a frozen record. Fixing every other bit leaves a polynomial on the two fair bits containing their product. Each of its two outcomes occurs on at least one of the four assignments. Thus each query outcome has probability at least $\rho^2/8$. For a nonconstant affine query use just one edge attached to a bit with nonzero coefficient. This proves a common positive variance lower bound.

For a quadratic polynomial with matrix of rank $r>0$, select pairs of faces as follows. In the current alternating matrix choose any nonzero off-diagonal entry. Its two indices give an invertible principal block of size two. Pass to its Schur complement and discard all remaining indices within distance ten of either chosen base point. The Schur complement is alternating by the corresponding change of basis, and eliminating the invertible block costs exactly two ranks. Deleting a further bounded number of rows and columns costs at most a fixed number of ranks. Continue until rank zero. The selected set $I$ is a union of pairs with different pairs separated by more than ten, and
$$
          |I|\ge c_0 r,\qquad A_{I,I}\text{ is invertible}.        \tag{5}
$$
Indeed restricting the remaining Schur complement to future selected indices is the same as restricting to those indices and the current pivot pair before eliminating it. Thus the original selected principal matrix has all the successive invertible pivots. The geometric facts give compatible edges on $I$. For an affine polynomial one may greedily choose singletons in the linear support at mutual distances greater than ten, retaining a positive fraction.

This already proves the fair-bit conclusion for $s(q)\to\infty$ by (4), with $M=|I|$ and $\beta=1$. To handle many queries at once we need one compatible subset working for all of them.

Independently at each face of $S$, activate it with probability $1/2$ and propose a uniformly chosen one of its four edges. Keep an active face only if no other active proposal coincides or shares a square with its proposed edge. This defines a compatible $T_0$. For a given quadratic select $I$ by (5) **before** this random procedure. The events that both faces of a pivot pair survive are independent across pairs, since they depend only on proposals within distance three of the pair. Each has probability at least an absolute $p>0$. It suffices that the two activate and choose the compatible edges from the first geometric fact and all other faces within distance three stay inactive. Apply (3) to $A_{I,I}$ with these pair selectors. The rank on $T_0$ is at least that on the surviving pairs. The same survival estimate on the separated singletons and the ordinary bounded differences bound work for affine queries. Consequently for some constants $\kappa,c_1>0$ depending on $\alpha$, each query with $s(q)\ge\alpha m$ fails the corresponding rank or support bound $\kappa m$ on $T_0$ with probability at most $e^{-c_1 m}$.

A tree of depth $h$ has at most $2^h$ leaves, each with fewer than $2^h$ nonempty path combinations. If $h\le c m$ with $c$ sufficiently small, a union bound gives one deterministic compatible choice satisfying all the bounds at once. Unless the tree is empty, $M=|T_0|\ge\kappa m$, so §3 applies with $\beta=\kappa$.

## 5. From characters to transcripts

On a path with answers $a_j$ to queries $q_j$, $1\le j\le l$, the leaf indicator is
$$
             2^{-l}\prod_{j=1}^l
                       \big(1+(-1)^{a_j+q_j(B)}\big).
$$
This identity holds also for adaptive choices, since earlier answers specify the queries along that path. On the common good frozen event of §3 every nonconstant term in the expansion has conditional expectation bounded in modulus by (4). Thus each leaf probability differs from $2^{-l}$ by at most $C e^{-c_\kappa M}$. Summing over at most $2^h$ leaves still gives $o(1)$ after decreasing $c>0$ once more. On the exceptional event bound the variation by two. Averaging and passing from $\mathcal B$ down to $\mathcal O$ by conditional Jensen proves (2).

For (1), first treat a parity on arbitrary distinct bits. Along any sequence either pass to a subsequence with diverging support, handled by (4) and §4, or to one with bounded support. In the latter case use [the sparse link bound (2)](WILSON_SPARSE_LINKS.md#1-estimate) on the finitely many edges of those plaquettes, choosing $L\to\infty$ sufficiently slowly for the specified distance. The distant record for $S$ is contained in the distant record for the parity support. This proves uniform decoupling for all parities by the subsequence criterion.

Next take an arbitrary sequence of quadratics. Diverging rank is covered by (4) and §4. For rank bounded by $r$ the Walsh expansion of $(-1)^{q(x)}$ uses at most $2^r$ parities, with coefficients of modulus at most one. Indeed translation by $z\in\ker A$ multiplies the sign by $(-1)^{q(z)-q(0)}$. Hence any frequency $u$ with nonzero coefficient must satisfy $u\cdot z=q(z)-q(0)$ for every such $z$, a system with at most $2^r$ solutions. The parity conclusion and the triangle inequality give (1). The two cases again suffice by subsequences.

For any fixed depth expand the finitely many leaf indicators as above. Each term is a quadratic sign, so (1) yields the assertion for the whole transcript. For tight depths truncate at a fixed depth, apply the fixed-depth conclusion and then send the truncation depth to infinity. The total expected variation error from truncation is at most four times the Wilson probability of reaching a longer path. In particular a uniformly bounded expected number of queries suffices.

## 6. Functions balanced under arbitrary bit fixing

A further consequence uses no algebraic degree bound. There is a constant $\gamma>0$ depending only on $t_-,t_+$ with the following property. For a deterministic map $F_m$ on the $m$ bits suppose that on **every** subcube obtained by fixing some bits and leaving at least $\gamma m$ bits free and uniformly distributed, its output law is within $o(1)$ in total variation of the same target law $\pi_m$, uniformly over the subcubes. Then (2) holds with $T=F_m(B)$ and target $\pi_m$.

Indeed a greedy packing of singletons from §4 gives a compatible set with $M\ge c_0m$ after decreasing the geometric constant $c_0$. Apply §2 with $\eta=1/2$. Except on an event of probability tending to zero, at least $M/2$ edges have the available fair component. The independent choices in §3 give at least $\rho M/4$ fair bits with probability tending to one by bounded differences. Given those choices and every other outcome, the law of the bits is uniform on just such a subcube, with $\gamma=\rho c_0/4$. Average over the choices and then the frozen links. This proves the claim, including for irregular supports $S$.

For example there exist maps to $h=\lfloor\gamma m/2\rfloor$ bits satisfying this condition with uniform target. Assign each input an independent uniform $h$-bit output in a random table. On a fixed subcube with $N\ge2^{\gamma m}$ inputs, the expected variation from uniform is at most $\sqrt{2^h/N}$ by summing the standard deviations of the output frequencies. Each table entry changes variation by at most $2/N$, so exceeding this bound by $1/m$ has probability at most $\exp(-N/(2m^2))$. Summing over at most $3^m$ subcubes proves existence. This example is an existence statement about functions with large tables. The paired quadratic queries in §1 have a direct polynomial-size description.

## 7. Spectral scope

On a time slab of width $r$ ticks with $n-2r\to\infty$, take any bounded function of one of these transcripts or outputs and center it in the ordinary law to obtain $F$. For functions bounded by a common constant, (1) or (2) gives $\|\mathbb E[F\mid\mathcal E]\|_2\to0$, using the bound of two on total variation and conditional Jensen. In case (2) compare both the conditional and unconditional expectations with the fair transcript expectation. Choose a separating gap $j\to\infty$ with $3j\le n-2r$ and $j\theta_n\le1$ for tick energies $\theta_n\downarrow0$. The reflected reading lies in the corresponding distant record. By [the reflected heat pairing](WILSON_PLAQUETTE_LIMIT.md#4-consequences-for-arbitrary-separated-linear-readings),
$$
  0\le \nu_F(E\le\theta_n)
    \le e^{j\theta_n}\|F\|_2\,\|\mathbb E[F\mid\mathcal E]\|_2
     \longrightarrow0 .
$$
For a single nonconstant query the lower variance bound in §4 makes this a vanishing fraction for every choice of coefficients. For its sign $(-1)^{q(B)}$ the centered variance even tends to one when $s(q)\to\infty$. For general bounded tests a positive lower bound on centered variance suffices for the fraction conclusion.

Under the additional trace conditions of [Rare observations](WILSON_RARE_BAND.md#1-a-bounded-test-between-two-low-states), on a cut or a slab of width $o(n)$, the same transcript estimates meet that argument's total variation hypothesis for the reflected copy. Indeed that copy is measurable in the distant links, and passing from the fair target to the actual marginal in (2) costs at most a factor of two. Its stationary conclusion then applies to arbitrary variance-normalized functions of the transcript, with the energy and normalization conventions there.

[The exponential argument](WILSON_EXPONENTIAL_TESTS.md#3-a-single-query-or-a-whole-transcript) gives the fraction bound for arbitrary square-integrable functions of the transcript in (2) at sufficiently small linear depth, even on the periodic ring. The argument does not control arbitrary growing lists of quadratics without the path condition. It gives no uniform result for thresholds tending to zero or infinity, no lower bound on the variance of rare events and no physical mass gap.
