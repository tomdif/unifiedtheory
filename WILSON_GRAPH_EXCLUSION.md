# Exponential spectral suppression for extended Wilson graphs

[Progress](WILSON_MASS_GAP_PROGRESS.md) · [Local spectral bound](WILSON_SPECTRAL_UPPER.md) · [Finite checks](scripts/wilson_graph_exclusion.py) · [Data](data/wilson_graph_exclusion.json)

The [rectangle variance bound](WILSON_RECTANGLE_SPAN.md) uses the conditional density estimate below for linear combinations of overlapping rectangles at arbitrary offsets. The [partition into several grids](WILSON_GRID_ERASURE.md) uses every spatial link and gives an information bound on their joint products. The [sign test](WILSON_CUT_ROTATIONS.md#6-a-sign-test-on-the-raw-reading) also permits internal path dependence under a specified rotation.

## 1. A result in the original Wilson action

Consider ordinary isotropic four-dimensional $SU(2)$ Wilson theory with action $b\sum_p(1-\operatorname{Re}U_p)$, with half trace, probability Haar and $b>0$. On a spatial torus of side $n$ use the stationary infinite-time cylinder, cut law $\pi$ and physical Perron Markov operator $P$. Write $\Pi_e$ for its spectral projection onto eigenvalues at least $e^{-e}$, where the nonnegative subscript is energy in lattice ticks. The bound includes all physical sectors. No continuum construction, pressure bound or mass hypothesis enters the argument.

On one spatial cut draw a cubic grid of straight segments. Partition each periodic coordinate circle into $\lfloor n/d\rfloor$ intervals of lengths in $[d,2d]$, with $d\ge4$ and $\lfloor n/d\rfloor\ge4$. Let $Z$ be **all** the oriented segment holonomies, one orientation per edge. Take any gauge-invariant reading $F(Z)$, centered in its actual cut law and square integrable there. It can use every segment, arbitrarily overlapping loops on the grid, nonlinear combinations, or very rare events.

Suppose $b\to\infty$, $\log n/b\to\gamma>0$, $d/b^2\to c>3\gamma/2$. Then
$$
 \boxed{\displaystyle
    \|PF\|_\pi^2\ \le
         \exp\!\big[-(2c-3\gamma-o(1)) b\big]\|F\|_\pi^2,\qquad
    \|\Pi_e F\|_\pi^2\le e^{2e}\|PF\|_\pi^2 .}                   \tag{1}
$$
In particular if the physical spacing is $a$ and the spatial side $na$ stays fixed, every bounded physical energy band has exponentially vanishing weight relative to the original centered variance. The grid spacing in physical units tends to zero. Its extent can equal the whole torus. At $\gamma=3\pi^2/11$ any $c>9\pi^2/22$ suffices. For lengths $d$ smaller than this scale, §5 gives exponential estimates on subspaces and a finite rank approximation with the actual density correction.

The [earlier long-graph comparison](external/yang_mills/LongWilsonGraphHolonomiesAgainstTheFullPhysicalCut.txt) bounds the product of single-segment errors by a uniform density ratio with log cost $O(K\beta)$ for $K$ segments of individual Fourier size $\beta$. Our squared prediction estimate uses $K\beta^{2g}$, where $g$ is the shortest surviving connected graph size. On the cubic graph $g=4$. This uses gauge integration and a second-moment estimate on the full exterior-conditioned density. The [prescribed representation estimate](external/yang_mills/OneTickWilsonHeatForPrescribedLinkRepresentations.txt) treats individually fixed degrees on private links. The subspaces below allow coherent superpositions of degrees and supports.

**What (1) does not imply.** Bare graph holonomies can lose their signal at the ultraviolet scale. No estimate here controls the relative spectral weight after normalizing a positive physical-time preparation by its own potentially much smaller norm. The union of the moving graph algebras is not shown to approximate nonzero continuum states in the norms of (1). The continuum mass gap remains open.

## 2. The actual conditional products

More generally embed a finite simple graph of $K$ segments, of maximum degree $\Delta$, on the cut. Choose $m$ private fine links in every segment, all distinct, each appearing once in its own segment and in no other segment. No plaquette may contain two chosen links. For the cubic grid take $m=d-2$ by omitting the first and last links and using $d-2$ remaining links per segment. Consecutive collinear links cannot occur together in one face. Parallel distinct grid lines are separated, and perpendicular segments can be cofacial only on end links.

Condition on the retained variables $\mathcal R$, all spacetime links except the chosen ones. This can be done on the two-step stationary slab with the two exterior cuts fixed. The Perron factors are then fixed. Each private link has independent tilted Haar law proportional to $\exp(t\,u\cdot q)$ on unit quaternions, with $0\le t\le6b$ from the six incident plaquettes and $u$ a unit quaternion. Thus $Z$ has conditional product density $\prod_e\rho_e$ in product Haar $\nu$, with fixed multipliers between the private links. This law, which depends on the retained field, is used throughout.

Let $\ell$ be the nonnegative integer representation degree (spin $\ell/2$). The degree-$\ell$ Fourier multiplier of a central single-link tilt is $I_{\ell+1}(t)/I_1(t)$ by the $SU(2)$ character integral. Translations are unitary on either side and inversion preserves these norm bounds. For clarity, for $j\ge1$ the ratio $I_{j+1}/I_j$ is the mean of $x$ under the probability proportional to $e^{tx}(1-x^2)^{j-1/2}dx$ on $[-1,1]$. This follows by differentiating the integral for $t^{-j}I_j(t)$, or termwise integration of the exponential. The mean increases in $t$ and decreases in $j$, since conditioning on $|x|$ gives $|x|\tanh(t|x|)$ and the next weight tilts by $1-x^2$. Integration by parts gives $(2j+1)\mathbb E x=t\mathbb E(1-x^2)\le2t(1-\mathbb E x)$. Consequently put
$$
    \beta=\left(\frac{I_2(6b)}{I_1(6b)}\right)^m
         \le\left(\frac{4b}{4b+1}\right)^m
         \le e^{-m/(4b+1)} .
$$
Fourier inversion and the private-link products give
$$
    \rho_e=1+\sum_{\ell\ge1}\rho_e^{(\ell)},\qquad
         \|\rho_e^{(\ell)}\|_\infty\le(\ell+1)^2\beta^\ell .        \tag{2}
$$
The two factors of the dimension in this estimate are the inversion coefficient and the trace bound. The laws and inequalities hold at every fixed retained configuration.

A retained decoration $D$ may be used in $F(Z,D)$ provided it is measurable in $\mathcal R$. For a physical cut statement $D$ uses only retained cut data, and the full observable must be gauge invariant. Extra invariances used in the next section must hold as functions of $Z$ **with $D$ fixed**. Covariance under simultaneous transformation of $D$ is insufficient for that step.

## 3. A uniform graph estimate

Let $B$ be any set of vertices at which no invariance is required. At each other vertex require invariance under its independent $SU(2)$ rotation on the incident segment endpoints, holding the decoration fixed. Call a nonempty connected edge set admissible if all its degree-one vertices belong to $B$. Assume each such set has at least $g$ edges. When $B$ is empty this includes the graph girth as a choice of $g$. Taking every vertex in $B$ permits $g=1$. If there are no admissible sets the averaged product density below is identically one.

Define total degree as the sum of the representation degrees in the $K$ segment variables, in **product Haar**. Suppose for each retained decoration value in use, $F(\cdot,D)$ has no components of total degree below an integer $r\ge1$. For $z_0\ge1$ put
$$
     x=z_0\beta<1,\qquad
     \delta(x)=\sum_{\ell\ge1}(\ell+1)^2 x^\ell
                  =\frac{1+x}{(1-x)^3}-1,\quad
     H=128(\Delta+1),\qquad H\delta(x)\le1/4.
$$
Then with $\mathcal L=\min\{1,z_0^{-2r}\exp[25K(H\delta(x))^{2g}]\}$,
$$
   \boxed{\displaystyle
    |\mathbb E[F\mid\mathcal R]|^2
         \le\mathcal L\,\mathbb E[|F|^2\mid\mathcal R].}           \tag{3}
$$
Every quantity on the right uses the original posterior. There is no factor from the dimension of a representation space or the number of components of $F$.

**Averaging over frames.** Replace $\rho_e$ in (2) by $1+h_{e,z}=1+\sum_{\ell\ge1}z^\ell\rho_e^{(\ell)}$. For $|z|\le z_0$ the centered part has sup norm at most $\delta=\delta(x)$. Write $q_z$ for the product of these factors averaged over the independent Haar rotations at the vertices outside $B$, with the conditional centers held fixed. The map acts on $Z$, preserves $\nu$, and preserves all the functions integrated in (3). Thus $q_1$ is the density that may be used for those integrals. It is strictly positive. All estimates are for the given retained data.

Expanding over edge subsets $S$ gives functions $w_S$ of sup norm at most $\delta^{|S|}$. Each is Haar centered in every used edge separately, even after the frame integral. Distinct connected components factor. A free vertex of degree one kills the term by Haar averaging that frame. Consequently every nonzero component is admissible. The number of connected $j$-edge sets containing a prescribed edge is at most $(8\Delta)^j$. Indeed root a spanning tree in the line graph at that edge, choose its ordered shape in at most $4^{j-1}$ ways, and choose each child among at most $2\Delta$ neighbors.

**Fourth moment.** In $\int |q_z|^4 d\nu$ a term vanishes if any edge of its union occurs just once, by the separate centering. Otherwise a union of $j$ edges costs at most $\delta^{2j}$ and at most $15^j$ assignments to the four factors. Every component in the union is admissible. Sum over collections of connected components, dropping their compatibility for this upper bound. The sum over collections of products of positive costs is bounded by the exponential of the single-component sum. Hence
$$
      \int |q_z|^4 d\nu\le
       \exp\!\left(K\sum_{j\ge g}(120\Delta\delta^2)^j\right)
                   \le \exp[2K(H\delta)^{2g}].                    \tag{4}
$$
The same count applies to conjugated factors.

**Inverse density.** Write $q_{1,G}$ for the product average on a subgraph $G$. For an edge $e$ of the original graph, the expansion of $q_1-q_{1,G\setminus e}$, with $G$ here the full graph, groups terms by the component $C$ containing $e$. Each group is $w_C q_{1,G\setminus V(C)}$, removing all edges incident to the vertices of $C$ in the second factor. Since the original factors are positive and bounded below by $1-\delta$, the ratio $q_{1,G\setminus V(C)}/q_1$ is at most $(1-\delta)^{-2\Delta |C|}\le 2^{|C|}$. This uses pointwise comparison before the frame average. Therefore
$$
       |q_1-q_{1,G\setminus e}|
            \le q_1\sum_{j\ge g}(16\Delta\delta)^j
            \le 2(H\delta)^g q_1 .
$$
Changing just the edge variable costs at most $8(H\delta)^g$ in $\log q_1$ by comparing both values with the deleted graph. Under product Haar, the bounded differences estimate gives for $V=\log q_1$
$$
       \mathbb E_\nu e^{t(V-\mathbb E_\nu V)}
                          \le e^{8t^2K(H\delta)^{2g}} .
$$
One can reveal the edges successively and use the exponential bound for a centered variable in an interval of length $8(H\delta)^g$ on each martingale increment. Since $\mathbb E_\nu e^V=1$, $\mathbb E_\nu V\ge-8K(H\delta)^{2g}$. It follows that $\int q_1^{-2}d\nu\le e^{48K(H\delta)^{2g}}$.

**Degree exclusion.** The analytic function $f(z)=\int F q_z\,d\nu$ vanishes to order at least $r$ at zero. The coefficient of $z^k$ has total representation degree $k$ before and after frame averaging, and Haar orthogonality applies also to complex conjugate coefficients. Uniform convergence on a slightly larger disk follows from $z_0\beta<1$. At this fixed regulator the conditional densities have positive minima, so conditional square integrability suffices. Hölder and (4) give
$$
 \begin{aligned}
 |f(z)|^2 &\le \mathbb E[|F|^2\mid\mathcal R]\int |q_z|^2/q_1\,d\nu\\
 &\le \mathbb E[|F|^2\mid\mathcal R]
       \left(\int |q_z|^4 d\nu\int q_1^{-2}d\nu\right)^{1/2}
 \le \mathbb E[|F|^2\mid\mathcal R]\,e^{25K(H\delta)^{2g}} .
 \end{aligned}
$$
Use the maximum modulus principle on $z^{-r} f(z)$ at $z=1$. Conditional Jensen gives the other bound by one. This proves (3).

## 4. Spectral consequences, including unbounded signals

For a physical cut observable, $\mathcal R$ includes both neighboring cuts. Integrating (3) and conditioning down to $X_{-1}$ gives
$$
      \|PF\|_\pi^2\le\mathcal L\|F\|_\pi^2,\qquad
      \|\Pi_e F\|_\pi^2\le e^{2e}\mathcal L\|F\|_\pi^2.           \tag{5}
$$
Since $P$ fixes constants, **both inequalities** also hold with $F$ replaced by $F-\mathbb E_\pi F$. For the first subtract $|\mathbb E_\pi F|^2$ on the two norm squares before using $\mathcal L\le1$, then apply the band estimate to the centered version. For bounded $F$, integrating (3) between arbitrary left and right states on the adjacent cuts also gives
$$
       \|P\,\operatorname{Mult}_F P\|
               \le\sqrt{\mathcal L}\,\|F\|_\infty,\qquad
       \|\Pi_e\,\operatorname{Mult}_F\Pi_e\|
               \le e^{2e}\sqrt{\mathcal L}\,\|F\|_\infty .
$$
Indeed the absolute form is at most $\sqrt{\mathcal L}\|F\|_\infty$ times the unmarked form between the absolute endpoint states, and $P$ has inverse norm at most $e^e$ on the band. These bounds never replace the stationary posterior by independent Haar measurements.

**All graph readings.** For a cubic grid without decorations, subtract the product Haar mean first. Every nonzero representation support then has size at least four. To see this, at a vertex meeting just one nontrivial representation, integrating the gauge action annihilates that whole part. Every remaining nonempty support contains a cycle, and the shortest cycle has length four. The same proof gives degree at least $g$ for any of the graphs of §3 with the indicated invariances. For fixed $\Delta,g$ put $x=c_0 K^{-1/(2g)}$, with $c_0$ small enough that $H\delta(x)\le K^{-1/(2g)}/4$ using $\delta(x)\le22x$ on $[0,1/2]$. Whenever $\beta\le x$ take $z_0=x/\beta$ and $r=g$. Thus (3)–(5) hold with
$$
                        \mathcal L\le C_{\Delta,g} K\beta^{2g}.   \tag{6}
$$
Centering in (5) removes the original Haar subtraction exactly. A general retained dressing can introduce a nonconstant Haar average depending on $D$. In that case (5) applies to $F-\int F(z,D)d\nu(z)$, with any stationary mean subsequently removed. No suppression of that retained term is inferred.

For the cubic grid, $K=3\lfloor n/d\rfloor^3$, $\Delta=6$ and $g=4$. In §1, $K\beta^8\le\exp[(3\gamma-2c+o(1))b]\to0$, so the condition $\beta\le x$ holds eventually and (6) proves (1). More precisely the exponent controlling (6) is
$$
            \log K-\frac{8(d-2)}{4b+1}.
$$
Even at the borderline $d=3\gamma b^2/2+O(b)$ this gives $\mathcal L=O(b^{-6})$ if $\log n=\gamma b+O(1)$, since $\log K=3\gamma b-6\log b+O(1)$. There is no restriction on the number of stationary cut coordinates omitted from the reading.

## 5. A smaller mesh and the surviving space

Take $z_0=2$, $H\delta(2\beta)\le1/4$ and $r\ge1$. Once $r\ge 50K(H\delta(2\beta))^{2g}$, (3) gives $\mathcal L\le e^{-r/2}$. This applies to arbitrary superpositions of Fourier components of total degree at least $r$. For example with $m\ge C b$ for a sufficiently large constant, one may keep a fixed positive fraction of $K$ as the threshold $r$ and obtain exponential exclusion in $K$. Taking $m\sim C b\log b$ on cubic grids gives $K(H\delta(2\beta))^8\le K b^{-2C+o(1)}$, allowing a vanishing fraction. The same formulas hold for decorated cut readings with the appropriate $B$ and $g$.

For undecorated gauge-invariant readings this yields a finite rank approximation. Write $p=d\operatorname{Law}_\pi(Z)/d\nu$ for the **actual** graph density, strictly positive and bounded above and below at each fixed regulator by positivity and compactness. It is gauge invariant. Let $V_{<r}$ be the gauge-invariant Haar polynomials of total degree below $r$. In $L^2(p\,d\nu)$ use orthogonal projection $Q$ onto
$$
                  p^{-1} V_{<r},\qquad
           \operatorname{rank} Q\le {4K+r-1\choose r-1}.
$$
Indeed $(\ell+1)^2\le{\ell+3\choose3}$, so counting all matrix coefficients before imposing gauge invariance gives the displayed bound by a generating function. The orthogonal complement of this **density-divided** subspace is precisely the graph space of Haar degree at least $r$, by cancellation of $p$ in the pairing. Let $J$ embed graph readings isometrically on the cut. Then
$$
          \|\Pi_e J-\Pi_e J Q\|
              = \|(I-Q)J^*\Pi_e\|\le e^e\sqrt{\mathcal L}.          \tag{7}
$$
For the example $m\sim C b\log b$ take the least integer $r$ above both the displayed threshold and $b$. On exponentially growing cubes the log rank is at most $K b^{-2C+o(1)}$. This bounds how many independent low-energy signals can be seen from the grid to the indicated precision. It gives no lower bound on the gap of the retained subspace. Projecting orthogonally onto the ordinary low-degree polynomials in the actual graph law would impose a different condition on the residual.

## 6. A binomial comparison and a limitation of uniform conditioning

There is also a direct estimate with **no vertex symmetry**. Suppose the conditional segment densities satisfy $|\rho_e-1|\le\delta_0<1$; one may take $\delta_0=\delta(\beta)$ from (2) where applicable. If each Haar component of $F$ uses at least $s$ distinct segment variables, then
$$
  |\mathbb E[F\mid\mathcal R]|^2
       \le\Pr\{\operatorname{Bin}(K,\delta_0^2)\ge s\}
                                  \mathbb E[|F|^2\mid\mathcal R].   \tag{8}
$$
Here arbitrary dependence on the retained data is allowed with the Haar condition imposed separately on each fiber.

To prove it, work in the conditional product Hilbert space. Put $h_e=1/\rho_e$ and decompose the constant one into its projection onto $h_e$ and its perpendicular part. The latter has squared norm
$$
            p_e=1-\left(\int \rho_e^{-1}\,d\nu_e\right)^{-1}
                              \le\delta_0^2 .
$$
Indeed $1/x\le(2-x)/(1-\delta_0^2)$ on $[1-\delta_0,1+\delta_0]$. A tensor with fewer than $s$ perpendicular slots is orthogonal to $F$. After moving its pairing to product Haar, $h_e\rho_e=1$ on all other slots. Expanding the constant one thus bounds the squared prediction ratio by the probability of at least $s$ successes with independent probabilities $p_e$, which proves (8). In fact this latter probability is the exact squared norm on the full indicated subspace. In a perpendicular slot the condition is precisely zero Haar mean; equivalently the span of all tensors with fewer than $s$ perpendicular slots is the density-divided space of Haar functions involving fewer than $s$ variables.

**Why a count of components matters.** Use $M$ disjoint simple coarse cycles of $g$ segments each, $K=gM$, with $m$ private links per segment. Set the retained field identically one. Then each private law has strength exactly $6b$ at the identity. The cycle products are independent and central. Write $q$ for the Haar density of one oriented product around a cycle. Its nonconstant character of degree one has expectation $2\beta^g$. Also $\|q-1\|_\infty\le\delta(\beta^g)$ by (2). For small $\beta$, the success probability $p_*=1-(\int q^{-1})^{-1}$ therefore satisfies
$$
                         c_g\beta^{2g}\le p_*\le C_g\beta^{2g}.
$$
For the lower bound use $\int q^{-1}-1=\int(q-1)^2/q$, $q\le2$ and $\|\chi_1\|_{L^2(\mathrm{Haar})}=1$. For the upper bound use the chord estimate in (8). The exact binomial projection proof applies even to class functions of these cycles, since $q$ and the two projections of one are central. A nonconstant degree on a cycle enters that same degree on each of its $g$ edges, by the representation product rule along the path. Thus the class-function space of cycle support at least $s$ lies inside total segment degree at least $gs$, and its squared conditional prediction norm is exactly $\Pr\{\operatorname{Bin}(M,p_*)\ge s\}$. In particular if $M p_*\to\infty$ and $s\le M p_*/2$, this norm tends to one.

The identity exterior is a test of a uniform conditional bound. At each fixed cutoff the relevant tilted kernels depend continuously on the retained links, so the same obstruction up to arbitrarily small error occurs in neighborhoods of positive probability. It does not imply that such exterior fields have significant probability in the stationary law. This example limits this proof technique, without exhibiting a slow physical state.

## 7. Checks

Run `python3 -B scripts/wilson_graph_exclusion.py` to reproduce the [finite record](data/wilson_graph_exclusion.json). The [program](scripts/wilson_graph_exclusion.py) checks the private-link geometry, frame averaging and girth on a pair of binary squares, the exact conditional projector on a nonuniform finite product, and the constant arithmetic. These finite tests do not decide a continuum spectral gap.

