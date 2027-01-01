# Neutral Wilson correlations and finite matrices on exponentially growing cubes

21 December 2026 · Research draft · [Parity reduction](WILSON_NEUTRAL_REDUCTION.md) · [Finite checks](scripts/wilson_neutral_extension.py) · [Data](data/wilson_neutral_extension.json)

**Scope.** The parity reduction can retain the joint law of the continuous link observations on a whole periodic history. There is also a deterministic construction of a finite matrix for the first neutral gap after the electric parity restriction. It uses only the ordinary isotropic four-dimensional SU(2) Wilson weights. The remaining problem is to control the second eigenvalue. Neither the entropy estimate nor the finite reduction proves a physical mass gap.

## 1. Results and scales

Use [the same cubes and parity checks](WILSON_NEUTRAL_REDUCTION.md#1-construction-and-scale). Write $b$ for the Wilson coefficient, $8\mid n$, $V=n^3$, $3\pi^2/11\le(\log n)/b\le C_*$, and let $b$ tend to infinity. The full physical transfer $P_{\rm f}$ and its neutral restriction $P$ have vacuum eigenvalue one. Set
$$
 H_m=\operatorname{Tr}P_{\rm f}^m,\qquad Z_m=\operatorname{Tr}P^m .
$$
For each fixed $0<\eta<5$, the group of allowed link flips has size $M$. Its character projector $\Pi_\chi$ retains at most $O(b^2 V e^{-\eta b})$ free parity bits out of $2V-2$. The trivial character means the affine family containing the all-even record.

* For even $6\le T\le e^{A b}$ with any fixed $A$, prescribe a possibly different character at every tick. Replace the outgoing kernel $P$ by $M\Pi_{\chi_u}P$. The resulting periodic law on **all continuous spatial cuts** differs from the ordinary neutral law by at most $e^{-c b^2}$ in total variation norm. For nontrivial characters this compares signed measures. In particular all bounded neutral correlation functions, including products of arbitrarily many unit-bounded observations, have that additive accuracy.
* For one fixed character let $m$ be any even integer in the same range. There is a real positive semidefinite matrix $F$ with strictly positive entries for the trivial character. If $q_i(F)$ are its ordered eigenvalues divided by its top eigenvalue, padded by zeros, and $q_i$ those of $P$, then
$$
 \boxed{\quad \sup_i|q_i(F)-q_i^m|\le e^{-c b^2},\qquad
               \log\dim F\le\log H_m+2b^2+O(1).\quad}               \tag{1}
$$
  Its construction starts with a finite one-tick matrix of size $\exp(O(V))$ and takes $\exp(O(V))$ exact real arithmetic operations, allowing square roots, exponentials, cosines and comparisons. This is a dimension bound and a finite construction. It does not bound machine precision or make the computation practical.
* Testing [N21](../yang_mills_mass_gap/circle/plaquette_gap_20261211/physical/neutral/target.md) is equivalent to testing the first energy of this one matrix divided by $m$, whenever $\limsup(\log m)/b<3\pi^2/11$. Indeed the capped energies $-\log\max(q_1(F),1/2)/m$ and $\min(-\log q_1,(\log 2)/m)$ differ by at most $2e^{-c b^2}/m$. Multiplication by $n$ leaves a negligible error and the cap itself passes the exponential test.

For instance, a bound $\log H_m\le C V b^{-3/4}\log^C(2+b)$ at even $m\asymp b^{1/4}$ immediately gives the same order for $\log\dim F$. With the separate analytic input (110.1) of the [companion program](../yang_mills_mass_gap/circle/PROGRAM.md), even $m=b^{\gamma+o(1)}$, $0<\gamma<1/11$, gives $\log\dim F\le(\pi^2/15+o(1))V/m^3$. The [large-volume thermal argument](WILSON_LARGE_VOLUME_THERMAL.md#1-claims-for-review) proposes the first bound and extends the coefficient in the second through all fixed $0<\gamma<1/4$. These are conditional substitutions into (1). The trace condition imposed in §4 also gives $\dim F\ge(1-o(1))H_m/8$, so the leading coefficient of $\log\dim F$ equals $\pi^2/15$ in units of $V/m^3$ throughout whichever coefficient range is available.

The comparison points are the companion's equation (108.12) for a spin matrix with log rank $2V\log b+O(V\log\log b)$, its equation (113.7) for short-slab sample lists with the latter leading thermal count, and its [one-tick trace bound](external/yang_mills/AdjacentWilsonPartitionRatiosFromTheOneTickPhysicalTrace.txt). Here the one-tick construction has log size $O(V)$, includes any prescribed parity character, and resolves every ordered level to arbitrary $e^{-aV}$ additive tolerance before thermal compression. The final matrix uses a deterministic choice of weighted rows. Only for the thermal count do we need a stronger input on $H_m$.

## 2. A whole-history comparison

Extend the neutral kernel to all link configurations by gauge averaging and averaging over the eight global center signs at one end. This projection commutes with the bare transfer, so the resulting kernel is nonnegative and vanishes as an operator on the orthogonal complement of the neutral space. Let $\mu$ be its unnormalized periodic path measure of mass $Z_T$ and $\nu$ the prescribed replacement from §1. Use total variation norm $\sup_{|f|\le1}|\int f\,d(\nu-\mu)|$.

Expand every $M\Pi_{\chi_u}$ as a signed sum over the allowed boundaries $J_u=dS_u$. Each word after removing its coefficient is a **nonnegative density**, with the zero word exactly $\mu$. On integrating, the neutral projector reduces to one average over a global closed twist by commutation. Adding that twist to the chosen representative on one slice leaves every $J_u$ intact. Thus [the signed Wilson integral bound (2)](WILSON_NEUTRAL_REDUCTION.md#2-a-spacetime-estimate-for-the-whole-error) applies with the same face counts. This also works when some slices are empty. The prism and reflection arguments depend only on the marked faces and the coboundary of the signs. For zero marks the same averaging gives
$$
                H_T/8\le Z_T\le H_T
$$
by the identity twist and nonnegativity, and by spectral inclusion.

For any specified set of $j$ active spacetime boxes the [defect sum](WILSON_NEUTRAL_REDUCTION.md#3-summing-the-defects) is at most $H_T e^{-c_0 b^2 j}$. If there are $B$ boxes per slice, sum over every nonempty subset of the $BT$ boxes. This proves
$$
 \|\nu-\mu\|_{\rm TV}/Z_T
   \le 8\big[(1+e^{-c_0 b^2})^{BT}-1\big]\le e^{-c b^2}.           \tag{2}
$$
Here $\log(BT)=O(b)$. Dividing each measure by its own mass costs at most a factor $2/(1-e^{-c b^2})$, absorbed by reducing $c$. The trivial character gives a genuine nonnegative law. An observable on a cut has the indicated location **before** its outgoing flip. The comparison applies to the cuts in the written product of kernels, without an extra projection on either side of an observable.

For a constant character put $P_\chi=M\Pi_\chi P\Pi_\chi$. Cyclicity and idempotence give $\nu(1)=\operatorname{Tr} P_\chi^T$. Hence for all such even clocks
$$
 \operatorname{Tr}P_\chi^T=(1+O(e^{-c b^2})) Z_T,\qquad
 \sup_i|\lambda_i(P_\chi)-q_i|\le e^{-c b^2}.                       \tag{3}
$$
The second assertion follows from [the earlier operator estimate (1)](WILSON_NEUTRAL_REDUCTION.md#1-construction-and-scale) and the common nonzero spectra of the two Gram products. The first assertion needs the sum over histories. The second alone would give no useful trace error in this dimension.

## 3. A one-tick positive cubature of log size $O(V)$

Here are details of the finite construction behind (1). They also apply without parity restriction by choosing the identity group. Fix any $a>0$. Write $K$ for the neutral kernel with unnormalized kinetic factors and $\Lambda$ for its Perron eigenvalue. We construct a positive semidefinite matrix $B$ such that
$$
   \sum_{i\ge0}|\lambda_i(B/\Lambda)-\lambda_i(P_\chi)|
       \le e^{-aV},\qquad \dim B\le e^{C_a V}.                       \tag{4}
$$
Zero padding is understood. The algorithm uses no value of $\Lambda$.

### Haar and tree factors

Identify links with unit quaternions. Write $s(u)=1-\operatorname{Re}u$, $S(X)=\sum_p s(X_p)$ over spatial faces and $w(X)=e^{-bS(X)/2}$. The raw kinetic kernel is $k(X,Y)=\exp[b\sum_e(X_e\cdot Y_e-1)]$. Write $z_\beta=\int e^{-\beta s(u)}du\asymp\beta^{-3/2}$ for $\beta\ge1$, by the $\sin^2\theta$ radial density. With $\tau=b^{-9V/2}$,
$$
     e^{-100V}\tau\le\Lambda\le z_b^{3V}\le e^{CV}\tau .
$$
The raw $wkw$ has a unique positive top state by strict kernel positivity, invariant under site gauges and closed flips. Test its Rayleigh quotient on the product of identity balls of angular radius $b^{-1/2}$. Each ball has mass at least $0.05b^{-3/2}$ for $b\ge1$, by $\sin\theta\ge2\theta/\pi$ on $[0,1]$. Each magnetic angle is at most $4/\sqrt b$ and each kinetic angle at most $2/\sqrt b$. The upper bound uses $w\le1$.

Gauge-fix a tree, leaving $r=2V+1$ links with product Haar measure for integration of invariant functions. Choose all nonwrapping direction-1 edges and complete a tree in the base plane. Retain the $p=2(n-1)n^2$ faces in directions $12,13$ along the nonwrapping steps in direction 1. Starting with the other $r-p$ free links, each face introduces exactly one link at the next plane. Thus
$$
                   \int e^{-\beta S(X)}\,dX\le z_\beta^p.           \tag{5}
$$
The unused powers cost $O(n^2\log b)=o(V)$ in all log estimates here. The [companion tree argument](external/yang_mills/AdjacentWilsonPartitionRatiosFromTheOneTickPhysicalTrace.txt) gives $2V-2$ pivots if desired. Choose representatives of sign flips trivial on the tree by adding vertex coboundaries. Their action on free coordinates preserves Haar measure.

### An analytic feature with the physical gauge factor

Let $x$ collect the $12V$ real quaternion coordinates. Use the real feature vector
$$
  \phi(x)_\alpha=e^{-3bV/2}\,b^{|\alpha|/2}x^\alpha/\sqrt{\alpha!},
                 \qquad \alpha\in\mathbb N^{12V}.
$$
Its Gram kernel is $k$. Site gauges and closed flips act orthogonally on $x$, hence on the symmetric tensor powers defining this vector. Let $Q$ be their orthogonal averaging projection. Then $f(X)=w(X)Q\phi(X)$ has Gram kernel $K$. Form
$$
   g(X)=M^{-1/2}\sum_J\chi(J) f(D_{S(J)}X),\qquad
   R=\int g(X)g(X)^{\mathsf T}\,dX .
$$
The Gram kernel of $g$ is $M\Pi_\chi K\Pi_\chi$. Consequently $R/\Lambda$ has precisely the nonzero spectrum required in (4). The integral can be taken in tree coordinates since $g$ is invariant under site gauges.

Use the eight radial charts of the faces of $[-1,1]^4$ on each sphere, giving their boundaries any fixed assignment up to Haar null sets. For example one chart is
$$
 u(t)=(1,t)/\sqrt{1+t\cdot t},\quad t\in[-1,1]^3,\qquad
 dU=\frac{dt}{2\pi^2(1+t\cdot t)^2}.
$$
The density follows by taking the square root of the induced metric determinant. Subdivide every interval into $\lceil\sqrt b\rceil$ equal pieces. In a product cell extend radially from its chart center $t_0$ to $t_0+\zeta(t-t_0)$, $|\zeta|\le2$. The charts and density are holomorphic there for large $b$, with density bounded by $C$ per link. The complex quaternion $u$ stays within $C/\sqrt b$ of its real center and satisfies $u\cdot u=1$ bilinearly. Its Hermitian squared norm is $1+2|\operatorname{Im}u|^2\le1+C/b$. This holds also for a plaquette product, using quaternion conjugation extended linearly for inverse links. Thus $|w|\le e^{CV}$ since each scalar real part is at most $1+C/b$.

The stronger kinetic estimate needed here is
$$
                    \|Q\phi(x)\|^2\le e^{CV} b^{-3(V-1)/2}.         \tag{6}
$$
In the Hermitian inner product with a real orbit transformation $U$ the absolute exponential has log
$$
 b(\|x\|^2-3V)-\tfrac b2\|x-Ux\|^2
       \le CV-\tfrac b4\|x_0-Ux_0\|^2 ,
$$
where $x_0$ is the real cell center. Average over $U$ and retain only the tree edges. Integrate site gauges from the leaves to the root, gaining $z_{b/2}$ per tree edge for every fixed closed flip. This proves (6), also after any fixed sign change of $x$. The feature series converges in Hilbert norm locally uniformly by its exponential norm formula. Use the bilinear transpose in $g g^{\mathsf T}$ for this holomorphic extension. Its trace norm, including the chart density, is bounded by $e^{CV}b^{-3(V-1)/2}$ since $M\le 2^{2V}$.

### Cells, moments and error

Retain a spatial cell if its center $X_0$ satisfies $b S(D_S X_0)\le L V$ for at least one allowed sign word. Price is half squared chordal distance to the identity. Changing variables within the cell changes every plaquette by at most $C/\sqrt b$. Hence throughout retained cells some signed action is at most $(2L+C)V$, and on discarded cells every signed action exceeds $(L/2-C)V$. For discarded cells use $\|g\|^2\le\sum_J\|f(D_{S(J)}X)\|^2$, retain half the magnetic exponential for (5) and use (6). The omitted trace norm is at most
$$
     e^{(C-L/4)V} b^{-3(V-1)/2} z_{b/2}^p
               \le e^{(C'-L/4)V}\tau .
$$
The retained coordinate volume is at most $e^{C_L V} b^{-3p/2}$ by (5), sign invariance of Haar and the bounded inverse chart density. Each product cell has volume at least $e^{-CV} b^{-3r/2}$, so there are at most $e^{C_L' V}$ cells.

On each retained cell take a positive cubature for coordinate Lebesgue measure exact through **total degree** $d=\lceil D V\rceil$. Multiply the weights at its nodes by the Haar density. Along the complex line above, the Taylor coefficients of order $j$ of the density times $gg^{\mathsf T}$ are homogeneous polynomials of degree $j$ in the displacement. Cauchy's inequality with radius two bounds the sum of trace norms beyond degree $d$ at the real endpoint by $2^{-d}e^{CV} b^{-3(V-1)/2}$. Positivity and exactness bound the integrated error by twice this times the retained volume, at most $2^{-d} e^{C_L''V}\tau$. Choose $L$ and then $D$ large enough in terms of $a$. This proves (4) for the weighted Gram matrix of the node vectors with the exact gauge integration, with room to spare. We used the trace-norm eigenvalue inequality for self-adjoint trace-class operators, equivalently the finite-dimensional inequality followed by finite-rank approximation.

### Finite evaluation of every entry

The following details remove both high-dimensional integrations from the construction.

1. To generate the retained cells, loop over sign words. First enumerate the $r-p$ base links at cost $e^{O(n^2\log b)}$. Add the pivot links in order, discarding prefixes whose cumulative retained face cost exceeds $LV$. At any prefix of length $j$ the corresponding Haar volume in the $j$ new links is at most $e^{C_L V}z_b^j$ by the same cell enlargement and triangular integration, with earlier base centers fixed. Each new cell has Haar volume at least $c b^{-3/2}$ per link. Thus every stage has $e^{O_L(V)}$ prefixes. Trying all $O(b^{3/2})$ next cells and checking the final action is allowed within this bound.
2. In $k=O(V)$ coordinates the moment vector through total degree $d$ has $\binom{k+d}{d}=e^{O_D(V)}$ entries. For a single uniform probability coordinate on $[-1,1]$, use $\theta_i=(2i-1)\pi/(2h)$, nodes $\cos\theta_i$, $1\le i\le h=d+1$, and weights
$$
   h^{-1}\left(1-2\sum_{j=1}^{\lfloor(h-1)/2\rfloor}
                       \frac{\cos(2j\theta_i)}{4j^2-1}\right).
$$
   These are positive by telescoping the absolute coefficients. Discrete cosine orthogonality gives the exact uniform moments of $\cos(l\theta)$ for $0\le l<h$, namely one at zero, zero for odd $l$, and $1/(1-l^2)$ otherwise. Rescale to each interval. Add one coordinate at a time and after each tensoring eliminate linear dependences among the moment columns. Move weights along a dependence until one vanishes while keeping all nonnegative. The constant moment guarantees both signs. This preserves all required moments and bounds the list by the moment dimension at every stage. Fixed pivot and tie orders make the method deterministic.
3. For each pair of real node configurations, the physical kinetic kernel averages $k(X,UY)$ over site gauges and eight signs. Subdivide the $V$ site gauges by the same charts. Retain cells for which the **tree** contribution to $- \log k$ at the center is at most $L'V$. Leaf integration as in (6) bounds the omitted integral by $e^{(C-L'/4)V} b^{-3(V-1)/2}$. It bounds the retained volume by $e^{C_{L'}V} b^{-3(V-1)/2}$. Generate these cells from the root outward exactly as in step 1. Holomorphic extension gives $|k|\le e^{CV}$ on each doubled cell by the quaternion norm estimate. Applying step 2 and Cauchy's inequality as above gives absolute entry error $\le e^{-lV}b^{-3(V-1)/2}$ for arbitrary fixed $l$, choosing $L'$ and the total degree accordingly.
4. Let $s$ be the spatial node count and $\alpha_i>0$ the density-adjusted weights. Their sum is at most $e^{C_L V}b^{-3p/2}$. The error of the symmetrized matrix after all sign sums has trace norm at most
$$
 \sqrt{s}\,M e^{-lV} b^{-3(V-1)/2}\sum_i\alpha_i ,
$$
   by the Frobenius bound. Choose $l$ after the spatial rule so this is at most $\tau e^{-(a+105)V}/s$. Add that last scalar times the identity to guarantee positive semidefiniteness. The resulting extra trace error is negligible in (4). For the trivial character the entries are strictly positive, since site gauges can always match all tree links and a cell near such a match is retained. All integrands for those entries have positive weights.

The one-tick construction uses $e^{O_a(V)}$ operations in the indicated model. Take $L,D,L',l$ successively as sufficiently large fixed constants depending on $a$. The large-volume inequalities give no numerical threshold for when the asymptotic estimates take effect.


## 4. Deterministic selection from a short slab

Use (4) with $a=1$ and write $D=B^m$. The scalar $\Lambda$ cancels in all decisions below. For the exact comparison, the $\ell^1$ error of the ordered eigenvalues after taking powers of $B/\Lambda$ is at most $m(1+e^{-c b^2}+e^{-V})^{m-1} e^{-V}$, by (3)–(4). Consequently
$$
  R_D=\frac{\operatorname{Tr}D}{\|D\|}
            =(1+O(e^{-c' b^2})) Z_m,\qquad
 \sup_i|\lambda_i(D)/\|D\|-q_i^m|\le e^{-c' b^2}.                 \tag{7}
$$
Here $m\le e^{A b}$ and $Z_m\ge1$.

We give the matrix selection proof to specify both count and construction. It uses the two moving barriers of Batson, Spielman and Srivastava with the target matrix itself in the potentials.

**Lemma.** Suppose $A=\sum_i v_i v_i^{\mathsf T}$ is a finite real positive semidefinite matrix of norm one. For $0<\delta<1/4$ one can select at most $\lceil 4\operatorname{Tr}(A)/\delta^2\rceil$ terms with positive reweighting to form $\widehat A$ with $\|\widehat A-A\|\le 2\delta$.

Put $\alpha=\delta/4$, $u=\operatorname{Tr}(A)/\alpha$ and start with $X=0$ at step $j=0$. Maintain strict barriers
$$
 (1-\delta)j A-u I < X < (1+\delta)j A+u I
$$
and potentials $\operatorname{Tr}(A G^{-1})\le\alpha$ for both positive gaps $G$ to the barriers. Move the barriers to step $j+1$ before updating $X$. Denote the two new gaps by $G_+,G_-$, with upper gap equal to upper barrier minus $X$. The lower gap stays positive because the old potential bounds the norm of $G^{-1/2}A G^{-1/2}$. The new lower potential is at most $\alpha/(1-(1-\delta)\alpha)$. Let $\Delta_+$ be the decrease in upper potential and $\Delta_-$ the increase in lower potential due to the move. Both are positive. Diagonalizing the old $G^{-1/2}A G^{-1/2}$ shows
$$
 \Delta_+\ge(1+\delta)\operatorname{Tr}[(A G_+^{-1})^2],\qquad
 \Delta_-\le(1-\delta)\operatorname{Tr}[(A G_-^{-1})^2].
$$
Indeed each eigenvalue $x$ changes to $x/(1+(1+\delta)x)$ above and $x/(1-(1-\delta)x)$ below. Define
$$
 U_i=\frac{v_i^{\mathsf T}G_+^{-1} A G_+^{-1}v_i}{\Delta_+}
                                      +v_i^{\mathsf T}G_+^{-1}v_i,\quad
 L_i=\frac{v_i^{\mathsf T}G_-^{-1} A G_-^{-1}v_i}{\Delta_-}
                                      -v_i^{\mathsf T}G_-^{-1}v_i .
$$
Summing yields
$$
 \sum_i U_i\le\frac1{1+\delta}+\alpha
       <\frac1{1-\delta}-\frac{\alpha}{1-(1-\delta)\alpha}
       \le\sum_i L_i .
$$
Take any $i$ with $L_i>U_i$ and add $t v_i v_i^{\mathsf T}$ with $1/t=(U_i+L_i)/2$. The upper gap remains positive since $1/t>v_i^{\mathsf T}G_+^{-1}v_i$. The rank-one inverse formula gives an upper potential increase at most $\Delta_+$ and a lower decrease at least $\Delta_-$. This restores both bounds. After $k=\lceil u/\delta\rceil$ steps the barriers show $\|X/k-A\|\le\delta+u/k\le2\delta$.

**Application with trace control.** Choose $h$ by doubling from one to the least power of two at least $\max(1,\log_2\dim D)$, and $s=(\operatorname{Tr}D^h)^{1/h}$, so $\|D\|\le s\le2\|D\|$. Apply the lemma to the doubled columns
$$
 v_{i,\pm}=\frac1{\sqrt2}
       \begin{pmatrix} B^{m/2} e_i/\sqrt s\\
                         \pm\sqrt{D_{ii}/\operatorname{Tr}D}
       \end{pmatrix},\qquad
 A=(D/s)\oplus 1 .
$$
Coalesce the signs and absorb the factor $1/2$ into positive weights $\rho_i$ on the selected indices. The first block gives
$$
 \big\|B^{m/2}\operatorname{diag}(\rho)B^{m/2}-D\big\|
                \le 2\delta s\le 4\delta\|D\| .
$$
The scalar block gives $|\sum_i\rho_iD_{ii}/\operatorname{Tr}D-1|\le2\delta$. Take
$$
                      F_{ij}=\sqrt{\rho_i\rho_j}\,D_{ij}
$$
on the selected indices. Its nonzero eigenvalues are those of the displayed weighted operator. Thus all ratios change by at most $8\delta$, and
$$
 \frac{1-2\delta}{1+4\delta} R_D\le \dim F
           \le \left\lceil4(R_D+1)/\delta^2\right\rceil .
$$
The lower bound uses the trace guarantee. It does not bound the size needed for a first-gap test alone. Taking $\delta=e^{-b^2}$ proves (1) by (7), with a smaller $c$ if needed. The column selection takes $e^{O(V)}$ operations since $b^2=o(V)$, and each step scans the finite list and inverts positive definite matrices. For the trivial character the entries remain strictly positive on taking powers and restricting.

## 5. A lower bound for the one-tick accuracy requirement

For the **original neutral** transfer and some fixed $C_1,c_1>0$ at least $\exp(c_1 V)$ eigenvalue ratios exceed $e^{-C_1 V}$. Thus the $O(V)$ log size in (4) has the correct order for sufficiently demanding exponential one-tick accuracy. This argument concerns levels much deeper than the first gap.

Take the $l=V/4$ disjoint $12$ faces based at even first and second coordinates, for every third coordinate. Each has a free link outside the gauge tree. Choose a binary code of length $l$ and minimum distance at least $l/4$ with $\exp(cV)$ words. Greedily deleting Hamming balls suffices since $\sum_{j\le l/4}\binom l j\le (4/3)^l 3^{l/4}<2^l$ with an exponential margin. For a word, start with identity links and on the chosen free link of each face carrying a one put a rotation of angle $R/\sqrt b$, with $R>8$ fixed and large. Let $E_i$ be product angular balls of radius $1/\sqrt b$ on the free links about the resulting configuration. They are disjoint for large $b$, have common Haar mass $\rho\ge e^{-CV}b^{-3r/2}$, and satisfy $b S\le C_R V$.

Work on all tree-coordinate functions with the kernel already projected onto gauge and center invariants. The nonzero spectrum is unchanged, as is also seen from the feature integral in §3. Test with the orthogonal functions $\mathbf1_{E_i}/w$. In their form matrix $J$ the magnetic weights cancel. For $X,Y$ in the same set, retaining the identity global twist and restricting every gauge variable to its identity ball gives
$$
                    J_{ii}\ge \rho^2 e^{-CV} b^{-3V/2}
$$
with $C$ independent of $R$. For different words the conjugacy angles on at least $l/4$ disjoint faces differ by at least $(R-8)/\sqrt b$, even after arbitrary site gauges and closed signs. The sum of the four relative link angles on each such face dominates the angle difference by the group triangle inequality. Since $1-\cos\theta\ge2\theta^2/\pi^2$ for $0\le\theta\le\pi$, half the kinetic cost gives a factor $e^{-c(R-8)^2 V}$. Use the other half for the gauge tree integration, giving
$$
                  J_{ij}\le \rho^2 e^{CV-c(R-8)^2V} b^{-3(V-1)/2}.
$$
Choose $R$ large enough that the off-diagonal row sums are below half the common diagonal lower bound, even for $2^l$ words. Each squared test norm is at most $\rho e^{C_R V}$. The Rayleigh quotient on their span divided by $\Lambda\le e^{CV}\tau$ is therefore at least $e^{-C_1 V}$ after enlarging $C_1$, since $\log b=o(V)$. Min–max proves the claim.

## 6. Verification boundary

The [replay](scripts/wilson_neutral_extension.py) checks the tree pivots and separated faces, the total-degree moment rule on a small cube, the two-barrier algorithm and a finite signed periodic example. These are checks of individual calculations. The Wilson estimates are analytic arguments for review. In particular (1) still leaves a spectral inequality on matrices of rapidly growing size.

