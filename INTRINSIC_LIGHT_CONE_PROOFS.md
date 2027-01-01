# Intrinsic light cones · Technical companion

18 December 2026 · [Results, experiments and scope](INTRINSIC_LIGHT_CONE.md)

The arguments below concern a conditional continuation law on a finite seed. The main estimates are asymptotic for independent points at fixed positive duration. Section 5 distinguishes mathematical statements from what was checked by Lean. Sections 6–7 treat a separate attempt to patch the harmonic law.

## 1 · Reconstructing the clock and subtracting time

Take a static product $[0,T]\times X$ with product probability measure $dt/T$ times normalized spatial volume. Write $r=t/T$. For the main case $X=S^{d-1}$ of radius one, $2\le d\le8$. The other example is $(\mathbb R/2\pi\mathbb Z)^3$ with the product Euclidean metric. Assume $0<T\le\pi$. Order two events by the strict inequality $t_j-t_i>d_X(x_i,x_j)$ with future time increasing. This is the ordinary light cone of a static product, as in the [Einstein static metric](https://preprints.ihes.fr/storage/solodukhin.pdf#page=4).

Let $g(a)$ be the fraction of a spatial ball of radius $a$, independent of its center, and $V(t)=\int_0^t g(a)\,da$. With $P_{ij}=1$ when $j\prec i$, the conditional expectation of the difference between past and future counts divided by $n-1$ is

$$
 h(r)=[V(Tr)-V(T(1-r))]/T,\qquad h'(r)=g(Tr)+g(T(1-r)).
$$

The minimum derivative is positive at fixed $T$. Conditional Hoeffding bounds, a union bound over vertices, and concentration of the uniform empirical CDF give $\max_i|\hat r_i-r_i|=O_p(\sqrt{\log n/n})$ for the midrank estimator. Indeed vertices can change relative order only within that uncertainty in $h$, which is also a uniform uncertainty in $r$. A grid of mesh $1/n$ suffices for the CDF bound by monotonicity.

Let $C=P+P^\mathsf T$ and $s_{ij}=|r_i-r_j|$. On off-diagonal pairs $\mathbb E(C_{ij}\mid r_i,r_j)=G(s_{ij})$ where $G(s)=g(Ts)$. Regress $C$ on $\hat s_{ij}=|\hat r_i-\hat r_j|$ over nondecreasing $[0,1]$-valued functions. The code groups identical gaps before [weighted isotonic least squares](https://docs.scipy.org/doc/scipy/reference/generated/scipy.optimize.isotonic_regression.html). The spectrum uses

$$
 B_{ij}=\frac{C_{ij}-\hat G(\hat s_{ij})}{n}.
$$

The diagonal is zero. Tied clocks never occur on a comparable pair, since a strict relation strictly increases the past count and decreases the future count. The regression assumes no sphere formula and no dimension.

**Why estimating the trend on the same data is legitimate.** For exact gaps, the empirical pair averages of $1_{s\le a}$ and $C\,1_{s\le a}$ differ from their expectations uniformly in $a$ by $O_p(\eta_n)$, with $\eta_n=\sqrt{\log n/n}$. Changing one sample point changes either average by at most $2/n$. Apply bounded differences on a grid of mesh $1/n$ and interpolate using monotonicity and the gap density $2(1-s)$. Substitution of estimated gaps moves those same two curves by $O_p(\eta_n)$ uniformly, by sandwiching thresholds. Integrating against the increments of any bounded monotone $f$ and $f^2$ gives uniform convergence of the squared-loss risks at this rate. The same argument applies to the product $fG$. The population risk minus its optimum is $\mathbb E[(f(s)-G(s))^2]$. Comparing the empirical fit to $G$ therefore gives

$$
 \frac1{n^2}\sum_{ij} |\hat G(\hat s_{ij})-G(s_{ij})|^2=O_p(\eta_n).
$$

Here one may first use $G(\hat s)$ in the squared difference, then use that $G$ is Lipschitz. The consequent operator error is bounded by the Frobenius error $O_p(\eta_n^{1/2})$.

## 2 · The leading spatial eigenspace

The population operator on product probability space has kernel
$K((t,x),(u,y))=1_{d_X(x,y)<|t-u|}-g(|t-u|)$. The spatial constant sector, including every function of time alone, is annihilated.

### Round space

Put $q=d-1$ and $c_q^{-1}=\int_0^\pi\sin^{q-1}\theta\,d\theta$. For $q\ge2$ let $Z_\ell$ be the zonal Gegenbauer polynomial with parameter $(q-1)/2$ normalized by $Z_\ell(1)=1$. For angular degree $\ell\ge1$, the [Funk–Hecke formula](https://www.cis.upenn.edu/~cis6100/sharmonics.pdf#page=51) reduces the problem to an operator in time with kernel $a_\ell(|t-u|)$, where

$$
 a_\ell(b)=c_q\int_0^b Z_\ell(\cos\theta)\sin^{q-1}\theta\,d\theta
 =\frac{c_q}{q}\sin^q b\,\frac{Z_\ell'(\cos b)}{Z_\ell'(1)}.
$$

To check the second equality integrate the radial eigenvalue equation
$(\sin^{q-1}\theta\,\partial_\theta Z_\ell(\cos\theta))'
=-\ell(\ell+q-1)\sin^{q-1}\theta\,Z_\ell(\cos\theta)$,
using $qZ_\ell'(1)=\ell(\ell+q-1)$. The derivative ratio is a normalized Gegenbauer polynomial of degree $\ell-1$ and parameter $(q+1)/2$. The [integral representation](https://dlmf.nist.gov/18.10#ii) writes it as a positive weighted average of powers of $\cos b+i\sin b\cos\phi$. Its modulus is strictly below one for $\ell>1$ and $0<b<\pi$. On $S^1$ use $a_\ell(b)=\sin(\ell b)/(\pi\ell)$ and the strict triangle inequality for the geometric sum giving $\sin(\ell b)/\sin b$.

In particular $a_1(b)=2\sin^3 b/(3\pi)$ on $S^3$. The time operator for degree one is compact, symmetric and positive almost everywhere in its kernel. The largest eigenvalue $\lambda>0$ has a simple positive eigenfunction $u(t)$. For a direct argument, absolute values strictly improve the Rayleigh quotient of any sign-changing maximizer. Two orthogonal positive maximizers are impossible. The eigen-equation gives a continuous representative positive at every time, hence bounded below on the compact interval. For higher degrees use strict pointwise domination of $|a_\ell|$ by $a_1$ in the Rayleigh quotient of any nonzero eigenfunction. The total operator is Hilbert–Schmidt, so the top cluster has a positive gap. Its dimension is exactly $d$, and its functions are

$$
 \sqrt d\,u(t)\,x_j,\qquad j=1,\ldots,d,\qquad \int_0^T u^2\,dt/T=1.
$$

This explains why row normalization recovers the spatial directions even though points near the ends and the center of the time interval have different signal strengths. Related work includes [latent distances on spherical random graphs](https://arxiv.org/abs/1909.06841) and [causal-set embeddings into Minkowski spacetime](https://arxiv.org/abs/2502.09701). Here the graph depends on two latent times as well as spatial distance.

### Cubic three-torus

For $0<b\le\pi$ the spatial ball lifts to an ordinary Euclidean ball with volume fraction $b^3/(6\pi^2)$. Integrate $\exp(i k\cdot x)$ over that ball in polar coordinates about the direction of nonzero $k\in\mathbb Z^3$. Its coefficient is
$$
 a_k(b)=g(b)F(|k|b),\qquad F(z)=3(\sin z-z\cos z)/z^3.
$$
The first shell $|k|=1$ strictly dominates all later shells in absolute value. Indeed $F$ is positive and decreasing up to 4. The numerator $\sin z-z\cos z$ increases on $(0,\pi)$ and stays positive to 4 since $\cos z\le-1/2$ there from $\pi$ onward. The derivative of $(3-z^2)\sin z-3z\cos z$ equals $z(\sin z-z\cos z)>0$, giving $F'<0$. For $z\ge4$ use $|F(z)|\le3(1+z)/z^3\le15/64<3/\pi^2=F(\pi)$. The same time-operator argument gives six leading real functions. Row normalization yields, up to an orthogonal change of basis,
$$
 w=3^{-1/2}(\cos x_1,\sin x_1,\cos x_2,\sin x_2,\cos x_3,\sin x_3).
$$

## 3 · Estimation, ambiguity and calibration

### From eigenfunctions to sampled coordinates

For the ideal matrix $K(X_i,X_j)/n$, spectrum convergence at any fixed nonzero isolated cluster follows by approximating the bounded symmetric kernel in $L^2$ by bounded symmetric finite sums of separable functions. Each finite approximation reduces to a finite matrix of empirical inner products, which converge by the law of large numbers. The squared Frobenius norm of the residual divided by $n^2$ before scaling converges to the squared kernel approximation error by the pair law of large numbers. The fixed bounded diagonal contributes $O(1/n)$. Send the approximation error to zero. See also [Koltchinskii and Giné on random matrices and integral operators](https://doi.org/10.2307/3318636).

For a rate within the leading cluster, evaluate its bounded orthonormal eigenfunctions on the sample to form the columns of $Y$. Then $Y^\mathsf T Y/n\to I$. By conditional concentration and a union bound the ideal eigen-equation residual at every row is $O_p(\eta_n)$. By §1 the estimated matrix satisfies
$$
 \|B Y-\lambda Y\|_F/\sqrt n=O_p(\eta_n^{1/2}).
$$
Expansion in the empirical eigenbasis and the fixed gap give a vanishing component outside the leading space. The residual bound on a $d$-dimensional approximate eigenspace gives at least $d$ eigenvalues within $O_p(\eta_n^{1/2})$ of $\lambda$ by the singular-value min–max principle applied to $B-\lambda I$. The gap ensures these are exactly the leading cluster. Orthonormalizing $Y/\sqrt n$ and aligning the two bases by a polar factor gives an $O_p(\eta_n^{1/2})$ root mean square error for the rescaled rows, up to one orthogonal transformation.

The numerical rule searches the first eight consecutive drops in descending **algebraic** eigenvalues, using the first drop above $1.5\lambda_1/\log(n+1)$. A singleton or no detected cluster produces an abstention. This is a finite resolution choice. For the specified clean models the splitting inside the top cluster vanishes faster than this threshold and the limiting next gap is fixed. No distribution-free finite guarantee follows.

The recovered positions also converge **uniformly** on a clean sample. Monotonicity and global risk convergence imply uniform convergence of the fitted curve on each closed subinterval of $(0,1)$ by continuity of $G$ and positive gap density there. In any row the fraction of gaps within $\epsilon$ of either endpoint is $O(\epsilon)+o_p(1)$ uniformly by the empirical time CDF. Thus every row of the estimated trend has vanishing mean absolute error. For the empirical eigenfunctions scaled by $\sqrt n$ and rotated into the reference frame, the right side of the eigen-equation differs from $B Y$ uniformly by $o_p(1)$ because each row of $B$ has norm at most $1/\sqrt n$. The eigenvalue matrix after rotation converges to $\lambda I$. Together with the boundedness of $Y$ and the uniform residual for the ideal matrix, this upgrades convergence to uniform row error. The true row lengths are bounded away from zero. Normalizing them preserves convergence.

### Testing the six-dimensional cluster

For $w$ on the unit sphere of $\mathbb R^6$, consider the quadratic form on symmetric matrices
$$
 Q(A)=24\,\mathbb E[(w^\mathsf T A w)^2],\qquad \|A\|_F=1.
$$
Represent a symmetric matrix using its diagonal and $\sqrt2$ times its upper off-diagonal entries. For uniform $S^5$, rotation invariance or direct integration gives $Q(A)=[2\,\mathrm{tr}(A^2)+(\mathrm{tr} A)^2]/2$. The traceless eigenvalues are 1, the trace eigenvalue 4.

For the torus write $A$ in $2\times2$ blocks. The three angle variables are independent. The second harmonics in each angle force each diagonal block of a null form to be scalar. The mixed first harmonics force every off-diagonal block to vanish. The remaining constant gives the single constraint $\sum_{a=1}^3 c_a=0$ on those three scalars. Thus the nullity is two. Squaring and averaging the same harmonics gives eigenvalues $0$ twice, $2/3$ six times, $4/3$ twelve times and $4$ once. These are invariant under a common rotation. Empirical moments converge since the rows converge and are bounded.

The numerical discriminator declares a sphere when all the eigenvalues exceed 0.4, a torus when exactly two lie below 0.4 with the third above, and otherwise abstains. When a torus is found, a generic unit combination of the two smallest forms has three distinct double eigenvalues in the limit. Its invariant planes recover the angles up to a signed permutation and translations. The code maximizes the smaller separation of those planes over 32 directions on a randomly shifted half-circle grid. In the exact two-dimensional null space only three lines give repeated block scalars. There is a uniformly separated choice on such a grid, and the gap makes its planes stable. The random offset avoids preferring a basis in the weak subspace. A tie on an exceptional input can be settled by an invariant randomized choice.

### Duration and units

For a known family, the fraction of comparable unordered pairs tends to
$$
 f(T)=2\int_0^1(1-r)g(Tr)\,dr.
$$
This is strictly increasing on $(0,\pi]$. On $S^{d-1}$ the cap fraction is the regularized beta function $I_{\sin^2(a/2)}((d-1)/2,(d-1)/2)$ by polar integration. On $S^3$ and the cubic torus respectively the two formulas reduce to
$$
 f_{S^3}(T)=\frac{T^3/3-T/2+\sin(2T)/4}{\pi T^2},
 \qquad f_{\mathbb T^3}(T)=\frac{T^3}{60\pi^2}.
$$
Inverting at the empirical fraction, clipping to the model range, gives a consistent estimate. Multiplying every spatial length and time by one common constant leaves all comparisons unchanged. An absolute length scale therefore requires extra information.

### Homogeneous expansion and a second clock

For a closed universe take the [conformal-time form of the FLRW metric](https://pure.port.ac.uk/ws/portalfiles/portal/67508474/LI_testing_the_field_content_of_cosmic_inflation.pdf#page=29),
$
 ds^2=a(\eta)^2(-d\eta^2+d\Omega_3^2),\qquad
 d\mathrm{Vol}_4=a(\eta)^4\,d\eta\,d\Omega_3 .
$
The null condition depends on conformal time $\eta$ while rank $r$ estimates cumulative volume if event density per unit proper four-volume is constant. The analogue of $h$ is strictly increasing because increasing $\eta$ enlarges the past and shrinks the future. More explicitly, for a positive continuous conformal-time density $p$ on $[0,T]$, its derivative in $\eta$ is $\int_0^T g'(|\eta-u|)p(u)\,du>0$. Thus the same rank argument applies. Write $\eta(r)$ for the inverse time CDF. In this family
$
 \Pr(C_{ij}=1\mid r_i=r,r_j=s)=g(|\eta(r)-\eta(s)|).
$
Since $g$ is strictly increasing up to $\pi$, all signed time differences are identifiable under the assumed metric, even when the rank is nonlinear in $\eta$. This separates the light-travel clock from the volume clock. It also gives a model consistency test through additivity of the differences.

The code uses $b=\mathrm{round}(n^{5/12})$ equal rank bins. For pairs of bins at least $\lceil b/5\rceil$ apart, invert the cap fraction on their empirical comparability. Estimate bin times by least squares on these signed differences, center to mean zero, project onto nondecreasing sequences, and interpolate. The estimated baseline for spatial reconstruction is now $g(|\hat\eta_i-\hat\eta_j|)$. Degree-one dominance continues to hold with the positive weighted time measure.

For a fixed smooth positive density bounded away from zero, bin widths in true time shrink uniformly. The rank error times $b$ tends to zero, so only a vanishing fraction of each true bin is misassigned, uniformly. True bin counts concentrate around $n/b$. Conditional on the time coordinates, changing a single position in a bin affects a pair frequency by $O(b/n)$. Bounded differences over the two bins and a union bound over $b^2$ bin pairs give uniform consistency. The inverse cap function is uniformly continuous on $[0,1]$. On centered vectors the normal matrix for the retained bin comparisons is $bI-L_{\rm near}$, where $L_{\rm near}$ is the Laplacian of omitted short differences. The maximum absolute row sum of $L_{\rm near}$ is at most $4(\lceil b/5\rceil-1)<0.8b$. The inverse on centered vectors therefore has infinity norm at most $5/b$ by the geometric series. The normal-equation right-hand perturbation is at most $b$ times the maximum difference error. Hence the bin estimates converge uniformly up to translation. Isotonic averaging and interpolation preserve consistency.

For simulation only, choose $a(\eta)=E^{\eta/T}$ with $T=2.1$. The inverse rank map is $\eta(r)=T\log(1+(E^4-1)r)/(4\log E)$ for $E\ne1$ and $Tr$ at $E=1$. Two antipodal probes have fixed times as in the shortcut experiment. The estimate targets a stable ratio of fourth-power averages rather than a derivative at a boundary,
$
 \frac{a_{\rm eff,late}}{a_{\rm eff,early}}=
 \left(\frac{\eta(0.45)-\eta(0.15)}{\eta(0.85)-\eta(0.55)}\right)^{1/4}.
$
The two windows have equal probability mass. Under constant proper density their integrals of $a^4$ match. With unknown sampling intensity $s(\eta)$ observations determine only the product $s(\eta)a^4(\eta)$ up to normalization. For any positive $b(\eta)$ the substitutions $a\mapsto ab$ and $s\mapsto s/b^4$ preserve the entire sampled order law. An inference of expansion depends on an assumption about event density. The estimator supplies no evolution equation for $a$.

## 4 · A continuation law and its error

With $n$ seed vertices and $m=\lfloor\rho n\rfloor$ new ones, take arrival times $\hat T(1+(j+1/2)/n)$ for $0\le j<m$ and independent uniform spatial positions. At each birth use the reconstructed spatial distances to test the old vertices and the exact sampled distances for previous new ones. The raw old mask $R_j$ can violate downward closure in the actual seed. Project it as in §5. The new block is ordered by its own strict metric inequalities. The triangle inequality ensures $R_i\subseteq R_j$ if the new event $i$ precedes $j$. The projection preserves this inclusion. Thus the whole order is transitive without modifying one old pair.

**Conditional coupling result.** Fix $T,\rho>0$ with $T\le\pi$ and one of the identified geometries. In a true continuation use the same independent new positions in a frame aligned using only the seed, and use sorted independent times uniform on $[T,(1+\rho)T]$. The alignment is an isometry, so these are genuine uniform draws conditionally on the seed. The empirical quantiles differ from the generated times by $o_p(1)$ uniformly. The true seed geometry is recovered with vanishing error. Wrong raw comparisons can only occur in a vanishing neighborhood of the light cone, which has product measure zero. More explicitly, first fix a positive margin, use the two-sample law of large numbers for that shell and the uniform estimates, then send the margin to zero. The same argument applies to the new block, whose arrival times are coupled by rank. The true past of each new event in the seed is a downset. The factor-two bound in §5 yields

$$
 \frac{\#\{\text{disagreeing old–new and new–new pairs}\}}
 {nm+\binom m2}\ \xrightarrow{\ \mathrm{prob.}\ }\ 0 .
$$

This is normalized comparison error under a coupling. It gives neither equality in total variation nor a bound on the probability that the entire order is exactly correct. The reference has fixed counts in two time intervals. Its combined empirical measure is uniform in the limit.

### Rebuilding from a perturbed seed

There is an additional stability argument when the geometry family and leading dimension are kept fixed. Suppose the observed seed order is transitive and differs on $o_p(n^2)$ pairs from the reference. It may have been generated by an earlier step. The reference can be a fixed number of independent uniform blocks with counts proportional to their durations. All empirical-measure and concentration arguments above hold by applying them to each block or pair of blocks. Only consistency is needed here.

* All but $o_p(n)$ rows have $o_p(n)$ incident errors, by choosing a slowly vanishing threshold. Their estimated ranks are uniformly accurate on this good set. Bad vertices shift ranks by at most their fraction. The empirical pair curves still converge uniformly, since errors in comparisons affect a vanishing fraction of pairs and the gap CDF is continuous.
* The same residual argument gives mean-square convergence for the leading space at fixed dimension. Raw cone error is $o_p(n^2)$ across a block. With only a global edit assumption we may ignore a vanishing fraction of inaccurate spatial rows. In the ideal mathematical estimator any zero rows may be assigned fresh invariant random directions. The numerical implementation abstains on a degenerate fit.
* Projection requires extra care. True seed masks might no longer be legal. For good $x\prec_{\rm obs}y$, transitivity implies that the true sampled set $P(x)\setminus P(y)$ has $o_p(n)$ elements, uniformly. Uniform concentration over all endpoint pairs follows from conditional concentration of the other points. In the continuum, if $t_x\ge\delta$ and $t_x+d_X(x,y)-t_y\ge\delta$, a small open region just below $x$ lies outside $P(y)$. Its volume is bounded below uniformly at fixed $\delta>0$, by compactness or the triangle inequality. Thus all such good observed edges respect the reference light cone up to a time slack tending to zero. A vanishing initial time layer may also be discarded, by taking $\delta$ to zero slowly.
* Start with the true old past restricted to the remaining good vertices and take its observed downward closure. Every newly included good vertex lies in the corresponding vanishing light-cone shell by the triangle inequality applied to the single transitive edge. The discarded vertices contribute $o_p(n)$ per birth. This produces a legal comparison mask at total distance $o_p(n^2)$ from truth. Nearest projection therefore still has $o_p(n^2)$ total error.

This proves stability for a fixed number of such rebuilds with the class and dimension retained, for seed durations within the calibration range. The numerical stress test went further by re-estimating the cluster on each pass. The proof gives no general rate for the cluster rule under arbitrary edits and no infinite-time guarantee.

**Sensitivity to shortcuts.** If every row has $o_p(n)$ incident edits uniformly, the row-uniform embedding argument in §3 survives at fixed dimension. The maximum positive cone excess on true relations tends to zero. A retained shortcut with fixed positive excess then stands out. A single modification followed by transitive closure need not satisfy that small-edit hypothesis. In the finite antipodal experiment the endpoints have fixed interior times, so the experiment should be read on its own. In a limiting version with endpoints approaching the two time boundaries, both the affected past and the affected future have vanishing fractions, and the excess tends to $\pi-T>0$ when $T<\pi$.

## 5 · Finite repair and Born probabilities

For the seed poset let $\mathcal I$ be all downsets. Write $\Delta$ for symmetric difference and $d_H(A,B)=|A\Delta B|$. Define
$$
 \Pi(R)=\arg\min_{I\in\mathcal I}\big((n+1)d_H(I,R)+|I|\big).
$$
The factor $n+1$ gives strict priority to minimizing edits. For $R\subseteq S$ and downsets $I,J$, checking one Boolean coordinate at a time gives
$$
 d_H(I\cap J,R)+d_H(I\cup J,S)
 \le d_H(I,R)+d_H(J,S).
$$
When $I$ and $J$ are optimal for $R,S$, both modified downsets minimize the respective primary losses. The minimal-cardinality tie rule then forces $I\cap J=I$. Thus the projection preserves inclusion. Applying the result twice at $R=S$ gives uniqueness, and $\Pi$ is the inclusion-least nearest ideal. The triangle inequality and optimality give, for any actual downset $D$,
$$
 d_H(\Pi(R),D)\le 2d_H(R,D).
$$

**Implementation.** Make a bipartite graph with $R$ on the left and its complement on the right. Join a selected descendant to each missing ancestor. Every valid repair must cover every such edge by an edit. Use a [maximum matching and alternating paths](https://www.cs.unibo.it/babaoglu/courses/cas00-01/tutorials/GraphTheory.pdf#page=39). Start at unmatched left vertices, traverse left-to-right edges, then matched edges back, and iterate to closure. Keep the reachable left vertices and add the reachable right vertices. This edits exactly one endpoint per matching edge and no unmatched vertices.

Here the graph includes **all** ancestor pairs. Any right ancestor of a reachable left vertex is reachable. A left ancestor is either unmatched or its matched right parent is itself an ancestor of the initial reachable descendant, so it too is reachable. A reachable right vertex lies below a reachable left one. This proves downward closure. In every minimum repair unmatched left vertices must be kept. Their right ancestors must be added and the corresponding matched left vertices must then be kept. Induction establishes that every minimum repair contains the computed set. The script tested this against enumeration for all 40 transitive forward orders on four labeled vertices and all 16 masks each. The matching implementation itself has no Lean proof.

**Branching.** At a fixed time a possible new direction $v\in S^3$ sees $w_i$ whenever $v\cdot w_i>\cos(\Delta t_i)$ for $0<\Delta t_i\le\pi$. Other cases are constant. Boundary ties have zero surface measure. The number of strict sign patterns of $n$ affine hyperplanes in $\mathbb R^4$ is at most $\sum_{j=0}^4{n\choose j}$. Inserting one plane splits at most as many cells as the induced arrangement on that plane has regions. Induction on the number of planes and dimension gives the bound. Restricting to a sphere cannot add sign patterns. This bound applies to the next birth conditional on the chart and any existing new-position records. Marginalizing over many latent histories may enlarge support.

**Probability.** Let $q_r$ be the normalized measure of all directions giving raw mask $r$, $c(r)$ the unlabeled child after projection. For one birth,
$$
 p_c=\sum_{r:c(r)=c}q_r,\qquad \sum_c p_c=1.
$$
The size and ordering of a labeled basis do not enter this probability. Relabeling conjugates the residual matrix, and a separated full eigenspace changes basis orthogonally. Spherical volume is invariant, and the torus plane construction is equivariant in distribution. The downset projection is unique. The estimator can abstain on ambiguous seeds. There is no prescription here to grow from the empty order. In a multi-event block retain the direction records, or condition on the observed history using the induced distribution of those records. Two histories reaching isomorphic orders need not have equal posterior laws on records.

The [Lean file](UnifiedTheory/Audit/IntrinsicLightCone.lean) uses the repository's actual `CausalPastSet` and unlabeled transition target. The following 13 results compiled on Lean 4.28.0. Each axiom report listed only `propext`, `Classical.choice` and `Quot.sound`.

| Formal scope | Declarations |
|---|---|
| Tip and graft certificates | `empty_tip`, `shallow_rejected`, `graft_passes` |
| Finite optimization | `optimum_exists`, `project_optimal`, `nearest` |
| Uniqueness and nesting | `uncross`, `optimal_mono`, `optimal_unique`, `project_mono` |
| Error and extension | `repair_bound`, `glued_transitive` |
| Pushforward and existence of complex amplitudes | `projected_born` |

The last result starts from normalized finite mask masses and produces complex $b_c$ with $\sum_c b_c=1$ and $|b_c|^2=p_c$ through the [existing coherent lift](UnifiedTheory/Audit/CausalSmoothSelection.lean). It does not derive the angular measure or a preferred physical phase. The gluing theorem requires transitive old and new relations and nested raw masks. The physical interpretation, geometry, convergence and assembly of the numerical probability certificate are outside the formalization.

## 6 · The tip screen and its retention bound

At parent size $n$, let $L(n)=256(1+\lfloor\log_2(n+1)\rfloor)$. A candidate $D$ with $k=|D|$ passes if $k<L(n)$ or some $x\in D$ has $8|P(x)|\ge k$. The cutoff and fraction are design choices. They are not physical constants.

In the round three-sphere slab, $g(t)=(t-\sin t\cos t)/\pi$ and $V(t)=(t^2-\sin^2 t)/(2\pi)$. For $0\le a\le1$ one has $V(at)\ge a^4 V(t)$ because
$V(t)=(2/\pi)\int_0^t (t-r)\sin^2 r\,dr$ and $\sin(ar)\ge a\sin r$ up to $\pi$.

Condition on the time and direction of a chronological birth and on its having $k$ ancestors. Those ancestors, ignoring their chronological labels, are independent uniform draws in its cone. At least $V(t/3)/V(t)\ge1/81$ of the cone volume occurs at times $s\ge2t/3$. For a fixed draw there at time $s$, all its predecessors also belong to the cone. Its predecessor count among the other $k-1$ draws is binomial with success probability $V(s)/V(t)\ge16/81$. No independence between the different candidate witnesses is required. For $k\ge L(n)$, absence of late draws or failure of a late witness has union bound
$$
 \Pr(\text{reject}\mid k,t)\ \le\
 e^{-k/81}+k\exp\left[-2(k-1)
  \left(\frac{16}{81}-\frac{k}{8(k-1)}\right)^2\right]
 \ \le\ e^{-k/81}+n e^{-k/100}.
$$
The final exponent comparison holds already for $k\ge256$. Sum with $k=L(n)$ on the right over $0\le n<65536$ for which $n\ge L(n)$. This gives $2.940329\times10^{-7}$ as a rounded-up bound. The terms are summable as $n\to\infty$. At each fixed chronological rank the sampled times go to zero as the total sample grows, so the probability of activating the screen there tends to zero. Dominated convergence for the series shows that the probability of any rejection of a chronological reference history tends to zero.

The empirical check regenerates the rounded coordinates from the earlier [control certificate](data/causal_smooth_typicality.json), verifies their hashes and the distance-comparison margins, and queries the order for a witness. The three maximum strict past sizes inside the old cut were 1,506, 1,479 and 1,519. Every old rival was inside this cut and had at least 15,360 elements. Since $8(1519)<15360$, every such rival fails. This conclusion also holds at the level of the child for a fixed parent. Every old vertex retains its own strict-past isomorphism type at a maximal birth. Subtracting the parent multiset of these types from the child's leaves exactly the strict-past type of the new vertex. Both size and the tip test are determined by that type. This numerical rejection applies to the three measured controls and any satisfying these stronger bounds.

## 7 · Attaching a real cone defeats the patched harmonic law

Consider the old [selected harmonic law](CAUSAL_SMOOTH_SELECTION.md) with the extra tip test imposed before renormalization. Use the same existential witness convention on unlabeled children. The empty birth passes every test, so normalization is well defined under the same positive-support assumption as the earlier law.

Here is a precise family of terminal orders. Take $N=65536$, $r=1966$. Require a tie-free round $S^3$ realization of duration at most $\pi$, largest past at most 19,006, and nested downsets $B\subset H$ of sizes 13,000 and 30,802. Every member of $H$ has at least $r$ successors. Write $p_H$ for the maximum strict past in $H$ and $f_H$ for the maximum number of successors within $H$. Require
$$
 p_H(f_H+400)\le4055376.
$$
There must be more than $r$ possible anchors $z$ outside $H$. For every one of them put $A_z=P(z)\cup\{z\}$. Require
$$
 3901\le|P(z)|\le5500,\qquad |A_z\setminus H|\le400,\qquad
 |B\cup A_z|+3600\le19006.
$$
At least 3,600 vertices in $H\setminus(B\cup A_z)$ must have all predecessors in $B$ and mutually distinct histograms of their predecessors' past sizes. This last list may depend on the anchor. All conditions are invariant under relabeling and can be tested by witnesses. The [graft program](scripts/intrinsic_cone_graft.py) verifies them for the three controls.

At every parent in the final $r$ births the entire $H$ must be present, since omission of a vertex omits its successors. With at most $r$ points missing, some anchor is also present, hence its whole closed past is present. Choose such a $z$. The strong competitor has precursor $H\cup A_z$. The weak competitors use $B\cup A_z$ plus any subset of the 3,600 indicated toggles. These are downsets.

* **Cap and tip.** The sizes lie between 13,000 and 31,202. Twice the upper size is below $N-r$, and $8(3901)\ge31202$. The common anchor witnesses the tip.
* **Jump.** For any later probe $y$, its prior count times its internal future count bounds the product of the two raw counts in the jump test. Inside $H$ this is at most $p_H(f_H+400)$. Outside $H$ a member of $A_z$ cannot precede a member of $H$, so the bound is $5500\cdot400$. Both products are at most $4(13000-2)(77+1)=4055376$. The budget is at least 77 throughout the suffix. The earlier `quiet_jump` inequality therefore applies. The Lean result `graft_passes` checks the implication from these numerical hypotheses to all three tests.
* **Unlabeled count.** For each histogram type sum the future counts of vertices of that type before and after the birth. The difference is the number of selected vertices of that type. The newborn contributes zero. Removing the common baseline reveals the entire subset of toggles. Thus the $2^{3600}$ children are distinct even after forgetting labels.

The [affine harmonic bound](CAUSAL_SMOOTH_TYPICALITY.md) only needs the retained rivals. For clarity, at these ranks each raw child amplitude has magnitude $m\lambda_n^{j(j-1)}$, with $1\le m\le2^n$ the fiber size, $j$ the precursor size and $\log\lambda_n\ge11/(2N+11)$. The strong size is at least 30,802 and both true and weak sizes are at most 19,006. The lower bound on the log-base-two strong-to-small ratio is
$$
 \frac{11(30802\cdot30801-19006\cdot19005)}{(2N+11)\log 2}-N>3602 .
$$
Writing $K=2^{3600}$ gives the factor $4K$ before the affine map. That map is common to retained children. The shift inequality of [CausalSmoothTypicality](UnifiedTheory/Audit/CausalSmoothTypicality.lean) bounds the normalized probability of a retained target by $10/K$ using only these rivals. An unretained target has probability zero.

For all natural labelings at once, encode the $N$ positions and times by six real numbers per point, treating $\cos t,\sin t$ as separate variables. Each comparability is one strict sign of a quadratic polynomial. Its direction follows the natural label. The [strict polynomial sign bound](https://www.tau.ac.il/~nogaa/PDFS/warren4.pdf#page=3) gives at most $(2N)^{6N}=2^{102N}$ sign patterns, hence no more paths than that. Multiplying by the suffix bound gives
$$
 Q_{\mathrm{tip}}(\text{specified family})\le
 2^{102N}(10/2^{3600})^{1966}\le2^{-385064}.
$$
This is a new application of the earlier affine calculation. Its final assembly for the tip-modified law is a paper argument. The earlier Lean theorem about the original law alone would not imply it. No asymptotic probability for the grafted family is asserted.

## 8 · Reproduction

Run from the project root. The seven Python programs regenerate the matching JSON files under `data/`. Reference versions were Python 3.9.6, NumPy 1.26.4 and SciPy 1.13.1. The large controls use a C++17 compiler available as `c++`. The experiments use dense matrices at up to 4,096 seed vertices and a streaming C++ counter for the 65,536-event controls. The scripts set numerical thread limits locally. Different numerical libraries can rotate a nearly degenerate frame and therefore change a particular seeded draw.

```sh
python3 -B scripts/intrinsic_cone_screen.py
python3 -B scripts/intrinsic_cone_graft.py
python3 -B scripts/intrinsic_light_cone.py
python3 -B scripts/intrinsic_cone_topology.py
python3 -B scripts/intrinsic_cone_refit.py
python3 -B scripts/intrinsic_cone_relay.py
python3 -B scripts/intrinsic_cone_expansion.py
```

In a Lean checkout with the dependencies available, build the specific module and check the axioms.

```sh
lake build UnifiedTheory.Audit.IntrinsicLightCone
lake env lean scripts/CheckIntrinsicLightCone.lean
```

The reference check compiled the new file directly against the existing project dependency cache with `lake env lean -o .lake/build/lib/lean/UnifiedTheory/Audit/IntrinsicLightCone.olean UnifiedTheory/Audit/IntrinsicLightCone.lean`, then ran the axiom check. The project uses Lean 4.28.0 and mathlib revision `8f9d9cff6bd728b17a24e163c9402775d9e6a365`. All seven generated data files matched a fresh isolated rerun byte for byte on the reference machine.
