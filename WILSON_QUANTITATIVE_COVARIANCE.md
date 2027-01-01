# A quantitative covariance and conditional coupling estimate

[Progress](WILSON_MASS_GAP_PROGRESS.md) · [Qualitative limit](WILSON_PLAQUETTE_LIMIT.md) · [Growing measurements](WILSON_GROWING_RANK.md) · [Finite arithmetic](scripts/wilson_growing_rank.py) · [Lean](UnifiedTheory/Audit/WilsonGrowingRank.lean)

These bounds give a positive power of the bare coefficient for the operator and transport errors used in the nonlinear argument. Constants can depend on the fixed physical reference period and input estimates. No uniformity in the physical volume is asserted.

## 1. Quantitative inputs and result

Use the conventions of [the covariance limit](WILSON_PLAQUETTE_LIMIT.md#1-statement-and-inputs), with $4\mid n$, $V=n^4$, $b\asymp\log n$, bounded $H$ at $b$, and the ordinary and diagonal transfer identities. Use the **rates** of [Leading susceptibility (1)](WILSON_VACUUM_LEADING.md#1-result) under the prescribed recursion hypotheses there. Specifically for $S=\sum_f(1-W_f)$ use
$$
 \frac{t}{V}\mathbb E_t S=\frac92+O(b^{-57/256})
              \quad (|t-b|\le c_*),\qquad
 \frac{b^2}{V}\operatorname{Var}_b S\le\frac92+C b^{-49/256}       \tag{1}
$$
on the ordinary cube for fixed $c_*>0$. By [the open box comparison](WILSON_LOCAL_GAUSSIAN.md#2-the-mean-on-the-tilted-torus) the first estimate at $b$ holds on the tilted torus with additional error $O(b^{-1}+b^2/n)$. Take probability normalizations on both geometries. The original and tilted period lattices are denoted by $\Lambda_0,\Lambda_1$. The partition ratio $Z_1/Z_0$ lies between $1$ and $H$.

Let $L$ be any sufficiently large integer with $L^{29}\le b$. In particular $L/n\le 1/L$ eventually. Use $X_f=b(1-W_f)$, $P$ the curl projection on the current torus, and set
$$
       C_{fg}=\operatorname{Cov}(X_f,X_g),\qquad
       G_{fg}=\tfrac32 |P_{fg}|^2.
$$
We prove on the **ordinary** torus
$$
              \boxed{\|C-G\|_{\rm op}\le C_* L^{-1/4}.}          \tag{2}
$$
Here and below $C_*$ can increase between estimates. Take any real matrix $A$ on face coordinates and exterior information $\mathcal E$ in links at least $4L$ ticks away from the faces used by $A$, in minimum vertex sup distance. Write $Z_f(P)=\frac12\sum_{c=1}^3((P\xi_c)_f^2-P_{ff})$ for independent standard real Gaussian face vectors $\xi_c$. We also prove
$$
  \mathbb E W_2^2\!\left(\mathcal L(A(X-\mathbb E X)\mid\mathcal E),
                               \mathcal L(AZ(P))\right)
                      \le C_* L^{-1/4}\|A\|_{\rm HS}^2.             \tag{3}
$$
The two uses of $C$ as a matrix and $C_*$ as a generic constant will be kept distinct. $W_2^2$ is the minimum mean squared distance over couplings.

## 2. An independent Gaussian part in each box

Use the translated packings of [Dirichlet variance §§2–5](WILSON_DIRICHLET_VARIANCE.md#2-boxes-and-the-boundary-condition) on **either** torus. Each box has vertices $\{0,\ldots,L\}^4$ translated into the packing. Conditional on all links outside the variable interiors the box laws factor. Let $Q$ be the direct sum of the Dirichlet curl projections, extended by zero. We have $Q\le P$, $\operatorname{rank}(P)=3(V-1)$ and
$$
   \operatorname{rank}(P-Q)\le C_* V/L .
$$
For a complex face vector $w$, write $g_P(w)=\tfrac32\operatorname{Tr}(P D_w P D_w^*)$ and likewise for $Q$, where $D_w$ is diagonal. The mean over translations of $g_P(w)-g_Q(w)\ge0$ is at most $C_*\|w\|^2/L$ by [the projection loss inequality](WILSON_DIRICHLET_VARIANCE.md#5-passing-to-the-full-curl-projection).

We spell out the coupling needed for a growing $L$. Use the tree gauge, admissible boundaries and chart of [Scalar saturation §7](WILSON_SCALAR_SATURATION.md#7-a-quantitative-version-for-growing-boxes). The small-action event in one box is $\sum_{f\subset\mathrm{box}} X_f\le L^5$. Its probability is at least $1-C_*/L$ by (1) and translation invariance. A boundary is admissible if it admits such an extension. The following estimates are purely local, so apply unchanged on the tilted packing.

In the chart the linear curl equals $z+r_\perp$, where $z$ runs in the three-color Dirichlet range and $r_\perp$ is fixed by the boundary and orthogonal to that range. For an admissible boundary $\|r_\perp\|\le2L^{5/2}$. On $\|z+r_\perp\|\le4L^{5/2}$, the conditional law restricted to the chart and renormalized has density ratio in $[e^{-C_*/L},e^{C_*/L}]$ to the equally restricted standard normal on the affine range. Moreover
$$
  \sum_{f\subset\mathrm{box}}
      \left| X_f-\tfrac12 |z_f+(r_\perp)_f|^2\right|\le C_*/L .    \tag{4}
$$
Indeed the scaled holonomy error in Euclidean norm over faces is $O(L^{-7/2})$ by (8) there, and both Euclidean norms are $O(L^{5/2})$. The log Haar distortion is $O(L^{13}/b)$. Boundary faces in this formula can be included as deterministic terms. The small-action event is contained in the admissible chart. Before conditional normalization, write $p_j$ for the actual conditional probability of the chart, zero on inadmissible boundaries. Hence $\mathbb E p_j\ge1-C_*/L$.

In each box $j$, draw a standard Gaussian $z_j$ on the three-color projected range. If $\|z_j\|\le 2L^{5/2}$, declare success with independent probability $p_j e^{-C_*/L}$ and realize the actual box by the corresponding chart point. This joint subprobability is dominated by the actual law by the density ratio above. Sample the remaining actual probability by its normalized difference on failure. The success rule depends only on the frozen links, an independent coin and this Gaussian radius. In particular each success misses probability $O(1/L)$ after averaging. The unrestricted Gaussian probability of exceeding the radius, with any fixed polynomial moment factor, is $O(e^{-cL^5})$ by the Gaussian exponential moment and dimension $O(L^4)$. Use independent copies of this construction given the frozen links.

### A lower bound in every direction

On success take the quadratic statistic $w\cdot Z(Q_j)$ of $z_j$, centered again under the radial truncation, and set it to zero on failure. Denote the result by $R_j$. It has conditional mean zero. Put $R=\sum_j R_j$ and $Y=w\cdot(X-\mathbb E X)$. With each $w_j$ restricted to the box's variable faces, the Gaussian centered quadratic has variance $g_{Q_j}(w_j)\le C_*\|w_j\|^2$ and fourth moment at most $C_*\|w_j\|^4$. To see the latter diagonalize the quadratic separately for real and imaginary weights and expand the fourth power of independent centered Gaussian squares. Thus radial truncation changes the means and second moments by exponentially small errors times the respective weight norms.

By (4), on success the weighted mark equals the Gaussian quadratic plus a linear function, a conditional constant and an error at most $C_*\|w_j\|/L$. The linear function may have large coefficients. Its pairing with $R_j$ is exactly zero by radial symmetry. Constants disappear by centering, including all contributions from the frozen faces. Independence of different boxes given the frozen links gives
$$
 \left|\mathbb E|R|^2-g_Q(w)\right|+
 \left|\mathbb E(\overline R Y)-g_Q(w)\right|\le C_*\|w\|^2/L .   \tag{5}
$$
The omitted probability costs $O(\|w_j\|^2/L)$ after averaging because the Gaussian moment at a fixed box is independent of its boundary. In the same coupling,
$\mathbb E|R-w\cdot Z(Q)|^2\le C_*\|w\|^2/L$ by the failure rule and centering. Both estimates hold for every translation. Nonnegativity of $\mathbb E|Y-R|^2$ and translation averaging now yield
$$
                       C-G\succeq -C_* I/L                         \tag{6}
$$
on either geometry. We identify a coefficient with its complex conjugate when using the Hermitian variance convention.

### Local covariance error at every displacement

First couple all boxes of a fixed packing. Independently extend the Gaussian on $Q$ by a Gaussian on $P-Q$, obtaining $g$ with covariance $P$ in each of three colors. The expected sum of squared components of the added variable is $3\operatorname{rank}(P-Q)=O(V/L)$. The number of faces outside the variable boxes is $O(V/L)$ by the packing count. The sum of the success energies in (4) over variable faces is at most $\sum_f X_f$ up to $C_* V/L$. On each successful box the quadratic energy is exactly
$$
                 \tfrac12\|z_j\|^2+\tfrac12\|r_{\perp,j}\|^2
$$
on its variable faces, with $r_{\perp,j}$ restricted to those faces since the other rows of the curl are zero. The expected sum of the first terms on success is at least $(3/2)\operatorname{rank}Q-C_*V/L$. Thus (1) implies
$$
          \mathbb E\sum_{j\ {\rm successful}}\|r_{\perp,j}\|^2
                                  \le C_* V/L                      \tag{7}
$$
for the variable parts.

At a successful variable face let $a_f=|z_f+(r_\perp)_f|$. By (4) the squared difference between $a_f$ and $\sqrt{2X_f}$ is bounded by twice the price error there. The squared difference from $|g_f|$ is bounded by twice the squared norms of the added Gaussian and the shift. On failures the expected sum of $|g_f|^2$ is $O(V/L)$ by the radial rule. For the actual $X_f$ on failures use the **total mean budget** again. The expected sum on successful variable faces is at least $(9/2)V-C_* V/L$ by the preceding computation. Hence the expected sum on all omitted faces is $O(V/L)$. Altogether
$$
              \mathbb E\sum_f \big|\sqrt{2X_f}-|g_f|\big|^2\le C_* V/L.
$$
Translate both samples, the auxiliary Gaussian and the whole packing together by an independent uniform translation. Each marginal of the Wilson law and the full Gaussian law is unchanged. A fixed face now has mean squared error at most $C_*/L$ because the translation is uniform over the $V$ faces of its type. We will average (5) over these same translations.

Fix a face $f$ and set $a=\sqrt{2X_f}$ and $c=|g_f|$. The scaled Wilson prices have bounded moments of every fixed order by [the marked moment calculation](WILSON_MARKED_RECTANGLES.md#3-transporting-a-moment-across-a-shift), including the tilted law since $Z_1\ge Z_0$. The Gaussian has bounded moments as well. Since $|a-c|\le a+c$, Hölder's inequality gives
$$
 \begin{aligned}
  4\mathbb E\big|X_f-|g_f|^2/2\big|^2
     &\le \mathbb E\big[|a-c|^{7/4}(a+c)^{9/4}\big]\\
     &\le \big(\mathbb E|a-c|^2\big)^{7/8}
           \big(\mathbb E(a+c)^{18}\big)^{1/8}
      \le C_*L^{-7/8}.
 \end{aligned}
$$
Centering can only decrease the mean square. Thus for $w=e_f$, the unit vector on that face, we have $\mathbb E|Y-Z_f(P)|^2\le C_*L^{-7/8}$.

Use the same coupling to compare with $R$ in (5). At fixed translation the cross-covariance of the full Gaussian and the box Gaussian is $Q$ in each color, since the extension on $P-Q$ is independent. Wick pairing gives
$$
 \mathbb E\big[|Z_f(P)-Z_f(Q)|^2\mid\text{packing}\big]
     =g_P(e_f)-g_Q(e_f).
$$
The mean of this loss over translations is $O(1/L)$. The bound after (5) gives $\mathbb E|R-Z_f(Q)|^2\le C_*/L$. The squared triangle inequality therefore gives $\mathbb E|Y-R|^2\le C_* L^{-7/8}$.

The mixed term in (5) lets us retain this power in the covariance. Indeed after translation averaging,
$$
  \mathbb E|Y-R|^2=C_{ff}-\mathbb E g_Q(e_f)+O(1/L).
$$
Since $g_Q(e_f)\le g_P(e_f)=G_{ff}$, the diagonal of the positive semidefinite matrix $C-G+C_* I/L$ from (6) is bounded above by $C_* L^{-7/8}$. Cauchy–Schwarz for this matrix now gives
$$
             \sup_{f,g}|C_{fg}-G_{fg}|\le C_* L^{-7/8}.            \tag{8}
$$
This includes faces at periodic separations. No sum of the errors in (8) over the entire volume is used.

## 3. Comparing Fourier modes away from the corners

We need a second moment of the finite Gaussian **covariance kernel in position**. On either quotient, for each fixed type $\alpha$,
$$
 \sum_{\beta,x}\operatorname{dist}(x,\Lambda)^2
                             G_{\alpha\beta}(x)\le C_* .          \tag{9}
$$
Use the shortest distance to the period lattice, in the maximum norm. Take a period basis matrix $B$ with the four generators as columns and dual increments $q_j=2\pi B^{-\mathsf T}e_j$. The singular values of $B$ are comparable to $n$, so the increments have size $O(1/n)$. By reducing $B^{-1}x$ modulo integers in the unit coordinate cube,
$$
     \operatorname{dist}(x,\Lambda)^2
           \le C_* n^2\sum_j |1-e^{i q_j\cdot x}|^2.
$$
By Parseval, the corresponding sum against $|P_{\alpha\beta}(x)|^2$ is bounded by $C_* n^2$ times the mean square first differences of the [projection multiplier](WILSON_LOCAL_GAUSSIAN.md#5-fourier-kernel-and-integrated-covariance). It is bounded and its derivative away from zero is $O(1/|p|)$ on the Brillouin torus by the explicit formula. There are $O(1)$ characters within $O(1/n)$ of zero and $O((nr)^4)$ within radius $r\ge1/n$, by the two fixed lattice shapes. Dyadic summation of the squared bound $C_*/(nr)^2$ outside the first ball proves (9). The same absolute second moment bound, with $1+\operatorname{dist}^2$ as weight, holds for any fixed finite sum of translated entries of $G$.

For any fixed pair of face patterns as in [the orientation argument §2](WILSON_ORIENTATION_CURVATURE.md#2-summable-differences-on-two-tori), let $c(x),g(x)$ denote their scaled actual and Gaussian covariance kernels. This includes raw faces and the difference of cell averages. Put
$$
   R=L^{3/20},\qquad \delta=L^{-1/8},\qquad
   r(x)=\max_i\operatorname{dist}(x_i,(n/2)\mathbb Z).
$$
Take either $v=e_i$ or $v=e_i+e_j$ and an integer $1\le q\le C_0/\delta$ for any fixed $C_0\ge2$. The forward difference with step $2qv$ satisfies
$$
      \sum_{x\bmod\Lambda}
          |\Delta_{2qv}^{160}(c-g)(x)| \le C_* L^{-11/40}.             \tag{10}
$$

Here are details of the variable step. If $r(x)>R$, all the finitely many shifts of order $O(q)$ below are $o(r(x))$, uniformly for large $L$. On a clock with axial or diagonal unit step $u$ having projected separation at least $c_0 r(x)$, the difference of order $s$ and step $q u$ is bounded by $C_s(q/r(x))^s$. Indeed use $\Delta_{qu}=\sum_{t=0}^{q-1}\tau_{tu}\Delta_u$ and apply [the single-clock estimate (5)](WILSON_ORIENTATION_CURVATURE.md#a-single-clock) at those offsets. Negative steps give translates up to sign. The marked second-moment estimate in [Marked rectangles §4](WILSON_MARKED_RECTANGLES.md#4-the-two-places-moments-enter) absorbs the two factors of $b$ and $H$ is bounded. For step $2q e_i$, either that axial separation works, or for a maximizing coordinate $l$ both $e_l+e_i$ and $e_l-e_i$ give projected separations at least $r(x)/2$. Expand the difference along their signed sum as in the orientation proof. Keep the factor with at least half the differences and expand the others as bounded sums of translations. For $2q(e_i+e_j)$ first split between the two axial steps in the same way. At least $160/4=40$ differences remain in one good clock. Thus the absolute sum of the actual differences on $r(x)>R$ is bounded by
$$
           C_* R^4(q/R)^{40}\le C_* L^{3/5-40/40}= C_* L^{-2/5}.
$$
This uses at most sixteen radius-$R$ neighborhoods per quotient and dyadic summation. The Gaussian term there costs $O(R^{-2})=O(L^{-3/10})$ by (9), since the distance to the actual period lattice is at least $r(x)$ before the small shifts. On $r(x)\le R$, use (8) on each term at cost $C_*R^4 L^{-7/8}=C_*L^{-11/40}$. Here $q/R\le C_0 L^{-1/40}$, so the shifts are negligible compared with $R$. Combining the three terms proves (10).

If an angle $a$ has distance at least $\delta$ from $\pi\mathbb Z$, choose $q$ with $1\le q\le C_0/\delta$ and $|1-e^{2iqa}|\ge1$. For instance take the ceiling of $(\pi/6)/\operatorname{dist}(a,\pi\mathbb Z)$. Applying (10) to the axial step therefore compares the ordinary Fourier entries at any character with one such component, to accuracy $C_* L^{-11/40}$.

## 4. A two-angle comparison at zero momentum

Use $h_l(m)$ for the scaled tilted-clock layer sums of the cell difference on geometry $l=0,1$, with the precise normalization of [the qualitative proof §2](WILSON_PLAQUETTE_LIMIT.md#2-why-an-orientation-difference-cannot-retain-a-zero-mode). Use $g_l(m)$ for the analogous finite Gaussian layer sums. Both clocks have length $N=n/2$. Choose a clock angle $t\in[\delta,2\delta]$ on their common grid, possible since the spacing $2\pi/N$ is $o(\delta)$. Write hats for the unnormalized Fourier sums in this clock.

Choose $q$ for $a=t$ as in §3. Moving by $2q(e_i+e_j)$ advances the layer by $2q$. Thus the absolute value of the difference multiplier on the layer sums is $|1-e^{2iqt}|^{160}\ge1$. Applying (10), summed first over the layers and then transformed at angle $t$, gives
$$
   |\widehat h_l(t)-\widehat g_l(t)|\le C_* L^{-11/40}.
$$
By (9) the Gaussian layer sums have bounded absolute second moment in distance to $N\mathbb Z$. Indeed the layer distance is bounded by the quotient distance in the four-dimensional lattice since the height of any period is a multiple of $n$. The sums are real and even by translation and exchange of slots. Thus $|\widehat g_l(0)-\widehat g_l(t)|\le C_* t^2$.

By the even-layer face count and (6), $\widehat h_1(0)\ge\widehat g_1(0)-C_*/L$. Off zero the sign and shift comparison are $|h_0(m)|\le H[-h_1(m)]$. Multiply by $1-\cos(mt)$ and sum to obtain
$$
 \begin{aligned}
   \widehat h_0(0)-\widehat h_0(t)
       &\le H(\widehat h_1(t)-\widehat h_1(0)),\\
   \widehat h_0(0)&\le\widehat g_0(0)+C_*(L^{-11/40}+t^2+L^{-1})
                    \le\widehat g_0(0)+C_*L^{-1/4}.                \tag{11}
 \end{aligned}
$$
Here $t^2\le4\delta^2=4L^{-1/4}$ and $L^{-11/40}\le L^{-1/4}$. This step compares each clock to its **own** Gaussian kernel. No comparison between the two Gaussian zero modes is needed.

The left and leading right terms in (11) are half of the respective Fourier quadratic forms at zero on the raw orientation difference, by [the even-layer identity (4)](WILSON_PLAQUETTE_LIMIT.md#2-why-an-orientation-difference-cannot-retain-a-zero-mode). Choose five such differences spanning the sum-zero subspace. On the vector of six ones the Gaussian value is $9(1-1/V)/2$ by the rank of $P$, and (1) supplies the upper bound. The residual plus $C_* I/L$ is positive semidefinite by (6). Its six diagonal entries in this fixed basis are $O(L^{-1/4})$, so its norm is of that order by Cauchy–Schwarz and the fixed change of basis.

For any other ordinary Fourier character not yet covered, every coordinate lies within $\delta$ of $0$ or $\pi$ modulo $2\pi$. Each actual raw face diagonal is nonincreasing in each absolute angle separately, by [the axial comparison](WILSON_PLAQUETTE_LIMIT.md#3-from-six-zero-modes-to-the-full-operator-norm). If all are near zero, bound it at zero. Otherwise move one absolute angle near $\pi$ down to an available angle in $[\pi-3\delta,\pi-2\delta]$ and apply (10) there. The Gaussian diagonal changes by at most $C_*\delta^2$ in either comparison. Indeed reflection in each axis makes it even in that component on the grid. Average the character over these reflections to write it as a product of cosines at shortest integer representatives, then use (9) and the quadratic difference from the endpoint $0$ or $\pi$. The positive residual argument in the standard basis now gives (2) at every character.

## 5. Conditioning on distant links

Choose a translated packing with total loss for the rows of $A$ at most $C_*\|A\|_{\rm HS}^2/L$. Drop boxes where no variable face is used. This leaves the loss unchanged. All exterior links of §1 now belong to the frozen information. Apply (5) and (2) to each row to obtain
$$
             \mathbb E\|A(X-\mathbb E X)-R\|^2
                            \le C_*L^{-1/4}\|A\|_{\rm HS}^2 ,
$$
where $R$ now denotes the vector of retained quadratic statistics. By §2 the squared error from its full box Gaussian vector $AZ(Q)$ is at most $C_*\|A\|_{\rm HS}^2/L$. Add the independent Gaussian on $P-Q$. Wick pairing makes the expected squared difference of $AZ(P)$ and $AZ(Q)$ exactly the total projection loss. The squared triangle inequality proves (3), since the Gaussian marginal is unchanged by conditioning on the frozen links. This construction makes one coupling for all the rows together and allows the output dimension to vary.
