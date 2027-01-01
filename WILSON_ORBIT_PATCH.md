# A local obstruction to the gauge-orbit covariance test

30 December 2026 (New York) · Proof for review · [Raw gauge flip](WILSON_BALANCED_PATCH.md) · [Variance test](WILSON_RARE_PROBES.md#6-the-remaining-interval) · [Distant-band comparison](WILSON_REMOTE_PROBES.md) · [Lean deductions](UnifiedTheory/Audit/WilsonOrbitPatch.lean) · [Checks](scripts/check_wilson_orbit_patch.py) · [Record](data/wilson_orbit_patch.json)

## 1. Result at fixed resolution

Use a vertex gauge invariant law $\mu$ on $SU(2)$ links of the periodic four-dimensional cube of side $r$. Write $O=[Y]$ for the gauge orbit of the link field. As in the [earlier experiment](WILSON_NOISY_BANDS.md#2-an-exact-variance-calculation-for-one-trial), each of $j$ trials independently chooses one of $d=16r^4$ real coordinates uniformly and reports a sign of mean half the selected coordinate, given the same field. Write $L_j$ for indices and answers, $t=j/d$, and set
$$
 \bar Y=\mathbb E[Y\mid O,L_j],\qquad
 \Sigma_j^{\rm inv}=\operatorname{Cov}(\bar Y,\bar Y\mid L_j).
$$
Use two field assumptions, uniform in $r$.

* Each link given all the others has density between $e^{-A}$ and $e^A$ with respect to probability Haar, for a **fixed** finite $A$.
* For any $k$ prescribed plaquettes in the planes $i,4$ with $1\le i\le3$ and distinct bases, the chance that all have $|1-U_f|>1/10$ is at most $p_*^k$.

Let $U_\theta$ be the average on the largest probability mass $\theta$, splitting ties. For every $0<\epsilon<1$ there exist $t_0<\infty$ and $p_0>0$ such that if $p_*\le p_0$, then for any fixed $\alpha>0$ and fixed $T>t_0$, uniformly for $t_0\le j/d\le T$ as $r\to\infty$,
$$
 \boxed{\displaystyle
 U_{r^{-\alpha}}\!\left(\|\Sigma_j^{\rm inv}\|_{\rm op}\right)
              \ge (1-\epsilon)\,\frac{\alpha\log r}{2t}.}           \tag{1}
$$
The threshold on $r$ may depend on $A,T,\alpha,\epsilon$. It is uniform over field laws with the indicated bounds. The lower bound uses just one prescribed patch. The needed loop traces can be confined to that patch and a fixed collar, with $O(\log\log r)$ loops of length $O((\log r)^{1/3})$ at each record.

On the ordinary Wilson law at any sufficiently large **fixed** coefficient $b$, one may take $A=12b$ by the six incident faces and $p_*=2^{3/4}e^{-b/800}$ by the [face estimate](WILSON_FACE_LAPLACE_ORDER.md#1-bound). At fixed sampled resolution use [the bounded link density](WILSON_GUARD_INFORMATION.md#1-conditional-densities-and-tv) and [T2](../yang_mills_mass_gap/circle/plaquette_gap_20261211/physical/transfer/sampling.md#2-a-joint-bound-for-large-plaquette-chords) under their stated hypotheses. The latter threshold goes to zero with the level coefficient and its probability base can be arbitrarily small. These applications require no thermodynamic uniqueness.

For $J=o(d)$ and $M\ge 2t_0d$ the part of the sum from $t_0$ to $2t_0$ alone gives, at $\alpha=132$ and $\epsilon=1/2$,
$$
 \liminf_{r\to\infty}\frac{1}{d\log r}
       \sum_{j=J}^{M-1} U_{r^{-132}}(\|\Sigma_j^{\rm inv}\|_{\rm op})
                                   \ge 33\log 2>22 .                \tag{2}
$$
Thus even the orbit form of the [fixed-level test (12)](WILSON_RARE_PROBES.md#6-the-remaining-interval) fails at sufficiently large fixed level coefficient with the indicated hypotheses and terminal density. For growing $b\asymp\log r$ the allowed $A$ grows. A [different construction using local staples](WILSON_STAPLE_SIGN.md) handles that case. Neither proof gives a lower bound for the [distant-band matrix](WILSON_REMOTE_PROBES.md). Section 6 proves a separation of the two matrices.

The mechanism is local. The first measurements leave a collective sign undetermined. A few more measurements let us reconstruct a large linear reading from local loop traces at fixed data. The last link is measured in a direction that keeps the two possibilities competitive. Its choice is made only to exhibit a subset of the possible ordinary records. No adaptive probe rule is substituted for the uniform experiment.

## 2. Preparing the boundary and a reading

Take $Q=\{0,\ldots,L-1\}^3\times\{0\}$, $L\ge3$, with $m=2L^3+6L^2$ links crossing its boundary. As in [the balanced square](WILSON_BALANCED_PATCH.md#2-a-balanced-record-on-the-boundary-of-a-square), the crossing graph is a forest of disjoint stars, since each external neighbor touches a single vertex of $Q$. Its links are independent Haar, independent of the full orbit, by integration of the vertex gauges from the leaves. Orient the exits outwards, conjugating a positive link if necessary. Denote the positive fourth-direction exits by $q_x$, $x\in Q$. Reserve one different exit $q$ from $o=0$ to $w=-\hat 1$.

Use two batches of $j-d$ and $d$ ordinary trials. Put $s=t-1$ and $n=2\lfloor s/2\rfloor$. In the first batch require no observation of $q$. On each of the other $m-1$ exits require no real-coordinate visits, and $n$ visits with balanced signs on each imaginary coordinate. Let this be $E$. We will take $s$ large, $m=O(\log r)$ and $L\to\infty$. The [forest computation (4)–(6)](WILSON_BALANCED_PATCH.md#2-a-balanced-record-on-the-boundary-of-a-square) gives
$$
           \log\Pr(E)\ge -(m-1)(s+C\log s)-4s-o(1).                \tag{3}
$$
Indeed the prescribed count is $3(m-1)n$ with the avoidance probability using all $4m$ boundary coordinates. The missing link contributes just the zero-count cost. The relative Poisson approximation here and below follows from $(j-d)_{3(m-1)n}/(j-d)^{3(m-1)n}=1+o(1)$ and expanding the log of the avoidance factor. This is uniform on fixed $t$ intervals as above.

Conditional on $E$ alone, the orbit law is unchanged. The measured exits are independent with densities proportional to $\prod_{a=1}^3(1-q_a^2/4)^{n/2}$ in their imaginary coordinates. In particular each has probability at most $C n^{3/2}e^{-n\rho^2/16}$ of chord greater than $\rho$ from its real sign. The other trials in this batch sample off-boundary coordinates uniformly at density at least $s$. The same central gauge flip on all of $Q$ preserves the full first-batch likelihood on $E$.

Write $\sigma_x=\operatorname{sgn}(\operatorname{Re}q_x)$. From the first batch estimate $\sigma_x\sigma_y$ on the grid edges $xy$ of $Q$ by the sign of $\operatorname{Re}(\widehat U\overline{\widehat V})$, with $U$ the internal link, $V$ its translated copy one step in direction 4, and coordinate estimates twice their sample sign means clipped to $[-1,1]$ with zero for empty counts. The [five-witness proof](WILSON_BALANCED_PATCH.md#3-reading-the-relative-signs) gives
$$
      \Pr(\text{comparison errors on all of } k
                   \text{ prescribed edges}\mid E)\le p^k,          \tag{4}
$$
with $p$ arbitrarily small by taking $t_0$ large and $p_0$ small independently of $A$. Here a greedy matching has size at least $k/11$ since the maximum degree is six. Each error has a witness among two boundary deviations, one face deviation and two link-estimate errors. On the matching the faces have distinct bases. Among the chosen witnesses at least a third have one type, using the joint bounds for that type alone. Thus $p=(5u^{1/3})^{1/11}$ suffices for small $u$, where $u$ bounds the bases for each of the three types. This uses only the joint sign estimate, the forest law and the assumed face bound.

We need more than small mean decoding error because later conditioning can cost a fixed, very large density ratio. For any small $\delta>0$ there is a record-measurable choice of signs $\widehat\sigma_x$ such that, for the above thresholds chosen in terms of $\delta$,
$$
  f=L^{-3}\sum_{x\in Q}\widehat\sigma_x\operatorname{Re}q_x,
       \qquad \Pr(|f|<1-\delta\mid E)=o(1).                         \tag{5}
$$
The first batch fixes the coefficients of a linear direction for testing the conditional covariance. The variance inequality instead requires the invariant reading to be chosen before sampling.

## 3. A high-probability sign estimate

Decode each of the $L$ layers parallel to axes 1 and 2 by minimizing disagreements on that square. Break ties deterministically. In each layer the [dual cycle proof of (8)](WILSON_BALANCED_PATCH.md#3-reading-the-relative-signs) decomposes the discrepancy cut into edge-disjoint simple dual cycles. Every such cycle has at least half its edges in error. The smaller side of a cycle of length $k$ has at most $k^2$ vertices, and the minimum number of wrong vertex signs up to reversal is at most the sum of these bounds. These statements apply also at the free boundary of a layer.

Fix $0<\beta<\min(\delta/8,1/16)$. Put $K=\lceil C_1\log L\rceil$. The probability that any layer has a qualifying cycle of length greater than $K$ is at most $4L^3\sum_{k>K}(8\sqrt p)^k=o(1)$ for small $p$ and sufficiently large $C_1$. For $2\le k\le K$ put $h_k=\lceil\beta L^2/k^4\rceil$. By the count $4L^2 4^k$ in one layer and (4), the probability that some layer has at least $h_k$ **edge-disjoint** qualifying cycles of length $k$ is at most
$$
       L\binom{4L^2 4^k}{h_k}(2^k p^{k/2})^{h_k}
            \le L\left[\frac{4e k^4}{\beta}(8\sqrt p)^k\right]^{h_k}.
$$
Indeed for the disjoint cycles choose the witnessing error sets and use (4) on their union. We only use the binomial coefficient to count the candidates. Make the bracket at most $1/2$ simultaneously for $k\ge2$. The sum through $K$ is $o(1)$ since $h_k\ge\beta L^2/K^4$. Outside these failures each layer has, up to its own sign, at most $\beta L^2\sum_{k\ge2}k^{-2}<\beta L^2$ wrong vertices.

Between any two consecutive layers the chance of at least $L^2/4$ wrong vertical comparisons is at most $2^{L^2}p^{L^2/4}$. Sum over layers. On the resulting good event majority vote on the vertical products after applying the two layer decodings determines their relative reversal, since $1/4+2\beta<1/2$. Align from the first layer on. The resulting sign list has at most $\beta L^3$ wrong vertices up to one common reversal.

By the independent tilted Haar law of the exits under $E$, the fraction with $1-|\operatorname{Re}q_x|>\delta/4$ is below $\delta/4$ except with probability $o(1)$, after increasing $t_0$. This follows from the one-link tail and the variance of the empirical fraction. Thus the loss in the absolute average in (5) is at most $2\beta+\delta/2<\delta$. This proves (5) with an error tending to zero for fixed thresholds.

## 4. Recovering the reading from a few loops

Let $k=\lceil\log L\rceil$. Choose $k$ sites of $Q$ independently uniformly with replacement, independently of the field and the first batch. In this paragraph only, average over this choice. With $f$ as above, the average $f_k$ of the corresponding $k$ summands satisfies $\mathbb E[(f_k-f)^2\mid E]\le 1/k$. Hence there exists a **deterministic** list of $k$ sites for which the same bound holds. Fix such a list before the second batch. Repetitions cause no problem. In particular $|f_k-f|\le\delta$ with conditional probability $1-o(1)$ given $E$. No cost for searching for sites in a realized record is used.

At the corner $o$, let $G_1,G_2,G_3$ be the three elementary plaquette products in the positive 12, 13 and 23 planes based there, all inside $Q$, and $G_0=1$. Write $G$ for the real four-by-four matrix with rows the quaternion coordinates of these four products. Conditional on $E$,
$$
                        \Pr(s_{\min}(G)< L^{-1/16}\mid E)=o(1).
                                                                    \tag{6}
$$
In fact choose one opposite edge special to each elementary square, lying in neither other square. Condition on the complement of these three links. Their joint density is bounded above by $e^{3A}$ relative to product Haar, by the chain rule and mixing the one-link bounds. The event $E$ has likelihood depending only on boundary links and does not change this conditional law. For Haar on the three links the three products are independent Haar even with the other factors fixed. Three independent Haar quaternions together with $1$ span $\mathbb R^4$ almost surely, since a proper linear subspace has zero spherical measure. This proves (6), uniformly for fixed $A$.

For a selected $x$ use a simple path $P_x$ from $o$ to $x$ inside $Q$ and a simple path $R_x$ from $x+\hat4$ to $w$ outside $Q$, writing the same letters for products. One may retrace the translated internal path, then step to $w+\hat4$ and to $w$. Use coordinate paths of length $O(L)$, and no boundary link in either path. The gauge invariant numbers needed are
$$
              W_{\ell x}=\operatorname{Re}
                           (G_\ell P_x q_x R_x\bar q),
                             \qquad 0\le\ell\le3 .                  \tag{7}
$$
Here $\bar q$ denotes quaternion conjugation of the reserved link. Each is the half-trace of a closed walk. Given $G_\ell,P_x,R_x,q$, the four numbers determine $q_x$ when $G$ is invertible. The matrix taking the four real entries of a variable $v$ to the four real parts in (7) is $G$ times an orthogonal matrix. Indeed $v\mapsto P_x v R_x\bar q$ preserves lengths and $\operatorname{Re}(ab)$ is the dot product of $a$ and the conjugate of $b$.

### A second design with affordable precision

Put $h=\lceil L^{3/2}\rceil$. In the second batch of $d$ trials require exactly $h$ visits to **each coordinate** of each distinct link used in the $G_\ell,P_x,R_x$, and of $q$. Require no other visits to the boundary. This event $D$ uses only indices. Write $l$ for the number of prescribed nonboundary links, so $l=O(1+kL)$, $H=4h(l+1)$ visits are prescribed and $a_D=4(m+l)$ coordinates are excluded for the other visits. The exact probability is
$$
  \Pr(D)=\frac{(d)_H}{d^H(h!)^{4(l+1)}}(1-a_D/d)^{d-H},\qquad
            \log\Pr(D)\ge -4m-o(m) .                               \tag{8}
$$
Here $H\log h=O(L^{5/2}(\log L)^2)=o(m)$, $l=o(m)$ and $a_D^2+H^2=o(d)$ when $m=O(\log r)$. The number of ordered positions in the original record is essential for (8).

Hold back the $4h$ answers on $q$. Denote the rest of the record, including **all** designs, by $L^-$. From the second batch estimate each prescribed nonboundary coordinate by twice its sign mean without clipping. Conditional on the field and designs, these estimates are independent, unbiased and have variance at most $4/h$. Conjugate to reverse a link. For every one of the paths just used, including an elementary square, the product estimate $\widehat P$ has
$$
       \mathbb E[|\widehat P-P|^2\mid Y,\text{designs}, E]
                    \le (1+16/h)^{|P|}-1=O(L^{-1/2}) ,            \tag{9}
$$
where $|P|$ in the exponent is path length and the design satisfies $D$. Each separate path uses distinct links, so the product is unbiased by multilinearity and squared norms multiply. We require no independence between path estimates. A union bound over $O(1+\log L)$ paths shows that all product errors are at most $L^{-1/8}$ except with probability $o(1)$.

Let $\mathcal G$ be the simultaneous good event for (5), (6), (9) and $|f_k-f|\le\delta$. It is measurable given $L^-$ and all true links **other than $q$**. By (5)–(9) its probability given $E,D$ tends to one. Thus on a fraction $1-o(1)$ of the partial records given $E,D$,
$$
                         \Pr(\mathcal G^c\mid L^-)=o(1) .
$$
For example take the square root of the averaged error as the threshold and apply Markov. This order of conditioning keeps the high-precision readings on the ordinary field distribution before the last answers are used.

## 5. Choosing one possible completion of a partial record

Fix a good $L^-$. There has been no answer on $q$. Thus its conditional density given $L^-$ and all other true links remains in $[e^{-A},e^A]$. For **any** nonzero nonnegative likelihood $w(q)$ of finite positive Haar integral, the distribution of the other links under the extra tilt has density at most $e^{2A}$ relative to its current law. Indeed $w$ integrated against the conditional density and against the marginal density is within the same two multiples of its Haar integral. Consequently $\mathcal G$ still has probability $1-o(1)$ after every such tilt. This step uses $A$ fixed as $r$ grows.

For $y\in S^3$ introduce the positive continuous interpolation of sign likelihoods
$$
     w_y(q)=\prod_{i=0}^3
        (1+q_i/2)^{h(1+y_i/2)/2}
        (1-q_i/2)^{h(1-y_i/2)/2}.
$$
Orient the signs in the convention of $q$ by reversing imaginary signs if required. Let $g(y)$ be the mean of $f$ under this tilt given $L^-$. The likelihood of $L^-$ is unchanged by the central flip on $Q$, so $f,q$ go to $-f,-q$ in a symmetry of its conditional law. Since $w_{-y}(-q)=w_y(q)$, $g$ is odd. It is continuous by compactness at fixed $h$. Following a semicircle from a direction to its negative supplies $y$ with $g(y)=0$.

Use as the actual plus counts the nearest integers to $h(1+y_i/2)/2$ at the four coordinates, with any fixed ordering of their signs. We record why this gives
$$
               |\mathbb E[f\mid L_j]|=o(1),\qquad
                \Pr(|q-y|>L^{-1/8}\mid L_j)=o(1) .                \tag{10}
$$
Here $L_j$ is this completed record. Uniformly in $y$, $w_y(q)/w_y(y)$ lies between $\exp(-Ch|q-y|^2)$ and $\exp(-ch|q-y|^2)$. Indeed each one-dimensional log factor has derivative zero at $q_i=y_i$ and second derivative between $-h$ and $-h/9$ on $[-1,1]$. Integrating on a cap of chord $h^{-1/2}$ gives a lower bound $c e^{-A}h^{-3/2}w_y(y)$ for its conditional normalizer. The resulting upper tail at radius $L^{-1/8}$ tends to zero since $h L^{-1/4}\to\infty$. Rounding multiplies the likelihood up to a constant by
$$
    R(q)=\prod_i\left(\frac{1+q_i/2}{1-q_i/2}\right)^{\Delta_i},
                              \qquad |\Delta_i|\le1/2 .
$$
This multiplier is bounded above and below by positive absolute constants and uniformly Lipschitz. In the interpolated mean of $fR$ we can subtract $fR(y)$ since $g(y)=0$. The remaining expectation is $o(1)$ by the cap bound and $|f|\le1$, proving both claims. Only the rounded counts are used in the original experiment. For each fixed finite design the sign record takes finitely many values, so the choice of one successful completion at each partial record needs no measurable selection on the sphere.

### Large covariance after gauge averaging

Estimate $q$ in the coefficient matrix of (7) by twice the empirical sign means for these last counts. It differs from $y$ by $O(1/h)$ in Euclidean norm. Use the product estimates of §4 for the other coefficients. On $\mathcal G$ and the good event in (10), all matrix errors in operator norm are $O(L^{-1/8})$ by telescoping a fixed number of bounded quaternion products. The exact least singular values are at least $L^{-1/16}$, so for large $L$ the approximate inverses have norm at most $2L^{1/16}$. Apply them to the **exact** invariant numbers (7). The recovered vectors differ from the corresponding $q_x$ by $O(L^{-1/16})$, since each true vector has unit length. Take zero in case of a singular estimate and clip the estimated real coordinates to $[-1,1]$.

With $\mathcal W$ the list (7), this produces a reading $F(\mathcal W,L_j)$ of modulus at most one by using the signs and average for $f_k$. Its error from $f$ is at most $\delta+O(L^{-1/16})$ with probability $1-o(1)$ in the completed posterior. Also $|f|\ge1-\delta$ with probability $1-o(1)$ there. Together with (10) and least squares projection this gives
$$
 \begin{aligned}
  \operatorname{Var}(\mathbb E[f\mid O,L_j]\mid L_j)
    &\ge\operatorname{Var}(\mathbb E[f\mid\mathcal W,L_j]\mid L_j)\\
    &\ge\operatorname{Var}(f\mid L_j)-\mathbb E[(f-F)^2\mid L_j]\\
    &\ge(1-\delta)^2-\delta^2-o(1)=1-2\delta-o(1).
 \end{aligned}                                                       \tag{11}
$$
Use the unit direction with entries $L^{-3/2}\widehat\sigma_x$ on the real coordinates of the $q_x$ and zeros elsewhere. Its linear statistic on the raw field is $L^{3/2}f$, so (11) gives an orbit Rayleigh quotient at least $(1-2\delta-o(1))L^3$. No claim that $f$ itself is invariant has been used.

### Probability of the completed records

Given $L^-$ every particular string of the remaining $4h$ signs has probability at least $4^{-4h}$ by the sign rule and conditional independence given the field. Its log cost is $o(m)$. Fix $0<\eta<1/4$ and take the largest $L$ with
$$
                   m=2L^3+6L^2\le (1-\eta)\alpha\log r/t .
$$
Uniformly on $[t_0,T]$, $L\to\infty$ and $L^3=(1-o(1))(1-\eta)\alpha\log r/(2t)$. Combining (3), (8), the good fraction for $L^-$ and the last string gives probability at least
$$
              \exp\{-m[t+3+C\log(t+1)]-o(m)\}
$$
for the large Rayleigh quotient. Increase $t_0$ until $3+C\log(t+1)\le\eta t/2$ throughout $t\ge t_0$. The probability is then at least $r^{-\alpha}$ eventually. First choose $\delta,\eta$ so $(1-2\delta)(1-\eta)>1-\epsilon$, then the thresholds in the above estimates. This proves (1). Summing (1) on $[t_0,2t_0]$ with factor $1/d$ gives (2) by the harmonic sum.

Both lower bounds persist for [the operator after deleting nearby blocks](WILSON_NOISY_BANDS.md#6-the-distant-part-and-the-missing-inequality) at any radius $R=o((\log r)^{1/3})$ on this fixed interval. Indeed each row restricted to the real coordinates of the positive time exits loses at most $(2\lfloor R\rfloor+1)^3=o(L^3)$ entries, each of magnitude at most one. This bounds the loss in the exhibited unit direction. The [design restriction](WILSON_PROBE_PATHS.md#5-a-high-probability-design-event-that-deletes-the-exhibited-patches) instead excludes the displayed records at $\alpha=132$. The [typical-history proof](WILSON_TYPICAL_ORBIT.md#5-the-fixed-level-construction) uses shorter boundaries to defeat even this filter when the density interval is sufficiently long.

## 6. A separation from prediction by distant bands

For each coordinate $e$ let $H_e$ be any fixed reading of links at sup distance at least $D$ from its link. Put $Z_e=\mathbb E[Y_e\mid L_j,H_e]$, $K_j=\operatorname{Cov}(Z,Z\mid L_j)$ as in the [distant-band argument](WILSON_REMOTE_PROBES.md). Suppose the expected TV between the joint conditional law of a link and the distant list given $L_j$ and the product of their conditional marginals is at most $\Delta$. Disintegrate first over the distant list and use contraction to a reading of that list. Then
$$
        \mathbb E|Z_e-\mathbb E[Y_e\mid L_j]|
           \le2\Delta,\qquad
        U_\theta(\|K_j\|_{\rm op})\le4d\Delta/\theta .              \tag{12}
$$
Indeed the difference has magnitude at most two, and summing its second moments bounds the expected trace. No joint matrix order between the different predictors is needed.

For example on bare Wilson cubes take $b$ sufficiently large and fixed, $t_*=\max(t_0,65536 b)$, $D=\lceil512\log r\rceil$ and $\alpha=132$. Uniformly for $t_*\le j/d\le 2t_*$ the [dense TV bound](WILSON_DENSE_PROBE_TAILS.md#1-two-bounds-at-high-density) gives $\Delta\le 2(125/192)^D\le2r^{-219}$. Consequently
$$
       U_{r^{-132}}(\|K_j\|_{\rm op})\le128r^{-83},\qquad
       U_{r^{-132}}(\|\Sigma_j^{\rm inv}\|_{\rm op})
                                   \ge 33\,\frac{\log r}{t},        \tag{13}
$$
using $\epsilon=1/2$. Both are estimates on the same law at the same probe counts. In fact the large orbit quotient occurs on probability at least $r^{-132}$ while $\Pr(\|K_j\|>r^{-40})\le128 r^{-175}$ by the mean estimate. There are records exhibiting both behaviors at once.

At fixed sampled level the same comparison holds with the hypotheses of the [sampled terminal estimate (6)](WILSON_BINARY_POSTERIOR.md#5-the-exact-sampled-marginal-at-a-fixed-level), with $t_*\ge T_b$ and $D=C_h\log r$ for a sufficiently large fixed $C_h$. This last example may use densities beyond the intended stopping time. The obstruction (2) itself uses just the lower interval $[t_0,2t_0]$ inside the intended experiment when $T_b\ge2t_0$.

The invariant variance in (11) is visible from a local set of physical loops. Thus allowing the full orbit in the predictor can be much more expensive than using only the far bands. The [upper bound (3) for the distant-band sum](WILSON_REMOTE_PROBES.md#4-use-on-time-bands-and-what-is-missing) throughout the required interval is still open. In particular (13) is not a spatial mixing estimate on the unobserved field.

## 7. Independent checks and scope

The [finite replay](scripts/check_wilson_orbit_patch.py) checks the boundary, reference plaquettes and paths on four cubes. On a $2\times2\times2$ grid it tests all 4,096 edge error patterns, including all 25,600 pairs of layer optima with a fixed corner sign. It also recovers 1,920 coordinates by exact integer determinant identities in 480 four-trace systems. The [record](data/wilson_orbit_patch.json) includes counts for the design, curvature and exponent checks.

A separate finite model takes a common sign $z$ and a quaternion $q$ in the eight signed coordinate directions. Give the states with $\operatorname{Re}q=z$ relative weight $2,16$ or $256$ in three separate runs and all other states weight one. The observed class is $z\bar q$. Use the counts of §5 for either the positive real direction or a positive imaginary direction, and compare the variance of the conditional mean of $z$ given its class in the resulting posterior. With four visits per coordinate the imaginary choice gives **less** explained variance in all three runs. With 128 visits it gives more than $0.999$ in each, while the real choice gives $0.888,0.221,0.015$ rounded down to thousandths. The symmetry forces centering for the imaginary choice even at low precision. Centering alone does not give (11).

The [Lean file](UnifiedTheory/Audit/WilsonOrbitPatch.lean) and [axiom audit](scripts/CheckWilsonOrbitPatch.lean) cover 19 deductions including the majority and tilt estimates, an intermediate value step, centering after rounding, recovery error and the numerical comparison. The conditional field laws, cycle estimates, asymptotics and physical implications are outside this formalization. The result excludes a proposed sufficient estimate under its stated hypotheses. It implies neither a positive nor a zero continuum mass gap.

Run from the project root.

~~~sh
OPENBLAS_NUM_THREADS=1 VECLIB_MAXIMUM_THREADS=1 python3 -B -W error scripts/check_wilson_orbit_patch.py | diff -u data/wilson_orbit_patch.json -
OPENBLAS_NUM_THREADS=1 VECLIB_MAXIMUM_THREADS=1 python3 -B -W error scripts/check_wilson_orbit_patch.py --lean
~~~
