# The full orbit cost is large on typical probe histories

30 December 2026 (New York) · Proof for review · [Path criterion](WILSON_PROBE_PATHS.md) · [Bare local estimate](WILSON_STAPLE_SIGN.md) · [Fixed level](WILSON_ORBIT_PATCH.md) · [Distant bands](WILSON_REMOTE_PROBES.md) · [Lean deductions](UnifiedTheory/Audit/WilsonTypicalOrbit.lean) · [Checks](scripts/check_wilson_typical_orbit.py) · [Record](data/wilson_typical_orbit.json)

## 1. What happens after filtering the indices

Use the uniform binary measurement experiment of [the path bound](WILSON_PROBE_PATHS.md#1-result), with $d=16r^4$, $O$ the gauge orbit, $L_j$ the first $j$ indices and answers, and
$$
  \lambda_j=\|\operatorname{Cov}(\mathbb E[Y\mid O,L_j]\mid L_j)\|_{\rm op},
  \qquad S_n=\sum_{j=0}^{n-1}\log(1+\lambda_j/(3d)).
$$
All times use prefixes of **one ordinary sequence**. All logarithms are natural.

**Bare Wilson cube.** For the usual four-dimensional periodic isotropic $SU(2)$ Wilson integral at $b\asymp\log r$, and $\liminf n/(bd)>0$, for every $\epsilon>0$,
$$
     \boxed{\displaystyle
       \Pr\left\{ S_n\ge(4/3-\epsilon)\log r\,\log\log r\right\}
                           \longrightarrow 1 .}                   \tag{1}
$$
Consequently the [path test (10)](WILSON_PROBE_PATHS.md#6-what-remains-for-the-mass-estimate) fails for the orbit matrix for **any** design filter $G$ with $\liminf\Pr(G)>0$. Indeed the joint failure probability is at least $\Pr(G)-o(1)$. This includes the filter in §5 of that note. It also implies the lower coefficient four in [the bare sum (2)](WILSON_STAPLE_SIGN.md#1-result-on-a-refining-wilson-lattice) at tail exponent $a=0$ when $J=o(d)$, since we will prove (1) on the suffix from $J$ and $\log(1+x)\le x$.

**Fixed resolution.** For a vertex gauge invariant law under the [fixed link-density and joint plaquette hypotheses](WILSON_ORBIT_PATCH.md#1-result-at-fixed-resolution), for every $0<\epsilon<1$ there are $t_0$ sufficiently large and a sufficiently small threshold on the joint plaquette probability base such that, for each fixed $T>t_0$, $n\ge Td$,
$$
   \boxed{\displaystyle
     \Pr\left\{S_n\ge (1-\epsilon)\frac23
                           \log(T/t_0)\log r\right\}\longrightarrow1 .}  \tag{2}
$$
The link-density constant is fixed in $r$. Thus for sufficiently large fixed terminal density in this regime the sampled orbit test fails too. For example choose $\epsilon=1/4$, $T=e^5t_0$. The lower coefficient is then $5/2$. A sampled application assumes the specified bounds on the actual sampled field.

**Why the index filter misses this.** The older proofs constructed an individual long boundary with cost greater than $4\log r$ so that even the union over all its positions could be rare. Here the cost is strictly **less** than $4\log r$. Many shorter boundaries are available. Each needs an extra string of answers that has small conditional probability. Which string works may depend on all other observed answers, so independence of the placements alone cannot prove the result. Sections 2 and 3 treat that dependence without any spatial mixing hypothesis.

Neither (1) nor (2) gives a lower bound for prediction from distant time bands. The mechanism uses a local invariant reading that can differ from one place and time to another.

## 2. A bound on the influence of one randomly included observation

Let $W_1,\ldots,W_M$ be arbitrary jointly distributed finite records. They may share other latent variables. For a real random variable $H$ with $|H|\le B$ write $h(S)=\mathbb E[H\mid W_k,\ k\in S]$ for a deterministic set $S$. Fix $i$. Take $j$ uniformly among the other $M-1$ indices and include each of the remaining $M-2$ indices independently with probability $p\in(0,1)$ to form $S$. These choices are independent of all records. Then
$$
  \mathbb E\big[(h(S\cup\{j\})-h(S))^2\big]
                  \le B^2 \max_k\Pr(\operatorname{Bin}(M-2,p)=k)
                  \le \frac{C B^2}{\sqrt{M p(1-p)}}              \tag{3}
$$
for $M\ge4$. This also holds conditionally on arbitrary common initial data when the inclusion coins are still independent of all the potential records and latent variables.

Indeed let $a_k$ be the average of $\mathbb E h(A)^2$ over all $k$-subsets outside $i$. Conditional on $|S|=k$ the mean square on the left is $a_{k+1}-a_k$ by the orthogonality of conditional expectations. The increments are nonnegative and sum to at most $B^2$. Average with the binomial probabilities. For the last estimate, Fourier inversion of the binomial polynomial bounds any atom by the integral mean over $[-\pi,\pi]$ of
$$
       |1-p+p e^{iu}|^{M-2}
       \le \exp\{-2(M-2)p(1-p)\sin^2(u/2)\}.
$$
Use $\sin(|u|/2)\ge |u|/\pi$ and the Gaussian integral. In particular the average absolute change in a bounded posterior moment is $O(B[Mp(1-p)]^{-1/4})$.

## 3. Simultaneous chances of a useful answer string

Here and below all parameters may vary with $r$. Condition on initial data giving $M$ candidate sites. At site $i$ an independent coin of probability $p$ decides whether $W_i$ will be shown. The coins are independent of the joint law of all possible $W_i$ and the hidden state $Y$. The alphabet sizes are at most $K$. Given any shown letters elsewhere, every letter at the remaining site has probability at least $\nu>0$. Suppose
$$
       M\ge r^c,\quad
       K,\ \nu^{-1},\ p^{-1},\ (1-p)^{-1}=r^{o(1)}                \tag{4}
$$
for fixed $c>0$. The bounds on these four quantities are uniform. Denote the active set by $A$. The initial data may determine at each site a statistic $|f_i(Y)|\le1$ and a decoder $|g_{iw}(O)|\le1$ for each possible letter $w$. They must be fixed before the activation coins or any of the candidate letters are seen.

For a set $S$ of other active sites and the letter $w$ at $i$ form the conditional score
$$
  R_i(S,w)=\operatorname{Var}(f_i\mid W_S,W_i=w)
           -\mathbb E[(f_i-g_{iw})^2\mid W_S,W_i=w] .
$$
All expectations include the common initial conditioning. The score is a lower bound on the variance of the conditional mean of $f_i$ given $O$ in this posterior, by the minimum squared prediction property. Fix $0<\eta<1$, and put $\phi(u)=\min(1,\max(0,2(u-1+\eta)/\eta))$. Thus $\phi$ is zero through $1-\eta$ and equals one from $1-\eta/2$ upwards.

For $S=A\setminus\{i\}$ let
$$
  P_{iw}(S)=\Pr(W_i=w\mid W_S),\quad
  D_i(S)=\sum_w P_{iw}(S)\phi(R_i(S,w)),\quad
  X_i(S)=\frac{\phi(R_i(S,W_i))}{\max(\nu,D_i(S))}.
$$
If **some** letter has score at least $1-\eta/2$, then $D_i(S)\ge\nu$ and the conditional mean of $X_i(S)$ given $W_S$ is one. In all cases it is at most one and $0\le X_i(S)\le1/\nu$. We will show that if the expected fraction of sites without such a possible letter tends to zero, then with probability tending to one there is an **active** $i$ with actual score greater than $1-\eta$. The expected fraction may include averaging over the initial data, provided (4) holds with probability tending to one. We discard initial data violating (4) and set the normalized statistic below to zero there.

### Dependence of the normalized score on another site

For $j\ne i$ and $S$ outside $i,j$ compare $X_i(S\cup\{j\})$ with $X_i(S)$, always using the same potential $W_i$. Consider the four moments for each letter
$$
     \mathbb E[\mathbf1_{W_i=w} H\mid W_S],
       \quad H=1,\ f_i,\ f_i^2,\ (f_i-g_{iw})^2 .
$$
The first is $P_{iw}$. The other three divided by the first determine $R_i$. If $D$ is the sum of absolute changes of these $4K$ or fewer moments, each score changes by at most $C D/\nu$. Indeed for a numerator $a$ of modulus at most $4b$ with denominator $b\ge\nu$, the ratio changes by at most $(|\Delta a|+4|\Delta b|)/\nu$, and the conditional means of $f_i$ lie in $[-1,1]$. The change of $D_i$ is at most $C_\eta D/\nu$ by summing probability changes and using the maximum change of $\phi$. Consequently the change of $X_i$ is at most $C_\eta D/\nu^3$. By (3), for each $i$, averaging over $j$ and $S$ as there,
$$
  \mathbb E|X_i(S\cup\{j\})-X_i(S)|
       \le C_\eta K\nu^{-3}[Mp(1-p)]^{-1/4}.                       \tag{5}
$$
This comparison uses the same prescribed decoder in both scores. A discontinuous choice of one best letter using the other active sites would not justify (5).

### Second moment

Put $Z=(Mp)^{-1}\sum_{i\in A}X_i(A\setminus\{i\})$. Its conditional mean given the initial data is at most one and at least one minus the expected fraction of sites without a possible good letter. Indeed activation of $i$ is independent of the statuses and data elsewhere. The diagonal contribution to its second moment is at most $1/(Mp\nu)$ since $X_i^2\le X_i/\nu$.

For an ordered pair of active sites take $S=A\setminus\{i,j\}$. With both active the product is $X_i(S\cup\{j\})X_j(S\cup\{i\})$. Replace the first factor by $X_i(S)$, at mean cost at most the right side of (5) divided by $\nu$ after averaging the pair. The new product has expectation at most one. Indeed $X_i(S)$ is measurable given $W_S,W_i$, and the second factor has conditional mean at most one given just these data. Thus
$$
   \mathbb E Z^2\le 1+\frac1{Mp\nu}
       + C_\eta K\nu^{-4}[Mp(1-p)]^{-1/4}=1+o(1).                 \tag{6}
$$
Here the two activation probabilities cancel the $p^2$ in the normalization. Under the good-letter hypothesis $\mathbb E Z\to1$, so $\mathbb E(Z-1)^2\to0$. If there is no active success then $Z=0$. In fact with probability tending to one there are at least $Mp\nu/2$ active successes. No spatial independence of their posterior scores is used.

## 4. Many candidates on the bare lattice

Use independent rate-one Poisson clocks on the $d$ real coordinates, marking each ring with its usual answer. At time $t$ the ordered observations have the same posterior as their counts and answers, since the times and ordering carry no further field information. The marks in global order have the original discrete law. Write $N(t)$ for the number of rings.

Fix $0<\alpha<4$ and use $(\log b)^{12}\le t\le b/\log b$. Write $x=\log r$, $l=\log b$. Use the segment, three held links $q_0,q_1,q_2$ and neighboring links of [the bare design](WILSON_STAPLE_SIGN.md#2-design-and-probability), with $L$ largest such that $m=6L+2\le\alpha x/t$. Now $m=(\alpha+o(1))x/t$ uniformly and $m\to\infty$. Take $R=r^{4-o(1)}$ translates with disjoint boxes of side $4L+40$. All local estimates, comparison trees and the three held links for each segment are in its own box.

Use the same integers $n_0=2\lfloor t/2\rfloor$, $N_0=2\lfloor b/(2l^2)\rfloor$ and $h=\lceil\sqrt b\,l^2\rceil$ for the three prescribed precisions. At each segment require the following preliminary event.

* Make the ordinary balanced requests on $m-2$ exits, the $N_0$ balanced request on $u_0$ and the $N_0$ unrestricted requests on the six comparison links, exactly as there.
* On the three held links allow either **no visits** or the prescribed counts of $h$ on each of six imaginary coordinates with no other visits. Do not reveal which alternative occurred or any of these answers.

These preliminary events are independent across boxes. Their counts use disjoint clocks. The only specified signs are on boundary forests whose union is still a forest, so their likelihoods average independently by vertex gauge invariance. The probability of each preliminary event is
$$
                           u=r^{-\alpha+o(1)}.                     \tag{7}
$$
To see this, each ordinary exit costs $t+O(\log t)$ in negative log probability by the balanced Haar integral and the independent Poisson count formula. The exceptional counts outside the three links cost $O(t+N_0\log b)=o(x)$. The two alternatives on the three links have combined probability
$$
             e^{-12t}(1+w),\qquad w=t^{6h}/(h!)^6,
             \qquad p=w/(1+w).
$$
Thus $p$ is the conditional probability of activation. Both alternatives have probability at least $\exp(-O(t+h\log b))=r^{-o(1)}$. The additional letter $W_i$ when active consists of the $6h$ answers in a fixed per-coordinate order. We may generate this potential letter even at an inactive site, independently of the clocks given the field. Its alphabet size is $K=2^{6h}$ and $\nu=4^{-6h}$ is a uniform lower bound for each letter probability even given the field.

Screen these preliminary sites further by the event $B$ of [the partial record proof](WILSON_STAPLE_SIGN.md#3-a-set-of-partial-records-stable-under-all-completions). In detail put $\rho=l^2/\sqrt{N_0}$, estimate the six neighboring links, and require $\widehat v_0\overline{\widehat u_1}$ near either real sign and $\widehat u_i\widehat v_i\overline{\widehat u_{i+1}}$ near $+1$ for $i=1,2$, all within $(1+C_0)\rho$. The test uses no held answers or activation coins. Let $M$ be the number retained.

We need a high-probability lower bound on $M$. The event of preliminary success and all three **true** held links within $\rho$ of $+1$ has probability at least $c u\rho^9$ independently across boxes. The augmented forest includes those links. Its success count exceeds $c R u\rho^9/2$ with probability tending to one by the binomial variance bound. These true-link conditions are used only to prove the count estimate. They are never included in the data. A site counted this way passes $B$ unless the local error $D$ of the same proof exceeds $\rho$. Given preliminary success the probability of that error is at most $b^C e^{-c l^4}$ by the moment estimate (4) there. Markov's inequality for the total number of errors gives
$$
                  M\ge c' R u\rho^9\ge r^{(4-\alpha)/2}           \tag{8}
$$
with probability tending to one. The clock version of the moment estimate uses the same balanced law, six fixed counts and orbit law.

Expose as common data the record except the activations and potential letters at these $M$ sites. This includes revealing the complete data at sites rejected by the preliminary or $B$ tests. One can first make the two-way count flags, then expose all unrestricted data and the screens, and finally reveal the held records at rejected sites. Conditional on all these common data the remaining activation coins are independent with parameter $p$ and independent of the joint law of the field and the potential letters. Each flag depends on its own three clocks' groups alone, and the screens use no clock in those groups. In particular one never conditions on a prescribed total number of clock rings. Equation (4) of this note follows from (7)–(8) and $h=o(\log r)$.

### Successful hypothetical completions

At each retained site, $f_i$ is the average of the real exits signed by its comparison tree, rooted at $q_0$. It depends on the field and the common data alone. Preassign $g_{iw}$ to be the clipped combination of the [two transported readings (14)](WILSON_STAPLE_SIGN.md#4-centering-the-sign-and-reading-a-small-displacement). As direction use the normalized pair of empirical sign means on the two imaginary coordinates of $q_0$ in $w$, using a fixed unit vector in case of zero length. This agrees up to $O(1/h)$ with the interpolating direction for the rounded string used in that proof. On the successful posterior event (13) there both readings are bounded by $1+o(1)$ in modulus, so this change has $o(1)$ effect on its squared prediction error after clipping.

For one fixed site average over the other activations and their data, withholding only this site's three-link record. The law used to test the good partial record is exactly the law conditioned on the preliminary event there, followed by observation of the other data. The count flag at the withheld links has no field likelihood. In particular the activation statuses of all *other* candidates are integrated with their correct probabilities. Grouping their data as above does not tilt this law. Under preliminary success the unconditional estimates (4) and (7) of the bare proof hold unchanged. For off-design estimates use independent Poisson counts of mean $t$, giving $\mathbb E e^{-s\,\mathrm{count}}=\exp(-t(1-e^{-s}))$. The local bound (4) uses only the single-face exponential moment, balanced Haar integral and fixed counts.

Consequently the chance per proposed box of preliminary success, $B$, and failure of the conditional bounds (8) of the bare proof is $o(u\rho^9)$. Indeed the two Markov errors given preliminary success can be made at most $b^{-C_1}$ and $e^{-c_1 l^{10}}$ with $C_1$ arbitrarily large. For all other retained sites the argument from (9) to (15) there applies. The central flip centers a continuous tilt of the held signs, rounding has negligible effect, and the Wilson displacement estimate makes the two invariant readings decode the common sign. Thus for **some** possible letter the score exceeds $1-\eta/2$ for each fixed $\eta>0$ and large enough $r$. The comparison tree and the decoder for each letter have already been fixed.

Sum the failure bound over the $R$ boxes and use (8). The expected fraction without a good possible letter tends to zero, including the contribution of the exceptional initial data. Apply (6). The normalized exit vector has reading $\sqrt m f_i$. With probability tending to one it gives an orbit Rayleigh quotient exceeding $(1-\eta)m$ at some active site. By taking $\alpha$ arbitrarily close to four and $\eta$ small, uniformly over the indicated times, for each fixed $\epsilon>0$,
$$
          \Pr\{\lambda_{N(t)}\ge(4-\epsilon)\log r/t\}
                              \longrightarrow 1 .                \tag{9}
$$
Uniformity means a bound on the failure probability independent of the chosen $t$ in this range. No simultaneous selection for every real $t$ is needed.

## 5. The fixed-level construction

Use the hypotheses of (2). Again fix $\alpha<4$ near four. At $t_0\le t\le T$ use the disjoint interval clocks of lengths $t-1$ and $1$ in place of the two batches in [the fixed-level proof](WILSON_ORBIT_PATCH.md#2-preparing-the-boundary-and-a-reading). Take the largest $L$ with
$$
                 m=2L^3+6L^2\le(1-\eta_0)\alpha\log r/t
$$
for small fixed $\eta_0>0$. Use $R=r^{4-o(1)}$ placements with disjoint enlarged boxes. In the first interval require the original balanced boundary event, including no visits to $q$. In the second make the original design requests on all the nonboundary path and reference links and exclude every boundary link other than $q$. Allow either zero visits to $q$ or $h=\lceil L^{3/2}\rceil$ visits to each of its four coordinates. Keep the latter choice and the possible $4h$ answers hidden until activation. For each placement the sample list and paths of [§4 there](WILSON_ORBIT_PATCH.md#4-recovering-the-reading-from-a-few-loops) can be chosen deterministically by the same averaging argument under the first interval law. They all lie in their own box.

These preliminary events are independent by the disjoint clocks and the boundary forest. Their probabilities are at least $r^{-\alpha}$ for sufficiently large $t_0$ and $r$. Indeed the first-interval cost is at most $(m-1)(t-1+C\log(t-1))+4(t-1)+o(1)$ by the independent Poisson version of (3) there. The second interval costs at most $4m+o(m)$, using just the zero-visit option at $q$ for the lower probability bound. The prescribed nonboundary counts cost $O(L^{5/2}(\log L)^2)=o(m)$. Absorb the $3+C\log(t+1)$ excess per boundary link into the slack from $\eta_0$. Thus the number of candidates is at least half its mean and larger than $r^{(4-\alpha)/2}$ with probability tending to one. Given success, $p=w/(1+w)$ with $w=(h!)^{-4}$, $K=2^{4h}$, $\nu=4^{-4h}$. These satisfy (4).

For each candidate take $f_i$ from the decoded positive time exits of the first interval. Given a letter on $q$, use the four-trace decoder defined by the actual empirical means, path estimates, reference plaquettes and fixed sample list of that box. This is a predetermined $g_{iw}$ for every possible letter once the common data are given. The needed signs are estimated outside the boundary from independent first-interval Poisson clocks. The joint error bound used in (4) of the fixed-level proof follows from the product of their sign estimates at density $t-1$. The later clock counts specify the same independent sign means as in the path-product proof. Hence the good partial record estimates there hold with conditional probability $1-o(1)$ given preliminary success, uniformly in placement. The bounded one-link density, the central flip and the rounding argument give a possible completion with score at least $1-2\delta-o(1)$ by (11) there. Here $\delta$ can be chosen arbitrarily small before the thresholds are fixed.

The expected number of candidates without this property is $o(1)$ times the expected number of candidates, by withholding just one letter at a time as in §4. Their expected fraction therefore tends to zero. Choosing $2\delta<\eta/2$ in (6) gives a quotient at least $(1-\eta)L^3$ with probability tending to one. Since $L^3=(1-o(1))(1-\eta_0)\alpha\log r/(2t)$, for any fixed $\epsilon>0$ and the corresponding thresholds,
$$
       \Pr\{\lambda_{N(t)}\ge(2-\epsilon)\log r/t\}
                                      \longrightarrow1             \tag{10}
$$
uniformly over this fixed interval. For each $t$ the artificial division into intervals depends only on ring times. Given the full sequence up to $t$ these times furnish no additional information about the field.

## 6. From observation times to a full ordinary history

For the bare interval take $u=(\log b)^{12}$ and $v=b/\log b$. For the fixed interval take $u=t_0$, $v=T$. Put $D=5\log r$ and $a_j=\min(\lambda_j,D)$. In (9) and (10) the respective lower bound $(c-\epsilon)\log r/t$ with $c=4$ or $2$ is below the cap. The expected logarithmic length of the set of failing times in $[u,v]$ is $o(\log(v/u))$, by integration of the uniform probability bounds against $dt/t$. Markov's inequality therefore gives, with probability tending to one,
$$
          \int_u^v a_{N(t)}\,dt
                   \ge(c-2\epsilon)\log r\,\log(v/u).              \tag{11}
$$
This uses just a bound on the actual posterior norm at each time. The choice of one candidate at a particular time need never be made consistently at other times.

Write $E_j/d$ for the waiting time in state $j$. The $E_j$ are independent mean-one exponentials independent of the ordered marked sequence, hence independent of all $a_j$. In the bare case shorten $n$ if necessary to $\min(n,\lceil bd\rceil)$, and in the fixed case to $\lceil Td\rceil$ by monotonicity. In particular $n=O(d(1+\log r))$. For $J=o(d)$, clock time at index $J$ is below $u$ with probability tending to one, by its mean $J/d$. Clock time at index $n$ is at least $v$ with probability tending to one in the bare case. In the fixed case first replace $v$ by $T'<T$ to ensure this, taking $T'$ arbitrarily near $T$ before the limit. These assertions follow from mean $n/d$ and variance $n/d^2$ of that time.

On the indicated event the integral in (11) is at most $\sum_{J\le j<n}a_j E_j/d$. Replacing all $E_j$ there by one changes this last sum by $o(1)$ in probability, since the difference conditional on the ordered marked sequence has mean zero and variance at most $n D^2/d^2=o(1)$. Also
$$
       \sum_{J\le j<n}\log(1+\lambda_j/(3d))
                  \ge (1-o(1))\sum_{J\le j<n}a_j/(3d)
$$
by $D/d\to0$. Take the slack in (11) small. In the bare case $\log(v/u)=\log b-13\log\log b\sim\log\log r$. In the fixed case choose $T'$ sufficiently near $T$. This proves (1) and (2), including the suffix assertion, directly in the original experiment.

### A separation on typical histories

For the ordinary Wilson law at sufficiently large **fixed** $b$, apply the fixed-level proof on a time interval with $t_0>65536b$. Use the [distant prediction estimate (12)](WILSON_ORBIT_PATCH.md#6-a-separation-from-prediction-by-distant-bands) with distance at least $512\log r$. The expected distant operator norm is at most $128r^{-215}$ throughout this interval in the discrete experiment. Its contribution to the sum of logs is $o(1)$ in probability by Markov's inequality. On the same interval the orbit cost grows at least as a positive constant times $\log r$ in probability. For the lower bound one can integrate on any fixed interior subinterval and confine the corresponding discrete indices to the full interval by the same clock comparison.

This separation concerns an interval already covered by the dense measurement estimate. It does not give that estimate earlier. The missing upper bound is now the [distant version of (10)](WILSON_PROBE_PATHS.md#6-what-remains-for-the-mass-estimate), or a sufficient bound on the loss for fixed physical readings. The local mechanism here establishes no lower bound on the mass spectrum.

## 7. Checks and scope

The [exact replay](scripts/check_wilson_typical_orbit.py) and [record](data/wilson_typical_orbit.json) use a common latent sign and conditionally independent local signs. A local sign agrees with the common one with probability $3/4$. Given a local sign $f_i$, the potential letter $w\in\{-1,0,1\}$ has probability $(1+2wf_i/5)/3$. An auxiliary decoder flips the sign independently with probability $1/64$. The true posterior score then has the form $1-\mathbb E[f_i\mid\text{data}]^2-1/16$. The script uses $\eta=3/10$. It checks all 3,840 observation configurations across two system sizes and three activation probabilities, including 39,744 ordered pair comparisons. The normalized score changes in 25,464 of these comparisons. The exact replacement identity, diagonal term, second moment bound and positive success probabilities hold. Additional tests check 33 orthogonal increments, 30 maximum-atom bounds, 48 independent clock ratios and seven clock variance calculations.

For a control against the naive argument, take $M$ independent fair signs and designate the product of all others as the successful value at each site. Conditional on the other signs the chance of success at any given site is $1/2$. Nevertheless all sites succeed together or fail together according to the total product. The replay checks this through 12 signs. That designation looks at all the other letters and does not satisfy the fixed decoder requirement of §3.

The [Lean source](UnifiedTheory/Audit/WilsonTypicalOrbit.lean) and [axiom audit](scripts/CheckWilsonTypicalOrbit.lean) check 17 deductions including the nested variance, averaging by the largest binomial atom, control of ratios, omitted-site bound, second moment, clock error and log lower estimate. The field and random-subset arguments, integral comparisons and limits are proofs for review outside the formalization.

The [earlier distant-band endpoint](WILSON_PAIRED_PROBE_DECAY.md#7-how-much-of-the-bare-path-criterion-this-settles) gives the separation on a growing bare coefficient as well. It uses a different operator.

~~~sh
OPENBLAS_NUM_THREADS=1 VECLIB_MAXIMUM_THREADS=1 python3 -B -W error scripts/check_wilson_typical_orbit.py | diff -u data/wilson_typical_orbit.json -
OPENBLAS_NUM_THREADS=1 VECLIB_MAXIMUM_THREADS=1 python3 -B -W error scripts/check_wilson_typical_orbit.py --lean
~~~
