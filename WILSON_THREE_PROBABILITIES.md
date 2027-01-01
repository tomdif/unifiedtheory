# Three joint probabilities in one open box

27 December 2026 (New York) · Proof for review · [Local reconstruction](WILSON_LOCAL_TO_SELECTED.md) · [Phase and contour argument](WILSON_SELECTED_HOLE.md) · [Four-cube hypotheses](WILSON_THERMAL_HOLE.md) · [Five probabilities and missing delays](WILSON_SPARSE_DELAY_RIGIDITY.md)

## 1. Statement

Use the ordinary periodic $SU(2)$ Wilson four-cubes, the same ordered extraction and the hypotheses on reconstruction, generic convergence, read cones, separated bounds and M20 in the three links above. Fix **any** open physical rectangular box $B$ with compact closure strictly in positive Euclidean time. It may have arbitrarily small fixed width in all four directions. Choose one fixed integer $t\ge0$. Interior choices may be rounded to fine sites. Let $A$ be an event determined by links inside $B$, with both ends inside. For $j=0,1,2$ let
$$
      p_j(A)=\Pr\{\,\Theta A\ \text{and}\ \tau_{t+j}A\,\}.
$$
These are the ordinary joint probabilities of the event reflected in the site time plane and the event translated forward by $t+j$ physical units. They may be evaluated on the same periodic four-cube. Use the same event for all three numbers.

If for some $0<q<1$
$$
  \boxed{\displaystyle
    \limsup_{P\to\infty}\limsup_{D\to\infty}
      \ \sup_A\Big\{p_1(A)-p_2(A)-q[p_0(A)-p_1(A)]\Big\}=0,}        \tag{1}
$$
then the selected Wightman theory has mass gap at least $-\log q$ in physical units above its vacuum. The empty event shows the sup is always nonnegative. There is no requirement to divide by a probability or by a difference tending to zero. Additive errors vanishing in the displayed limits are permitted. No hypothesis on arbitrary pairs of different events is needed. Events are allowed to change at every cutoff.

Equivalently the intended sign is $q p_0-(1+q)p_1+p_2\ge0$ up to a vanishing error. It measures contraction of the **first difference** of the reflected probabilities. This removes every stationary contribution, including a possible phase mixture. There is no separately assumed reconstruction of an exact time-zero algebra or equivalence to a continuum transfer operator on a sharp cut. We do not establish the inequality for the Wilson laws. A test of finitely many loops would not suffice.

## 2. Why events suffice

For real functions $F$ write $C_F(j)=\mathbb E[(\Theta F)\tau_{t+j}F]$. Choose an open box $B_0$ with closure in $B$, leaving a smaller open region unused. Let $F$ be any real fine reading in $B_0$ with $|F|\le1$. Choose a link in the unused region and make a uniform $U$ on $[0,1]$ from its value, using for example the cumulative distribution of a real quaternion coordinate under Haar. Use the event
$$
                    A=\{U\le(1+F)/2\}.
$$
For each of the three pairings the two corresponding randomizing links are independently Haar conditional on the two readings. In fact one can average over a site gauge rotation at a private endpoint of each link, with these two rotations independent. They leave all the reading variables fixed and multiply the chosen links independently by Haar, on the left or the right as needed. Site reflection can reverse an orientation without altering this conclusion. The unused region and strict time separation guarantee such endpoints at every sufficiently fine mesh and large enough $P$.

Consequently
$$
                   p_j(A)=(1+2\mathbb E F+C_F(j))/4 .
$$
Translation and reflection invariance, and the coefficient sum zero, show that (1) bounds
$$
                  (1+q)C_F(1)-C_F(2)-q C_F(0)                       \tag{2}
$$
by four times its event defect. This applies also to uniformly bounded readings after scaling. The three reflected forms are real symmetric on real readings by reflection and translation invariance. For complex readings with conjugate reflection, the diagonal is the sum for the real and imaginary parts. The encoding does not add external randomness to the Wilson law.

## 3. Passing the sign to all local primary words

Let $A_l$ be any fixed finite list of primary point words with distinct, strictly ordered times within each word, all points in an open box $B_1$ compactly inside $B_0$. We claim for their complex linear combinations $V$ that
$$
 \boxed{\displaystyle
    q S((\Theta V)\tau_t V)
     -(1+q) S((\Theta V)\tau_{t+1} V)
      + S((\Theta V)\tau_{t+2} V)\ge0.}                            \tag{3}
$$
Here $S$ is the unselected limiting hierarchy and the forms are expanded sesquilinearly. We use only the generic placement convergence. In particular we cannot assume convergence of the reflected diagonal at points with tied spatial coordinates.

For a positive integer $M$ take $M$ slightly displaced lists indexed by $a=1,\ldots,M$ on a sufficiently fine **fixed** level $h$. Approximate each occurrence of each point by its own placement. Arrange that the spatial projections in each coordinate are distinct over all occurrences, by changing the rounded positions by at most $O_{M,V}(1/D_h)$. The time order is preserved. For the primary approximations of [M20](../yang_mills_mass_gap/circle/plaquette_gap_20261211/physical/transfer/products.md#1-approximation-statement), condition the level-$h$ products on the original fine field and form the corresponding linear combination $V_{a,h}$. These are bounded fine functions with bounds depending on $h$ and the fixed words. Their read radii tend to zero in physical units as $h$ increases by the read-cone input. Thus they fit inside $B_0$. In each pairing of interest the left and right cones are disjoint, so the two conditional averages multiply to the conditional expectation of the product. This uses the aligned integer translations and reflection property of [the approximation argument](WILSON_LOCAL_TO_SELECTED.md#3-recovering-the-unbounded-primaries).

Apply (2) after scaling to $M^{-1}\sum_a V_{a,h}$, taking the ordered limits at fixed $h,M$. By M20 each term can be replaced by the corresponding true primary pairing with error tending to zero as $h\to\infty$ at fixed $M$. For $a\ne b$ the pairings have no spatial ties, and all time projections are distinct by the strict time separation. Thus the generic convergence hypotheses apply to every term, and continuity in the separated continuum variables gives the entries in (3) as $h\to\infty$. For the $M$ diagonal terms use only the uniform bounds for separated primary products in [the four-cube proof](WILSON_THERMAL_HOLE.md). The separation lower bounds within each word and across the reflection plane are uniform for sufficiently large $h$, independent of $M$. No separation between two copies on the same side is required because the test is a sum, not a product of copies. The total absolute diagonal cost is at most $C_V/M$. The generic off-diagonal weight is $1-1/M$. Letting $M\to\infty$ proves (3). A constant summand has zero mixed contribution to the difference by translation invariance.

## 4. Arbitrarily short intervals of time translations

For a single such word $A$ let $\mu_A$ be its unselected OS energy measure. There is a $\delta>0$ such that all $\tau_u A$ for $0<u<\delta$ are still inside $B_1$. Apply (3) to their finite linear combinations. In the spectral representation this gives
$$
 \int_0^\infty e^{-tE}(1-e^{-E})(q-e^{-E})
                     \left|\sum_l c_l e^{-u_l E}\right|^2
                                          d\mu_A(E)\ge0 .           \tag{4}
$$
The span of those exponentials is dense in $L^2(\mu_A)$. Indeed an orthogonal vector gives a finite complex measure whose Laplace transform is holomorphic for positive real part and vanishes on that interval. By uniqueness and Fourier uniqueness on a positive vertical line, the measure vanishes. The multiplier in (4) is bounded, and strictly negative precisely on $0<E<-\log q$. Hence
$$
                      \mu_A((0,-\log q))=0                         \tag{5}
$$
for every word inside $B_1$. The use of small nonintegral translations is only in the continuum after (3). The three **relative delays** in the measured inequality are the same integers for every test.

As in [the phase argument](WILSON_SELECTED_HOLE.md#2-from-the-mixture-to-every-character), for each of these words the diagonal Laplace measures in the phases integrate to the unselected measure and depend weakly continuously on the phase after pushing to $e^{-E}\in[0,1]$. This follows by the continuous evaluations at all integer delays and polynomial approximation. Nonnegative continuous tests supported in the open hole have zero phase average and hence vanish at every phase by full support. Thus the corresponding spectral projection kills every word in $B_1$ in the selected OS space. By Cauchy–Schwarz it kills all mixed pairings of such words there.

## 5. Why one spatial box is enough

We explain the continuation in space as well as in time. This is the extra step relative to [the argument for unrestricted words](WILSON_SELECTED_HOLE.md#3-identifying-the-real-time-spectral-test). Use its assumptions on the selected Wightman fields, label representatives, spectrum, cyclicity and tempered boundary. In a selected $r$-point function take the $r-1$ consecutive spacetime differences as variables, dropping the common translation. Let $\widehat W$ be the Fourier distribution in these differences with synthesis $\exp(i\sum_j(t_j E_j+\mathbf x_j\cdot\mathbf k_j))$, where $(t_j,\mathbf x_j)$ now denote **gaps**. Then
$$
                    \operatorname{supp}\widehat W\ \subset\
                        \prod_{j=1}^{r-1}\{E_j\ge|\mathbf k_j|\}.
$$
For each gap translate all the later arguments by a common real spacetime vector. Against product smearings this inserts the corresponding translation unitary between two word vectors, by covariance and the adjoint identity. A Schwartz filter supported in frequency off the cone kills the pairing. Translation of a joint Schwartz test has at most polynomial seminorm growth, so tensor density passes this assertion to all tests. The sign of the spatial Fourier convention has no effect on the cone.

At positive imaginary time gaps $h_j>0$ use the Fourier representation with damping $\exp(-\sum h_j E_j)$. On real spatial positions it agrees with the selected contour by the tempered-boundary uniqueness proof in §3 of the preceding link. To see the extra regularity here, multiply the synthesis and damping by smooth cutoffs equal to one on each cone and zero for $\sqrt{1+|\mathbf k_j|^2}-E_j\ge 2$, taking them identically one when this difference is at most one. The resulting test is Schwartz in all the frequencies and locally holomorphic for
$$
                  |\Im\mathbf x_j|<\Im t_j\qquad(1\le j<r).
$$
All derivatives are controlled by polynomials times decaying exponentials on compact subsets of this tube. Smearing in the real spatial variables recovers the preceding time-only formula by the cone support. Hence equality also holds pointwise at the interior time heights by continuity.

Fix a cut between the two nonempty parts of the word and a smooth energy filter $\psi$ compactly supported in $(0,-\log q)$. Insert $\psi(E_j)$ at that gap. The resulting holomorphic function vanishes at the purely imaginary time configurations obtained by placing a reflected ordered word from $B_1$ on the left and another ordered word from $B_1$ on the right, at real spatial positions in the corresponding box. In fact changing the real part of this gap acts by the selected OS unitary on the two vectors, by holomorphic uniqueness from the imaginary increments as in [§4 of the contour proof](WILSON_SELECTED_HOLE.md#4-cutting-one-gap-and-taking-the-boundary). Integrating the real increment against the inverse filter gives zero by (5) and the phase argument. The left word uses the reflected adjoint labels, which range over the required representatives. The Fourier formula gives exactly this integral by Schwartz decay of the filter.

For every finite word length and cut, these placements contain a nonempty open set of the real spatial gaps and imaginary time gaps. Indeed the two ordered position lists vary independently over open sets, and taking all consecutive differences is a surjective real linear map. The obtained real section is of full real dimension in the complex gap variables. Successive one-variable uniqueness in small product neighborhoods and connectedness give zero throughout the tube. Taking the tempered boundary as in the contour proof yields $\psi(E_j)\widehat W=0$ for every cut and every list of labels. Therefore $\psi(H)$ vanishes between all smeared word vectors. Pairings with the vacuum alone vanish since $\psi(0)=0$. The cyclic span is dense, so the selected Wightman theory has no energy in $(0,-\log q)$. The forward cone and uniqueness of the translation-invariant vacuum remove any other zero-energy vectors. Lorentz covariance gives the corresponding mass bound.

## 6. Interpretation

The small region in this test does not bound the complexity of the event. Even in an arbitrarily narrow interval the translated exponentials in (4) are dense, and their approximation coefficients need not be bounded uniformly. This is why a small positive limiting defect in (1), or verification only on a low-order set of events, cannot be used in the proof. A uniform event estimate with a vanishing **absolute** defect would suffice. All three probabilities concern a single ordinarily tuned ensemble on the actual cubes.

