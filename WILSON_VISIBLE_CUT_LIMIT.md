# One visible cut window gives both a thermal and a full spectral test

27 December 2026 (New York) · Proof for review · [Limit of cut laws](WILSON_MUTUAL_CUT_LAWS.md) · [The time window](WILSON_TEMPORAL_HEAT_SWEEP.md) · [Rates](WILSON_WEIGHTED_WINDOW_CUTS.md)

## 1. Two consequences of a single input

Keep the assumptions of the cut law theorem, at the bare coefficients of the original cubes. For every sufficiently large $P$ choose the same $n=2\lfloor P/(2\ell)\rfloor$ cuts as in the time-window proof, $\ell>2t_0$, with $n>2k+2$ and $k\ge2$ fixed. Put $s=P/n$, $c=\cos(\pi/(k+1))$. Write
$$
       \sigma =
      \begin{cases}
       \operatorname{arcosh}(1/(2(1-\lambda))),& k=2,\\[2mm]
       \operatorname{arcosh}\sqrt{c/(1-\lambda)},& k>2 ,
      \end{cases}\qquad
                 1-c<\lambda<1 .
$$

Take **any** extraction at fixed $P$ as in the cut law proof. In its notation the surviving spectrum consists of the finite limits $e_i$ of $E_{D,i}=-D\log q_{D,i}$ for positive eigenvalues $q_{D,i}$ in Perron units. The single-cut space $(\Omega,\nu)$ carries the orthonormal real coordinates $g_i$. Put
$$
        K(x,y)=\sum_i e^{-s e_i}g_i(x)g_i(y),\qquad
        d\mu_n= \frac{\prod_{j=0}^{n-1}K(x_j,x_{j+1})}
                     {\sum_i e^{-P e_i}}\prod_{j=0}^{n-1}d\nu(x_j).
                                                                    \tag{1}
$$
Use cyclic indices. This is a probability, $K>0$ almost everywhere, and the one-cut law is $\nu$. These properties follow from the cut law proof. The coordinates need not span all of $L^2(\nu)$. The operator is zero on their orthogonal complement.

Assume that for every such extraction, at **one position** of the window in this visible law, on every bounded continuous function $f$ of finitely many coordinate entries at the $k+2$ consecutive cuts, one has
$$
     \left\|\sum_{j=1}^k w_j Q_j f\right\|_{L^2(\mu_n)}^2
         \ \ge\ \lambda\sum_{j=1}^k w_j^2
                                      \|Q_j f\|_{L^2(\mu_n)}^2,     \tag{2}
$$
where $w_j=\sin(\pi j/(k+1))$ and $Q_j$ is identity minus conditional expectation integrating cut $j$ as in the time-window proof. The same $\lambda$ must work at all large $P$. This is a weaker input than the family of all changing tests with a uniform error in that proof. It suffices to prove its inequality with an error tending to zero at fixed $P$ on the **finite-mesh counterparts** of these bounded continuous tests at just that position. No uniformity in the functions or their number of coordinates is required. See §2.

Two conclusions hold.

* In the original thermal measurements on four-cubes the threshold for bounded local signals is at least $\sigma/\ell$, hence the same is true for the selected Wightman gap under [the passage assumptions](WILSON_LOCAL_TO_SELECTED.md).
* At each sufficiently large fixed spatial period, including all transfer sectors,
  $$
       \boxed{\displaystyle
       \liminf_{D\to\infty}D\log\frac{\lambda_0(T_D)}{\lambda_1(T_D)}
                                   \ge \frac{\sigma}{P/n}.}         \tag{3}
  $$
  Here $\lambda_1$ is the second eigenvalue with multiplicity. A vanishing second eigenvalue has infinite log gap.

A positive lower bound on the full finite-box excitation gap alone would not control the differences between occupied thermal levels in the first conclusion. The two arguments will be separate. Equation (2) has not been proved for the Wilson limit laws.

## 2. The product coupling and conditional resampling

For each surviving index, regard $f_{D,i}$ of the cut law proof as a function on the original thermal one-cut space. The joint laws of their countable lists converge weakly on a product of compact intervals after enlarging each fixed interval for finitely many early meshes. This uses (2) there and convergence of the finite-dimensional marginals. Couple a thermal fine cut $x$ and a limit cut $y$ so that
$$
                     f_{D,i}(x)-g_i(y)\longrightarrow0
                          \quad\text{in probability}
$$
for every such fixed index. For instance partition the coordinate space into finitely many sets of small diameter in the product metric with boundaries of limit measure zero, match the masses on each piece and send the diameter to zero slowly. Then lift each coordinate-list draw to a fine cut by regular conditional probabilities. Denote the coupling by $\alpha_D$. Use independent copies of it at distinct positions.

For each edge the finite kernel $K_{D,l}(x,x')$ relative to the thermal reference, with $l/D\to s$, converges to $K(y,y')$ in $L^2(\alpha_D\otimes\alpha_D)$. For a finite list this follows by boundedness and the coupling. The remaining terms are small in $L^2$ by the trace tails in the cut law proof. Consequently the cycle densities $W_D(x)$ and $W(y)$ of the two laws against the independent references converge to one another in $L^1(\alpha_D^{\otimes n})$. Indeed telescope the product. The integral of a cycle of absolute kernel entries is bounded by the product of their Hilbert–Schmidt norms, by Cauchy–Schwarz or the trace inequality. All the norms stay bounded at fixed $P$ and $n$. The scalar normalizers also converge.

Consider both laws on the product of the coupled variables with exactly these densities. Resampling a pair $(x_i,y_i)$ under the first law, for a function of the fine list only, acts precisely by the finite update, and likewise for the second and the limiting list. This follows from independence of the site couplings before tilting. The conditional means of uniformly bounded functions which approach one another in mean under the two lifted laws also approach one another in mean and in squared mean. In detail, for densities $p,q$ against a product reference, integrating out coordinate $i$, the marginal-$p$ average of the $L^1$ difference between the two conditional densities is at most $2\|p-q\|_1$. Multiply by the marginal density of $p$, insert the joint density of $q$ and use contraction of the marginal norm. Choose arbitrary conditionals where needed at zero. Add the conditional mean error for changing the function, bounded in expectation by the original mean error. Uniform boundedness also permits switching measures in these estimates.

This proves convergence of both sides of (2) for bounded continuous tests of finitely many coordinates, since the functions converge in probability in the product coupling and the limiting density has a fixed integrable law. It also covers any fixed finite number of conditional resamplings. The limiting inequality extends to all $L^2$ functions of the $k+2$ cuts by density and boundedness of the projections.

## 3. The true four-cube readings

The lifted inequality on (1) is at every position by cyclic invariance. The remaining cuts can again be included in $f$ by the conditional independence proof of §2 in the time-window argument. The full-support property of (1) relative to the product implies that the only functions invariant under every single-cut update are constants. For indicators of level sets this follows by transferring equality with functions of the complementary list to the product. Under the product all the integrations commute, and removing every variable leaves a constant. Apply to a countable set of levels.

At fixed $P$ the ordinary sum $H=\sum Q_i$ on (1) therefore satisfies $H^2\ge\Gamma H$ with $\Gamma=(\lambda-1+c)/c$ and kernel exactly the constants. The same sine overlap computation proves this operator inequality. Consequently $H$ has an inverse of norm at most $1/\Gamma$ on centered tests. The estimate (6) in [weighted inversion](WILSON_WEIGHTED_WINDOW_CUTS.md#3-inversion) applies with arbitrary fixed $\gamma<\sigma$, directly without mesh errors. Its geometry constant for fixed support sizes is independent of $P$ once the cycle is long enough relative to the separation. At $k=2$ use §4 of that proof.

It remains to justify this use of the visible law for **arbitrary** fine tests. At a fixed large delay project the two bounded local marks to the cuts they touch or are bracketed by, as in [§5 of the time-window argument](WILSON_TEMPORAL_HEAT_SWEEP.md#5-returning-to-ordinary-local-readings). Their conditional means $f_D(x_S),g_D(x_T)$ have disjoint cut supports and are still bounded. Under the product coupling replace $W_D(x)$ by $W(y)$ in their pairing, at a cost tending to zero by §2. Given the $y$ list in this second law, the $x$'s are sampled independently at each position. Thus the pairing is now exactly the pairing of **two bounded functions of disjoint visible lists**. These functions may vary with $D$. Their means differ from their original means by $o(1)$ by the same comparison. Center and apply the uniform weighted estimate in (1). This proves the thermal conclusion by the time difference and spectral argument there. If the conclusion failed in ordered upper limits, take at each offending $P$ an extraction realizing the inner upper bound and apply this argument.

## 4. The full ordered excitation list

The conditional on the $k$ internal positions of (2), given their bounding cuts $x,z$, is the bridge with kernel product divided by $K^{k+1}(x,z)$. Its law does not depend on the remaining arc. For almost every $(x,z)$ in the product reference, (2) holds in this conditional law for all internal $L^2$ functions. Test the integrated inequality on products of an indicator in $(x,z)$ and a function from a countable dense algebra on the internal list, then use density. Such an algebra is given by rational simple functions on a countable generating family, valid for every conditional probability. The bounding-pair law is equivalent to $\nu\otimes\nu$ since every edge is positive almost everywhere and the ring law is equivalent to the product.

Hence the same inequality holds with no error on **any** cyclic list of length $M>2k+2$ built from $K$, normalized by $\operatorname{Tr}K^M$. This uses only the limiting operator at the fixed $P$. These auxiliary cycles are not asserted to be sampled by another history, nor to have independently tuned coefficients. Their kernels are positive almost everywhere. The same reasoning yields (6) of weighted inversion, with constants independent of $M$, for two bounded single-cut readings at separation $L$ as soon as the cycle is long enough.

The top eigenvalue $1$ is simple. For a real eigenvector at one, taking the absolute value cannot raise its quadratic form above the norm squared. Strict kernel positivity rules out positive and negative parts of nonzero measure simultaneously. The eigenvector can be taken strictly positive almost everywhere by its integral equation, and no orthogonal eigenvector of the same eigenvalue can have this property. Denote it by $g_0$. If a finite-energy second vector $g_1$ survives, choose the bounded multiplication observable $A=\operatorname{sgn}(g_0 g_1)$, so $\langle g_0,A g_1\rangle\ne0$. The covariance at separation $L$ on the auxiliary cycle tends as $M\to\infty$ to
$$
           \sum_{i\ne0}e^{-sLe_i}|\langle g_i,A g_0\rangle|^2.
$$
Indeed $K^{M-L}\to |g_0\rangle\langle g_0|$ in trace norm at fixed $L$, by summability and simplicity. Subtract the squared one-cut mean. The limiting expression is at most $C_\gamma e^{-\gamma L}$ by the weighted estimate. Retain the term for $g_1$, send $L\to\infty$ and then $\gamma\uparrow\sigma$. This proves $s e_1\ge\sigma$. The argument covers each extraction with finite limiting second energy, proving (3).

## 5. Scope

There is one position of the visible test in this formulation, with ordinary continuous functions of finitely many coordinates. The number of those coordinates is unrestricted. In particular bounding only the low-energy observables in a fixed preselected trial family would not establish (2). The spatial side still varies and the same numerical margin must persist. A test on fixed coordinates of the extraction is sufficient because the other fine variables can be discarded in **separated** pairings by the product coupling, not because their pointwise values are recovered.

