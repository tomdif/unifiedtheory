# A one-sided return estimate on alternating slabs

26 December 2026 (New York) · Proof for review · [D68–D74](../yang_mills_mass_gap/circle/plaquette_gap_20261211/physical/thermo/pins.md) · [Block projection method](WILSON_BUFFER_GAP.md) · [Pressure](WILSON_PROJECTED_PRESSURE_DENSITY.md) · [Selected fields](WILSON_LOCAL_TO_SELECTED.md)

## 1. Main estimate

The two observation bands in D68 are sampled from the periodic fine Wilson law with time period $2q$ in physical units. The bound below uses only **one** of the two bands in its tests. It requires no candidate effective action. The posterior comparison D68 is a substantive assumption when applying the result to the continuum. It is not needed for the finite information inequality.

Here is the finite setting. Use a periodic chain of $2d$ blocks with arbitrary internal spaces. Conditional on all even blocks, the odd blocks are independent and each depends only on its two neighbors. Assume the same with the parities interchanged. At block $0$ observe a list $X$ of conditionally independent outputs given that block. For link $e$ let $k_{e,s}$ be the conditional density of its output at $s$ against probability reference $ds$. Assume $0<k_{e,s}\le H_e$. Observe $Y$ by any independent channel from block $d$. All auxiliary variables needed to make these statements true may be included in the blocks. In particular the outputs in $X$ need not have independent predictors.

Choose a deterministic order of $X$ or average over an independent random one. Let $A$ denote the preceding outputs when reaching $e$, including the data specifying the order. Use the actual posterior $\mu_A$ on the blocks given just $A$. It has the same locality because the likelihood multiplies the density only in block $0$. Put
$$
 r_e(s)=\mu_A k_{e,s},\qquad F_{e,s}=\frac{k_{e,s}-r_e(s)}{\sqrt{r_e(s)}},
 \qquad R_A=P_E P_O P_E,
$$
where $P_E,P_O$ are conditional expectations onto all even and all odd blocks in that posterior. These orthogonal projections exactly integrate **the other parity**. In $L^2(\mu_A)$ we have $0\le R_A\le1$. Define a finite positive measure on $[0,1]$ by
$$
 \int p(x)\,d\omega(x)
  =\frac1{|X|}\sum_e\mathbb E_A
          \int \langle F_{e,s},p(R_A)F_{e,s}\rangle_{\mu_A}\,ds.   \tag{1}
$$
Only one return at a time enters the moments. All moments are taken before any infinite-volume limit. In particular each monomial is evaluated by starting at equilibrium in the posterior, alternating the two updates and measuring the same function at both ends. Its normalization does not incur an inverse minimum probability penalty, since
$$
 \int d\omega=\frac1{|X|}\sum_e\mathbb E_A
            \left[\int\frac{\mu_A(k_{e,s}^2)}{r_e(s)}ds-1\right]
           \le |X|^{-1}\sum_e (H_e-1).                            \tag{2}
$$

For $0\le m\le\lfloor d/2\rfloor$ let
$$
      L_m(\omega)=\inf_{\deg p\le m,\ p(1)=1}
                              \int |p(x)|^2d\omega(x).
$$
Then
$$
 \boxed{\displaystyle
              I(X;Y)\le |X|\,L_m(\omega).}                         \tag{3}
$$
This is a Christoffel function at the endpoint. There is no conditioning on $Y$ in (1), no spatial sum of squared remote covariances, and no bound on the slowest relaxation mode is assumed. The test uses at most $2m$-th moments. The weaker bound with any proposed polynomial can be easier to certify. One can even optimize separately for each $e,A,s$ before integrating when the polynomials are measurable.

## 2. Proof

For a fixed posterior and a function $F$ of block zero, applying alternate projections to $F$ gives a function of a single parity at each stage, supported within one more block in circular distance per stage. If an update integrates the parity containing block $d$, it preserves the pairing with every function of that block as long as the current support omits block $d$. Indeed, given the other parity the two functions are then conditionally independent. An update retaining the parity of block $d$ preserves the pairing by the defining property of conditional expectation. Starting from $F=P_EF$ there are at most $2j$ effective updates in $R_A^j F$. At every stage before the last one the support radius is at most $2j-1$. Therefore
$$
 \mathbb E_{\mu_A}[F\mid Y]
      =\mathbb E_{\mu_A}[R_A^j F\mid Y] \qquad(2j\le d).             \tag{4}
$$
Conditioning on the independent output randomness does not change this argument. The equality case $2j=d$ is allowed. The last update can propagate to block $d$.

For $F=F_{e,s}$ and any admissible polynomial, (4) and $L^2$ contraction give
$$
 \begin{aligned}
 I(X_e;Y\mid A)
   &\le\mathbb E_A\int\|\mathbb E_{\mu_A}[F_{e,s}\mid Y]\|_2^2\,ds\\
   &\le\mathbb E_A\int\|p(R_A)F_{e,s}\|_2^2\,ds .
 \end{aligned}                                                      \tag{5}
$$
For the first inequality use $\log u\le u-1$ on the conditional density of $X_e$ given $Y$ relative to $r_e(s)ds$. Now sum by the chain rule and take the infimum, proving (3).

If $H_{ij}=\int x^{i+j}d\omega(x)$ for $0\le i,j\le m$ and $\mathbf1$ denotes the vector of ones, the test is the minimum of $a^\top H a$ subject to $\mathbf1^\top a=1$. When $H$ is invertible the answer is $1/(\mathbf1^\top H^{-1}\mathbf1)$, by Cauchy–Schwarz. In the singular case the minimum is zero if there is a null vector whose coefficients sum to a nonzero number. Otherwise minimize on the orthogonal complement of the kernel, using the inverse there. Upper bounds from explicit polynomials need no matrix inversion. The constraints on degree and normalization must hold independently of any numerical conditioning.

## 3. A threshold with a small exceptional part

For $0<c<1$, the explicit degree $m$ test
$$
        p(x)=\frac{T_m(2x/c^2-1)}{T_m(2/c^2-1)}
$$
uses the Chebyshev polynomial $T_m$. On $[0,c^2]$ its modulus is bounded by $\operatorname{sech}(2m\,\operatorname{arcosh}(1/c))$ since $2/c^2-1=\cosh(2\,\operatorname{arcosh}(1/c))$. On $[c^2,1]$ the modulus is at most one by monotonicity above one. In particular
$$
  \frac{I(X;Y)}{|X|}
      \le \omega((c^2,1])
               +4 e^{-4m\,\operatorname{arcosh}(1/c)}\omega([0,1]). \tag{6}
$$
A bound by $c$ on the mean-zero correlation between the two full parities for every posterior suffices to kill the first term, since $R_A$ there is the square of the singular correlation operator on the even space. The actual first term counts only the overlap of the one-link tests with the slow spectral subspaces, averaged in the equilibrium laws. Alternatively, finitely many exceptional eigenvalues below one can be removed exactly by polynomial zeros. For instance multiplying the degree $m-l$ test by $\prod_{i=1}^l(x-z_i)/(1-z_i)$ costs at most $\prod_i(1-z_i)^{-2}$ in the squared estimate on the rest of the interval. This is affordable if $l=o(d)$ and $\sum_i|\log(1-z_i)|=o(d)$. Neither this nor (6) discards a nonnegligible atom exactly at one.

## 4. Wilson realization at the fine cutoff

Use the assumptions of [D68](../yang_mills_mass_gap/circle/plaquette_gap_20261211/physical/thermo/pins.md#1-inputs-and-observations), including coefficient matching with the reference, the collar estimates and the forward read cones. At physical time period $2q$ its two sampled records have starting points at distance at most one from times $0,q$. Their draws use two independent conditional channels from disjoint fine strips of radius at most two for all sufficiently large $q$. The two strips are used for **localization of the observations**, with no conditional sampling assumption on a pinned cylinder. As in D71, include the local tags and earlier draws generating the predictions in block zero, up to but excluding the last independent link noises in $X$. No density assumption on the distribution of the predictions is used.

For fixed integer $\ell\ge1$ group the time coordinates of the fine lattice into a ring of $2d$ blocks, with
$$
                    d=q/\ell+O(1).
$$
One construction takes equal central blocks of width $8$ physical units at $0,q$. Divide each remaining interval of length $q-8$ into $\lfloor(q-8)/\ell\rfloor$ blocks of width $\ell$, adding the leftover to the first one. This gives $d=1+\lfloor(q-8)/\ell\rfloor$ for large integer $q$. Assign links by starting time. Every fine plaquette meets at most two consecutive blocks since the range in ticks is one. The augmented observations are internal to their respective blocks. Thus (1)–(6) apply to this precise fine probability law. Each conditional is a resampling of all variables of a time block given its immediate neighbors, with the local likelihood from $A$ retained at zero. No assertion about locality of a marginal coarse action is necessary.

For the $SU(2)$ channel in D71, $a\ge0$, one may take
$$
             H_e=\frac{3\pi^3\sqrt e}{8}(1+a)^{3/2}.                \tag{7}
$$
Indeed in the polar angle $\theta$ about the prediction, Haar has density $(2/\pi)\sin^2\theta$. On $0\le\theta\le1/\sqrt{1+a}$ one has $\sin\theta\ge 2\theta/\pi$ and $a(1-\cos\theta)\le1/2$. Integrating the lower bound on this cap proves (7). In (7) the exponential constant is Euler's number. As $a$ grows at most polylogarithmically and $|X|/P^3=q^{4+o(1)}$, both prefactors in (3) per unit spatial volume and (2) have log growth $o(q)$.

## 5. Passage to the selected theory

Let $\overline L(q)$ be the ordered upper limit of $L_{\lfloor d/2\rfloor}(\omega)$ at fixed $q$, and let $\overline\omega_{>c^2}(q)$ be that of $\omega((c^2,1])$, taking the mesh limit before the spatial one. No minimization or spectral projection here is interchanged with these limits. For any sequence of integer $q\to\infty$, either of the following suffices for the corresponding gap $m_*>0$, under the D68 and reconstruction hypotheses.
* $\liminf -(2q)^{-1}\log\overline L(q)\ge m_*$.
* For some $0<c<1$, $\liminf -(2q)^{-1}\log\overline\omega_{>c^2}(q)\ge m_*$ and $\operatorname{arcosh}(1/c)\ge \ell m_*$.

Indeed D68 gives $P^{-3}Y(2q)\le P^{-3}I(X;Y)+e^{-Aq}$ for any fixed $A>0$ eventually. Equations (3) and (6), with $4\lfloor d/2\rfloor/(2q)\to 1/\ell$, give the desired exponent. At each fine cutoff $0\le B_{\mathcal V}(2q)\le2Y(2q)$ by retaining the vacuum in the projected denominator and dropping the projection in the numerator. Now use [the density test](WILSON_PROJECTED_PRESSURE_DENSITY.md#1-thresholds) and [the local-to-selected theorem](WILSON_LOCAL_TO_SELECTED.md#1-statement) with all their assumptions. The actual D68 input and the spectral estimate on the one-sided Wilson posteriors are distinct issues. No uniform version of the latter is proved here.

