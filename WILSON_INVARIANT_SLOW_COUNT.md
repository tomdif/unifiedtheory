# Counting slow Wilson readings in one symmetry class

30 December 2026 (New York) · Conditional theorem for review · [Progress](WILSON_MASS_GAP_PROGRESS.md) · [Product estimates](WILSON_INVARIANT_PRODUCT_FRAME.md) · [Earlier compressed inequality](WILSON_NETWORK_COMPRESSION.md#4-a-test-using-a-single-compressed-physical-resolvent) · [Interior alternative](WILSON_LOG_TIME_MEMORY.md)

## 1. Replacing a uniform estimate by a dimension bound

Use ordinary fine Wilson four-cubes, with the trace or divisibility hypothesis of [the product estimates](WILSON_INVARIANT_PRODUCT_FRAME.md#1-three-estimates-needed-for-counting). Use the unit translation grid of size $V=P^4$. Let $\Pi$ average over these translations and **all signed permutations of the four axes**, inverting links on orientation reversal. Section 5 allows all fine translations. Keep the rotation, primary sampling and selected-field hypotheses of the [difference test](WILSON_DIFFERENCE_FRAME.md#3-these-differences-still-test-the-whole-positive-edge) on this same family.

Use the subspace $\mathcal H$ of gauge-invariant readings neutral under all center seams with $\Pi f=f$. Put $L=d^2\sum_i Q_i$, $J=(1+L)^{-1}$. One may take $P_S=I$ throughout. To remove a network first, let $P_S$ be conditional averaging over a deterministic link set for which
$$
     \sup_{\|h\|_\infty\le1,\ \langle h,Lh\rangle\le1}
                 \|(1-P_S)h\|\longrightarrow0                      \tag{1}
$$
as $d\to\infty$ for fixed $P$. The [network theorem](WILSON_NETWORK_COMPRESSION.md#1-the-error-at-the-physical-scale) supplies this under its separation and scale assumptions. No symmetry of $S$ is needed. Conditional averaging commutes with gauge changes and center seams since they preserve the law and the exterior sigma field. Translations and signed permutations preserve the neutral gauge-invariant subspace. On $\mathcal H$ define
$$
          K=\Pi P_S J P_S\Pi\big|_{\mathcal H},\qquad
          R_s={\bf1}_{(s,1]}(K),\qquad 0<s<1 .
$$
For a bounded operator $T$ on $\mathcal H$ and integer $n\ge0$ put
$$
   w_n(T)=\inf_{\operatorname{rank}A\le n}
      \ \sup_{\substack{f\in\mathcal H,\ f\ {\rm real}\\ |f|\le1}}
                         \|(1-A)T f\| ,
$$
using orthogonal projections $A$ in the real space. This measures how well outputs on bounded inputs fit into a common subspace.

Fix any even $k\ge4$. A sufficient **unproved** input is
$$
    \boxed{\displaystyle
      \overline{\lim}_{P,d}\ w_{n(P,d)}(R_s)=0,\qquad
      \overline{\lim}_{P,d}\ \frac{n(P,d)}{P^{4(k-1)}}=0 .}          \tag{2}
$$
The mesh limit comes first. For example one may bound the rank of $R_s$ in this one sector. The identity case needs no scale assumption from (1). Under (2) the proposed conclusion is
$$
       \boxed{\displaystyle
                  m_{\rm selected}\ge\sqrt{\frac{2(s^{-1}-1)}{3k}}.} \tag{3}
$$
Thus **any fixed polynomial** bound on the required dimension at one fixed threshold would suffice, choosing $k$ large enough. The probes themselves need not be translation invariant. We impose no bound on how close to one the permitted eigenvalues lie.

At each finite mesh the spectral rank for $s>0$ is finite for sufficiently large $d$. Indeed in $e^{-tL}$ the terms with every link refreshed give a compact operator. Each finite update word of this kind gives a bounded density against product Haar by multiplying the bounded conditional densities and integrating intermediate draws. The target has density bounded below at fixed mesh. Each such word is Hilbert–Schmidt, and the Poisson mixture of such words is a norm limit of finite sums. The rest has norm at most $N e^{-td^2}$ for $N$ links by the union bound. For any $b<d^2$, $e^{-tb}$ eventually exceeds this norm as $t\to\infty$. An infinite orthonormal list in $\mathbf1_{[0,b]}(L)$ would contradict compactness. Splitting $J$ at $b>s^{-1}-1$ below $d^2$ gives a finite-rank part and a remainder of norm below $s$, also after compression. This gives **no mesh-uniform rank bound**.

## 2. Returning the compressed powers to the fine field

For $|f|\le1$, $J$ preserves this bound by exponential-time averaging and $\langle Jf,LJf\rangle\le1$. For $f,g$ in the sup unit ball of $\mathcal H$, (1) implies $|\langle g,(K-J)f\rangle|=o_P(1)$ uniformly. In $\langle P_Sg,JP_S f\rangle-\langle g,Jf\rangle$, move the first projection discrepancy onto $JP_S f$, and the second onto $Jg$. Both satisfy (1). The operators $K,J$ preserve $\mathcal H$ and the sup bound. Telescoping proves the same comparison for each fixed power, then for every continuous multiplier by polynomial approximation. With $\phi_t(0)=0$ and $\phi_t(y)=\exp[-t(1/y-1)]$ for $y>0$ and $t>0$,
$$
            \langle f,\phi_t(K)f\rangle
                            =\langle f,e^{-tL}f\rangle+o_P(1).      \tag{4}
$$
The right side uses the true Markov evolution. We need no such property of $\phi_t(K)$ when $P_S$ is present.

For a real bounded gauge-invariant local $F$ take the products and normalized averages $Z_I=\sqrt V\,\Pi G_I$ of [the frame argument](WILSON_INVARIANT_PRODUCT_FRAME.md#1-three-estimates-needed-for-counting), with $q>8k$. Each local factor is neutral since one can move a center seam off its fixed support by a gauge change. Hence $Z_I\in\mathcal H$. They are bounded by $\sqrt V$, fixed during the mesh limit, so (4) applies by rescaling.

By (2) and the product estimates,
$$
                   \overline{\lim}_{P,d}\ 
                     V^{-k}\sum_I\|R_s Z_I\|^2=0 .                 \tag{5}
$$
Bad tuples have negligible total normalized squared norm. For good tuples truncate $Z_I$ at levels $\pm B$. The squared error is at most $C/B^2$ by the fourth moment, and truncation preserves the symmetries. For a single nearly optimal projection $A$ in (2), the mean squared norm of $(1-A)R_s Z_I$ therefore has ordered upper limit at most $2C/B^2$ for each fixed $B$. The mean squared norm of $A R_s Z_I$ costs at most $C n/V^{k-1}$ by the synthesis argument of [estimate (5)](WILSON_INVARIANT_PRODUCT_FRAME.md#5-fourth-moments-of-the-normalized-averages) with the contractive factor $R_s$ inserted. Send $B$ to infinity. This proves (5).

Consequently, putting $\Lambda=s^{-1}-1$, (4), (5) and spectral calculus imply
$$
     \overline{\lim}_{P,d}\ V^{-k}\sum_I
                \langle Z_I,e^{-tL} Z_I\rangle\le C e^{-t\Lambda} \tag{6}
$$
for every fixed $t>0$ with $C$ independent of $t$.

## 3. An even power retains the signal

Let $\mathcal A$ be the finite averaging group of $\Pi$, and $(X,Y)$ the endpoints of the stationary full link heat process at time $t$. The heat commutes with the group. Direct expansion gives
$$
   V^{-k}\sum_I\langle Z_I,e^{-tL} Z_I\rangle
     =\frac{V}{|\mathcal A|}\sum_{a\in\mathcal A}
        \mathbb E\left[\left(\frac1V\sum_{x\in\Gamma}
              (\tau_xG)(X)\,(a\tau_xG)(Y)\right)^k\right].          \tag{7}
$$
The expansion includes repeated and nearby centers. Dropping them before this step need not preserve positivity. Each term is nonnegative since $k$ is even. Keeping just the identity and using Jensen gives
$$
             V^{-k}\sum_I\langle Z_I,e^{-tL}Z_I\rangle
                     \ge \frac1{384}\langle G,e^{-tL}G\rangle^k .   \tag{8}
$$
Here $384=2^4 4!$. No independence of translated readings in the same field is used.

If a limiting diagonal spectral measure of $L$ in $G$ has weight $\delta>0$ on $[0,b]$ with $kb<\Lambda$, its time-$t$ pairing in the limit is at least $\delta e^{-tb}$. This contradicts (6) and (8) at large fixed $t$. We have excluded $[0,\Lambda/k)$ including zero for the tested readings. Thus no extra stationary-sector estimate or patch repair is needed on this route.

## 4. Physical conclusion and an alternative to direct projection

The reflected translate at physical delay $j$ and the original reading have supports separated in time by at least $j-o(1)$ in physical units since the time differences use forward shifts. Their diagonal measures agree by symmetry. The cross measure has the same support exclusion by spectral Cauchy–Schwarz. By the [wave argument](WILSON_LINK_WAVE_CONE.md#1-a-limiting-matrix-element), the limiting absolute pairing is at most $2e^{-j\sqrt{2\Lambda/(3k)}}$. This proves the hypothesis of the [difference test](WILSON_DIFFERENCE_FRAME.md#3-these-differences-still-test-the-whole-positive-edge) with order $q$ in place of three. Its proof works with these fixed larger orders. The finite stencil still permits the generic placements, and the zeros of the spatial multiplier are unchanged. For the rotation argument they are the countable planes $p_\mu\in2\pi\mathbb Z$ in each spatial direction. Positive-energy weight on each plane vanishes under those hypotheses. This gives (3).

One can replace the spectral requirement in (2) by a bound on actual powers of $K$. With the same subspace dimensions, it suffices that
$$
          \limsup_{j\to\infty}
                  \left(\overline{\lim}_{P,d} w_n(K^j)\right)^{1/j}
                    \le s .                                        \tag{9}
$$
For $s'>s$ let $D_j(y)=y^{-j}{\bf1}_{(s',1]}(y)$, with value zero at zero. Then $R_{s'}=D_j(K)K^j$ and $w_n(R_{s'})\le (s')^{-j}w_n(K^j)$ by mapping the approximating subspace through $D_j(K)$. Send $j\to\infty$ and then $s'\downarrow s$.

## 5. All fine translations in the symmetry projection

One can require (2) on the smaller invariant sector obtained by **all mesh translations** together with the signed permutations. Here add the hypotheses of the [spatial momentum bound](WILSON_MOMENTUM_UPPER.md#1-what-the-bound-excludes). Keep the grid of product centers at integer physical translations. The upper estimates through (6) are unchanged since the larger group still contains that grid. The identity alone in (7) would now lose $d^4$.

Replace $F$ by its average over forward translations by $0,\ldots,\lfloor\epsilon d\rfloor$ ticks independently on each of the four axes, for fixed $\epsilon>0$. Write $G^\epsilon$ for the corresponding local difference. Its translation by any one tick changes it in norm by at most $2/(\lfloor\epsilon d\rfloor+1)$ by cancellation. Its fine translation spectrum, using centered physical frequencies $p_\mu$ modulo $2\pi d$, has uniformly bounded second moment at fixed $\epsilon$. Indeed $|1-e^{ip_\mu/d}|\ge 2|p_\mu|/(\pi d)$ on that interval. The full heat commutes with these translations.

Suppose some limiting spectral measure on $G^\epsilon$ has positive weight below $\Lambda/k$. Choose $b<\Lambda/k$ strictly above a compact subset carrying positive weight. Then on the witnessing subsequence there is weight at least $\delta>0$ below $b$ **and** within a fixed four-momentum window $|p_\mu|\le H$, using the second moment to discard the outside. Thus
$$
      C_t(h)=\langle G^\epsilon,e^{-tL}\tau_h G^\epsilon\rangle
$$
has nonnegative symmetric Fourier coefficients, of sum at least $\delta e^{-tb}$ in that window. Keep all pure translations $h$ in (7) and apply Jensen. The lower bound is $V/384$ times the average of $C_t(h)^k$. That average is the squared $\ell^2$ norm of the $k/2$-fold convolution of the coefficient list. Discard outside frequencies before convolution. The remaining list after convolution has sum at least $(\delta e^{-tb})^{k/2}$ and support at most $(2+kHP/(2\pi))^4$, since the frequency spacing is $2\pi/P$ and reduction modulo the mesh cannot increase the number of sums. Cauchy–Schwarz gives a lower bound $c_{H,k}\delta^k e^{-tkb}$ after the factor $V/384$. As before (6) gives a contradiction.

Finally the reflected positive transfer measure of the smoothed difference is that of the unsmoothed difference multiplied by
$$
   \left|\frac1{m+1}\sum_{j=0}^{m} e^{-jE/d}\right|^2
      \prod_{\mu=1}^3\left|\frac1{m+1}
                            \sum_{j=0}^{m}e^{ij p_\mu/d}\right|^2,
                    \qquad m=\lfloor\epsilon d\rfloor .
$$
Here $E$ and the three $p_\mu$ are **transfer** energy and momentum differences, distinct from the four Fourier variables above. On any fixed compact positive energy band below (3), the momentum bound discards all weight outside a fixed window in the ordered limit. Choose $\epsilon$ small enough on that window and band so the multiplier is bounded below by a positive constant. The smoothed decay therefore excludes the band for the original difference. The time difference itself annihilates the stationary transfer weight. The difference test again gives (3).

## 6. A version on alternating cuts

This consequence allows a separate check without the single-link time scale. Use the actual joint law of all even and all odd integer physical spatial cuts on the same even-period cube. Write $E,O$ for the two conditional projections onto these records and $T=EOE$ on the full space. Use spacing two on every axis for the product frame. Take the averaging group generated by that grid of translations, spatial signed permutations and time reflection. It preserves each parity, so $T$ commutes with the group. Use its invariant, neutral gauge-invariant subspace. A sufficient condition, still open, is the bound in (10).
$$
   \overline{\lim}\ 
       P^{-4(k-1)}\,\operatorname{rank}\mathbf1_{(s,1]}(T)=0,
                              \qquad 0<s<1 .                         \tag{10}
$$
Count only in the indicated sector. The same relaxation via $w_n$ as in (2) applies. $T$ is a positive self-adjoint Markov operator. Its nonzero eigenvalues are squares of singular values of the conditional expectation from the even to the odd cuts, as in [the original count criterion](WILSON_CUT_MULTIPLICITY.md#1-a-test-on-the-original-four-cube).

Use (5) for this projection. Equation (7) holds for $T^j$ with the new group, giving an upper bound $C s^j$ on its left in ordered upper limit and a lower bound $\langle G,T^jG\rangle^k/96$ at finite volume. Thus every limiting spectral measure of $T$ on $G$ is supported in $[0,s^{1/k}]$. The same upper support holds for the measure on $EG$, since $T$ kills the orthogonal complement of $\operatorname{ran}E$. Apply the [alternating-cut polynomial argument](WILSON_CUT_MULTIPLICITY.md#4-return-to-the-positive-hamiltonian) with $b=s^{1/(2k)}$. In detail, the Chebyshev polynomial
$$
         p_j(x)=T_j(2x/b^2-1)/T_j(2/b^2-1)
$$
has value one at one and modulus at most $2e^{-2j\operatorname{arcosh}(1/b)}$ on $[0,b^2]$. In a reflected pairing at delay $l$ replace the second reading by $p_j(T)EG$ for $2j+6\le l$. Each conditional projection integrates independent strips on its complementary parity and enlarges support by at most two units initially and one unit per alternating projection. With the stated separation no integrated strip meets both supports, so each power gives the same pairing. Taking the largest allowed $j$ and using the difference test with step two yields
$$
                    m_{\rm selected}\ge\operatorname{arcosh}(s^{-1/(2k)}) .
$$
The spatial zeros now lie on the planes $p_\mu\in\pi\mathbb Z$, still null on positive energies under the rotation hypothesis. This version needs the frame and field assumptions, with no conditional gap assumption on individual pinned time strips.

## 7. Scope and checks

The remaining issue is a bound **uniform through refinement** on the number or approximation dimension of slow modes. Finiteness at fixed cutoff and a pressure bound for an ordinary transfer do not give (2) or (10). The alternative [interior information estimate](WILSON_LOG_TIME_MEMORY.md#3-a-sufficient-sum-over-conditional-rates) tests a different quantity. The [cut information criterion](WILSON_CUT_MEMORY_DENSITY.md) uses only the joint law of two endpoint records. All implications here retain the independent assumptions for constructing and identifying the selected theory.

[Finite models](scripts/wilson_invariant_product_checks.py) · [Results](data/wilson_invariant_product_checks.json) · [19 Lean deductions](UnifiedTheory/Audit/WilsonInvariantProductBounds.lean) · [Axiom checks](scripts/CheckWilsonInvariantProductBounds.lean)

The models check the projected Jensen identity, translated tuple counts and information inequalities on finite systems. The Lean deductions cover selected finite steps. Neither check proves the limiting count estimate.
