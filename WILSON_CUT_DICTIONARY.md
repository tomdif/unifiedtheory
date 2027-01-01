# A finite table for the two complete Wilson cuts

[Thin clock](WILSON_THIN_CLOCK.md) · [Pressure from two strips](WILSON_COARSE_PRESSURE.md) · [Average cut](WILSON_AVERAGE_CUT.md) · [Finite checks](scripts/wilson_cut_dictionary.py) · [Record](data/wilson_cut_dictionary.json)

Sample two independent lists of complete cuts from a shorter Wilson ring. Using the two ends of a short bridge, each observer reports just an index in its own list or a failure. For each pair of lists one needs an $(M+1)\times(M+1)$ probability table. The lists remain part of the data. Four such tables, with the lists paired in a cycle, give a one-sided estimate of the full-cut purity. Randomizing proposal order makes the estimate accurate in relative error.

The number $M$ can be fixed independently of the mesh at **each fixed physical geometry** under the one-reference pressure bound. It can grow rapidly with physical volume. This comparison still requires equilibrium samples and access to short Wilson kernel ratios. It gives no bound uniform over the large physical sizes required by the gap test.

## 1. Clocks and proposal

On the finite spatial torus take the ordinary symmetric gauge-projected Wilson transfer with all sectors, normalized by its Perron eigenvalue. Write $K_t=K^t$, $D_t(x)=K_t(x,x)$ and $Z_t=\operatorname{Tr} K_t=\int D_t(x)\,dx$ in product probability Haar. Thus $K$ is positive semidefinite with norm one, with a strictly positive continuous kernel, and $Z_t\ge1$. Use even time period $T\ge8w$ for a positive integer $w$. The joint full-cut density at times $0,T/2$ is
$$
                q(u,v)=K_{T/2}(u,v)^2/Z_T .
$$
If $M_q$ denotes its pointwise square-root kernel, then
$$
 \|M_q\|_{2r}=(Z_{rT}/Z_T^r)^{1/(2r)},\qquad
 \|M_q\|_{\rm op}=Z_T^{-1/2},\qquad
 C_r(T)=-2\log\|M_q\|_{2r} .                                    \tag{1}
$$
Here $r\ge2$ is an integer, with the operator case denoted by $r=\infty$. Norms with finite subscripts are Schatten norms. The [thin-clock ratio](WILSON_THIN_CLOCK.md#1-the-test) is $\mathcal R=Z_T^2/Z_{2T}=e^{2C_2(T)}$.

Around each observed cut take the two spatial cuts $x,y$ at displacement $-w,+w$. Given all four endpoints the two middle cuts are independent, with respective bridge laws
$$
               \beta_{xy}(dz)
                    =\frac{K_w(x,z)K_w(y,z)}{K_{2w}(x,y)}\,dz .
$$
This follows from the ring kernel product, since the two arcs have disjoint interiors. Each endpoint pair has ordinary density $K_{2w}(x,y)K_{T-2w}(y,x)/Z_T$.

On one side propose $z$ with law $\pi_w(dz)=D_w(z)\,dz/Z_w$, the one-cut marginal of a **time-$w$ ring**. Accept with probability
$$
 a(x,y,z)=G(x,z)G(y,z),\qquad
        G(x,z)=\frac{K_w(x,z)}{\sqrt{D_w(x)D_w(z)}} .
$$
The Gram inequality for $K_w$ gives $0\le G\le1$. In particular the diagonal in the proposal is $D_w$, even though the bridge has length $2w$. Both the proposal and $G$ are unchanged by a scalar normalization of the transfer. The acceptance probability after averaging a proposal is
$$
 s(x,y)=\frac{K_{2w}(x,y)}{Z_w\sqrt{D_w(x)D_w(y)}} .
$$
Indeed $a(x,y,z)\pi_w(dz)=s(x,y)\beta_{xy}(dz)$. On the actual ring the inverse success probability has mean
$$
 B=\mathbb E_T\frac1s
 =\frac{Z_w}{Z_T}\left\langle\sqrt{D_w},K_{T-2w}\sqrt{D_w}\right\rangle
 \le\frac{Z_w^2}{Z_T}.                                           \tag{2}
$$
Only the operator norm and $\|\sqrt{D_w}\|_2^2=Z_w$ enter the bound.

## 2. The finite tables

Independently for each side draw an ordered list of $M$ independent proposals from $\pi_w$. Call these lists $l,h$ and their common law $\ell=\pi_w^{\otimes M}$. The lists are public, independent of the endpoints and independent of each other. On each side use independent private coins with the indicated acceptance probabilities. Return a uniformly selected successful index or the failure symbol $0$ if none succeed. This is equivalent to inspecting proposals in an independent uniformly random permutation and taking the first success, reporting the original index.

For fixed $l,x,y$, put $a_i=a(x,y,l_i)$. The conditional index probabilities are
$$
 p_0(l;x,y)=\prod_i(1-a_i),\qquad
 p_i(l;x,y)=a_i\int_0^1\prod_{k\ne i}(1-a_k+t a_k)\,dt\quad(i>0).
$$
The integral averages the reciprocal of one plus the number of other successes. For opposite endpoint pairs $(x,y),(x',y')$ the table is
$$
 P^{lh}_{ij}=\mathbb E_T[p_i(l;x,y)p_j(h;x',y')],\qquad 0\le i,j\le M . \tag{3}
$$
Its row marginals $p_i^l$ depend only on $l$, and the column marginals $p_j^h$ only on $h$. Expectations here are over the endpoints on the actual time-$T$ ring. This experiment requires neither a density estimate on all raw link coordinates nor entries of $K_{2w}$ when $G$ and the endpoint samples are available.

After averaging the list, given the endpoints the success probability is $1-(1-s)^M$, and the returned cut on success has law $\beta_{xy}$. Indeed in random permutation order the proposals remain independent and identically distributed. The one-side failure probability $f_M$ and probability $d_M$ of at least one failure obey
$$
    d_M\le2 f_M,\qquad
    f_M=\mathbb E_T(1-s)^M\le \alpha_M(B-1),\qquad
    \alpha_M=\frac1M(1-1/M)^{M-1}\le\frac1M,                       \tag{4}
$$
with $\alpha_1=1$, by maximizing $s(1-s)^{M-1}$. The decoded law of the two returned cuts on joint success, **without renormalizing**, is a submeasure of $q$. On replacing failures by arbitrary local defaults the two-cut total variation error is at most $d_M$ by coupling to the uncapped draws. We use total variation equal to half the $L^1$ distance.

## 3. A one-sided bound and a relative error

Define $N$ on the space of lists and positive indices, with reference measure $\ell$ times counting measure, by the kernel
$$
                   N((l,i),(h,j))=\sqrt{P^{lh}_{ij}},\qquad i,j>0 .
$$
Failure rows and columns are omitted, and the remaining entries keep their original probabilities. Put $\widehat C_r=-2\log\|N\|_{2r}$. Then
$$
 \boxed{\displaystyle
     0\le\|M_q\|_{2r}-\|N\|_{2r}\le\sqrt{2(B-1)/M},\qquad
     (1-\eta_M)\|M_q\|_{2r}\le\|N\|_{2r},\qquad
     \eta_M=\sqrt{\frac{2(Z_w^2-Z_T)}M}.}                          \tag{5}
$$
In particular, when $\eta_M<1$,
$$
                 C_r(T)\le\widehat C_r
                             \le C_r(T)-2\log(1-\eta_M).          \tag{6}
$$
The first inequality in (6) needs **no** accuracy hypothesis. The second has no strip-width term.

**One-sided comparison.** Decoding $(l,i)\mapsto l_i$ on each side increases every displayed norm of the square-root kernel. This is the [channel inequality](WILSON_COARSE_PRESSURE.md#2-which-comparison-bounds-the-pressure-from-above) applied to the successful subprobability. In detail, after processing the first variable each entry of the Gram kernel on the second variable increases by Cauchy–Schwarz over a fiber. Integrate its nonnegative cyclic products to get the Schatten comparison, and use the opposite Gram kernel for processing the second variable. Normalizing a subprobability first gives the same inequality by homogeneity. The decoded measure is bounded above by $q$ by §2, so monotonicity of the nonnegative cycle integrals proves $\|N\|_{2r}\le\|M_q\|_{2r}$. Take $r\to\infty$ for the operator case. The comparison uses the law **including the two independent lists**. A finite discrete output list held fixed cannot approximate a continuous cut in total variation.

**An ideal list with one distinguished cut.** Fix one side's endpoints. As a base law draw the list and the acceptance flags $F_i$ by the original procedure. Their sum $S$ is binomial with parameters $M,s$ after averaging the list. The actual joint subdensity with reported index $i>0$ relative to this base law is $F_i/S$ if $S>0$, and zero otherwise. Compare it to $F_i/(Ms)$, and include the actual failure density $\mathbf1_{S=0}$ against ideal failure density zero. The ideal experiment chooses an index uniformly, puts a bridge cut there and fills the remaining positions independently from $\pi_w$, as follows immediately by integrating the flags. The squared $L^2$ distance of square roots before integrating them is exactly
$$
       \mathbb E\big(1-\sqrt{S/(Ms)}\big)^2
         \le \mathbb E\big(1-S/(Ms)\big)^2=\frac{1-s}{Ms}.         \tag{7}
$$
For $S>0$ the selected index is uniform over the same successful positions in both densities. The case $S=0$ contributes one inside the expectation. This explains the randomized inspection order.

The two conditional experiments are products, so squared square-root distances add as an upper bound by multiplication of affinities. Use the same endpoint law, average, and discard endpoints and flags by Cauchy–Schwarz. The resulting squared distance is at most $2(B-1)/M$. Omitting failure indices only decreases it. In the ideal law the two distinguished cuts have joint distribution $q$. In $L^2(\pi_w)$ the square-root kernel uses the density of $q$ against $\pi_w\otimes\pi_w$, a change of reference preserving its singular values. The map
$$
                    U f(l,i)=M^{-1/2} f(l_i)
$$
is an isometry into the list and index space. The ideal square-root kernel there is $U M_q U^*$ in this reference, since the two distinguished indices are uniform and the remaining entries independent. Thus the Hilbert–Schmidt bound from (7) controls the difference of every displayed norm. Finally $\|M_q\|_{2r}\ge Z_T^{-1/2}$, which cancels the denominator in (2) and gives the relative estimate (5).

## 4. Which finite quantities to evaluate

For four independent lists $l,l',h,h'$ define
$$
 \mathcal P_M=\mathbb E\!
 \sum_{i,i',j,j'=1}^{M}
 \sqrt{P^{lh}_{ij} P^{l'h}_{i'j} P^{l'h'}_{i'j'} P^{lh'}_{ij'}}.
$$
This is $\|N\|_4^4$ by kernel multiplication. It uses four probability tables in the displayed arrangement. Averaging the fourth power of the norm of a **single** fixed-list matrix would identify independent list variables and generally gives a different expression. By (5),
$$
       (1-\eta_M)_+^4\,\frac{Z_{2T}}{Z_T^2}
             \le \mathcal P_M\le\frac{Z_{2T}}{Z_T^2},\qquad
       \log\mathcal R\le-\log\mathcal P_M .                        \tag{8}
$$

A simpler sufficient test uses a single table per pair of lists. Put
$$
 O_M=\mathbb E\sum_{i,j>0}\min(P^{lh}_{ij},p_i^l p_j^h),\qquad
 A_M=\mathbb E\sum_{i,j>0}\sqrt{P^{lh}_{ij}p_i^l p_j^h}.
$$
Then
$$
 \mathcal P_M\le A_M\le (1-f_M)\|N\|_{\rm op},
 \qquad A_M^2/2\le O_M\le A_M .                                    \tag{9}
$$
The operator upper bound uses the two marginal square roots restricted to positive indices, each of squared norm $1-f_M$. For the lower bound, express the cycle as the Hilbert–Schmidt pairing of $N$ and $NN^*N$. Each entry of $NN^*N$ is at most $\|N\|_{\rm op}\sqrt{p_i^l p_j^h}$ by the two row and column norm bounds. Use $\|N\|_{\rm op}\le\|N\|_2\le1$. Finally Cauchy–Schwarz between the square roots of the minimum and maximum gives $A_M^2\le 2O_M$. In particular
$$
                         Z_T\le (1-f_M)^2/O_M^2                    \tag{10}
$$
if $O_M>0$. A lower bound on this list-averaged overlap suffices without a correction for unreported cuts.

For the full tables including failure, let $\overline{\rm TV}$ be the mean of their distances from their respective product marginals. This equals the total variation of the two public records from their product, since the lists are independent and the marginals above depend only on their own list. The same decomposition holds for mutual information. Omitting failures gives
$$
                O_M\ge 1-\overline{\rm TV}-d_M .
$$
In fact $|\overline{\rm TV}-{\rm TV}(q,q_1\otimes q_2)|\le2\sqrt{(B-1)/M}$. In the one-side comparison before (7) the total variation is $\tfrac12\mathbb E|1-S/(Ms)|$. After averaging endpoints this is at most $\tfrac12\sqrt{(B-1)/M}$. Use the sum for the two sides and again for the product marginals. In the ideal experiment the total variation from the product is exactly the cut value, since the distinguished entries can be read and the remaining entries are independent fillers.

### A conservative finite-sample score

For each independent quadruple of public lists, estimate the four tables using **four independent batches**, each with $n$ independent equilibrium draws of the endpoints and fresh private coins. Plug the four frequency tables into the cycle defining $\mathcal P_M$, including the index sum. Call the result $S_n$. It is in $[0,1]$ by nonnegativity and the trace product bound by the four Hilbert–Schmidt norms, each at most one. Conditional on the lists, the four estimates are independent. Since every square root of an empirical frequency has expectation at most the true square root, termwise multiplication gives
$$
            \mathbb E S_n\le\mathcal P_M,\qquad
      0\le\mathcal P_M-\mathbb E S_n\le 4 M/\sqrt n .
$$
For the bias estimate, telescope the four factors. For a table entry of probability $p>0$, its empirical frequency $\widehat p$ satisfies $\mathbb E(\sqrt{\widehat p}-\sqrt p)^2\le\mathbb E(\widehat p-p)^2/p=(1-p)/n$. The error is zero at $p=0$. Sum over the $M^2$ successful entries and use Cauchy–Schwarz to bound each expected Hilbert–Schmidt difference by $M/\sqrt n$. With $n=1$ the score just tests whether every draw succeeds and the shared list indices agree around the cycle.

For $R$ independent repetitions and $0<\delta<1$, the usual bounded-average inequality gives, with probability at least $1-\delta$,
$$
        \frac{Z_{2T}}{Z_T^2}
             \ge\mathcal P_M
             \ge \overline S_n-\sqrt{\log(1/\delta)/(2R)} .
$$
For completeness, the log moment generating function of $S_n-\mathbb E S_n$ has zero value and slope at zero, and its second derivative is a tilted variance at most $1/4$ since $S_n\in[0,1]$. Integrating twice and optimizing the exponential Markov bound gives the stated tail. No bias subtraction is needed for this direction. The score can be extremely small. Correlated batches, unverified equilibrium and approximations to $G$ need their own error controls.

## 5. Fixed physical sizes and two applications

Suppose the [one-reference pressure estimate A6](../yang_mills_mass_gap/circle/plaquette_gap_20261211/physical/gap/directions.md#1-input-and-conclusions) holds with a common bound $C$ at the actual coefficient. Let $D$ count ticks per physical unit and $V$ be the spatial volume in sites. If $w$ and all three spectators are at least the reference side in ticks, then
$$
                     1\le Z_w\le \exp(C V w/D^4).                 \tag{11}
$$
Indeed the pressure per site decreases in each period and the Perron pressure on the spatial cylinder is at least the bulk pressure. Subtracting this cylinder pressure instead of the bulk can only reduce the log trace. All clocks here use the same coefficient. At fixed physical geometry take $w/D$ converging to a fixed length above the reference, subject to $8w\le T$. For any deterministic eventual bound $H\ge Z_w$ from (11), choosing $M\ge 8H^2$ gives $\eta_M\le1/2$. This list length is independent of the fine cutoff. The entries remain full configurations, and drawing lists, sampling endpoints, and evaluating $G$ on them can all be expensive. No uniform accuracy of an estimated table or numerical kernel oracle has been assumed or proved.

**One thin clock.** Use the scale and extraction quantifiers of [the thin-clock test (2)](WILSON_THIN_CLOCK.md#1-the-test) with even $T=s_j$. A common strictly positive lower limit of $\mathcal P_{M_j}$ or $O_{M_j}$ and $\liminf_j\mathcal U(s_j/n_j)=0$ give its bounded trace input by (8) or (10). More explicitly the lower limit here is the infimum over $j$ of the ordered lower limits in the mesh and then the physical reference size, on the chosen sequence or subsequence. This sufficient direction requires neither (11) nor an error estimate. Conversely, for clocks allowing the above $w_j$ and $M_j\ge8H_j^2$ at each fixed geometry, a common upper bound on $\mathcal U\log\mathcal R$ gives both lower bounds by (8)–(9). A choice with clocks below the available reference range needs separate control for this converse. The finite propagation and field assumptions of [the thin-clock implication](WILSON_THIN_CLOCK.md#3-a-finite-threshold-and-the-order-of-limits) are separate. The needed lower bound on the actual tables remains open.

**Four rectangular clocks.** In [the four-step comparison](WILSON_COARSE_PRESSURE.md#5-the-test-with-four-observed-integrals), take $m_j=j$ or $(j+1)^2$, $a_j=2m_{j+1}/m_j$ and use the same four pre-change shapes. Assume even clocks $T_i$ and the common raw rectangular extraction there. At every sufficiently large fixed $j$, choose each $w_i$ at fixed physical length above the reference and $8w_i\le T_i$. Use (11) to fix list lengths before refinement with $\eta_{M_i}\le1/2$. Define
$$
     \widehat U_j=\frac1{m_j}\sum_{i=1}^4 2^{1-i}
                       \left(-\tfrac12\log\mathcal P_{M_i}\right)
$$
at each cutoff. With $U_j$ the corresponding sum of the exact $C_2(T_i)$, (6) gives
$$
 U_j\le\widehat U_j\le U_j+\frac{15\log2}{4m_j},\qquad
 U_j\le\Delta_j^{\rm raw}\le(2-2/a_j) U_j .
$$
The last comparison follows by telescoping the three doublings and the final factor $a_j$, using the log-trace secant as in the linked proof. Since $2-2/a_j\to1$ and $d_j/m_j\to0$ for $d_j=j/\log j$ and $d_j=j$, respectively, we obtain
$$
            \limsup_j d_j\Delta_j
                  =\limsup_j d_j\,\mathcal U\widehat U_j .          \tag{12}
$$
Here $\Delta_j$ is the extracted raw value and the equality holds in extended nonnegative reals. This version uses exact bridge sampling and needs no posterior mixing estimate for a blocked law. Its costs include short physical kernel evaluations and possibly very large dictionaries. The dyadic dynamical and continuum implications still require their stated hypotheses.

## 6. A direct alternative using only a single short clock

When a bound on $Z_T$ itself suffices, the same proposal law and Gram ratios also give a finite random matrix comparison without endpoint samples. For simplicity take even $w$, and put $r=T/w\ge2$, which need not be an integer. For a list $l$ define $G_M=(G(l_i,l_j)/M)_{i,j=1}^M$. Write $a_r=\mathbb E\|G_M\|_r$ and $a_\infty=\mathbb E\|G_M\|_{\rm op}$. Then
$$
 \boxed{\displaystyle
   \left(\frac{(a_r-M^{-1/2})_+}{a_\infty}\right)^r
       \le Z_T \le
   \left(\frac{a_r}{a_\infty-M^{-1/2}}\right)^r }                 \tag{13}
$$
with the upper bound used only when its denominator is positive. In particular the two means are of bounded matrix norms.

Indeed $u_z=K_{w/2}(z,\cdot)/\sqrt{D_w(z)}$ is a unit vector and the expectation of $u_z\otimes u_z$ is $C=K_w/Z_w$. Its empirical mean $C_M$ has the same nonzero eigenvalues as $G_M$ and
$$
       \mathbb E\|C_M-C\|_2^2
                   =\frac{1-\operatorname{Tr}C^2}{M}\le\frac1M .
$$
Jensen and the triangle inequality give $0\le a_r-\|C\|_r\le M^{-1/2}$, also for $r=\infty$. Functional calculus gives $Z_T=(\|C\|_r/\|C\|_{\rm op})^r$, proving (13). To control its logarithm at large $T/w$, the relative precision needs to account for the power $r$. The public-table estimate (6) is uniform in that ratio.

Run `python3 -B scripts/wilson_cut_dictionary.py` to reproduce the [record](data/wilson_cut_dictionary.json). It checks finite transfer examples, including the table, cycle, empirical score mean, planted-list and Gram comparisons using floating point arithmetic. It does not evaluate the refining Wilson laws.
