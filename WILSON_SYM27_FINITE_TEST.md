# A finite observation test uniform in Wilson refinement

24 December 2026 AST · Conditional proof for review · [Posterior of the extended field](WILSON_SYM27_FINITE_READOUT.md) · [Inverse kernels](WILSON_SYM27_REVERSE_TV.md) · [Entropy propagation](WILSON_FINITE_ENTROPY.md)

## 1. The finite test

Assume the analytic inputs of the two linked sampling arguments, including the exact marked flow. Use their run with $k$ dyadic steps, initial coefficient $B$, terminal parameter in a fixed compact interval above a sufficiently large threshold, $i=k-h$ for a sufficiently large **fixed** $h$, and $k\ge h$. Write $\gamma_B(L)$ for the all-sector Wilson log gap per tick on a spatial cube of side $L$. Use the same $B$ for every period being compared.

Let $n=2^k m$ for an integer $m$ sufficiently large independently of $k$. On the original periodic Wilson box of temporal length $n$ and spatial sides $2n$, do the following.

1. Draw the normalized forward auxiliary steps through $i$. Take the level-$i$ physical links in the two bands of radius $2r$ centered on time cells $0,2^{h-1}m$, with $r=\lceil A_0\log m\rceil$ and $A_0$ a sufficiently large constant.
2. Observe each of these links by the [polynomial channel](WILSON_SYM27_FINITE_READOUT.md#2-the-channel), using a common $\ell,p$ valid for the bounded range of $b_i$. Denote the joint probability table of the two records by $q=(q_{uv})$. Define
$$
    P(q)=\sum_{u,u',v,v'}\sqrt{q_{uv}q_{u'v}q_{u'v'}q_{uv'}} .
$$

Then the proposed implication is
$$
 \boxed{\displaystyle
        P(q)\ge 0.945\ \Longrightarrow\
       \gamma_B(L)\ge \frac{3}{80 n},\qquad
       z_L(T)-1\le e^{-3T/(80 n)}\quad (L\ge2n,\ T\ge L/2).}          \tag{1}
$$
Here $z_L(T)$ is the trace of the $T$-th power of the transfer divided by its top eigenvalue to that power. In the premise one can instead use total variation from the product of the record marginals $\le0.01$. More generally the threshold $0.945$ can be replaced by any fixed number strictly above $0.94$ at the cost of increasing the lower cutoff on $m$.

Each record takes $O(m^3\log m)$ bits, **independent of $k$**. This counts the length of one possible record, not the size of the joint probability table. Each entry is a moment of the physical blocked link field, of bounded degree per link independent of $k,m$. Indeed multiply the separate emission polynomials. Average each band's product over gauge transformations at all its incident vertices. The products stay polynomials of the same separate degrees since left and right unit-quaternion multiplication are linear. The two vertex sets are disjoint, so this leaves every entry unchanged by gauge invariance of the physical law. All probabilities concern the actual blocked field. Computing those moments uniformly as $k$ grows is an outstanding problem.

## 2. Obtaining the two channels

Let $A,B'$ be sets of level-$i$ cells at distance $>8r$. They can specify any lists $U_A,U_{B'}$ of original fine links projecting into them. Use $R_A=A^{+2r},R_{B'}=(B')^{+2r}$. For $r$ larger than a fixed constant there are two Markov kernels from $O_{R_A},O_{R_{B'}}$ respectively such that
$$
  \left\|{\cal L}(U_A,U_{B'})-
     \int \kappa_A(O_{R_A})\otimes\kappa_{B'}(O_{R_{B'}})\,d{\cal L}(O)
                   \right\|_{\rm TV}
              \le C(|A|+|B'|)e^{-cr}.                              \tag{2}
$$
The constants can depend on the fixed $h$. We can use the actual separate conditional laws $\kappa_A={\cal L}(U_A\mid O_{R_A})$ and likewise on the other side. Moreover the approximation holds **jointly with the two records**, by keeping the sampled records along with the outputs.

To prove this, first sample from the joint law of the extended state $X$ at $i$ and the emissions. Conditional on $X$, the fresh emission noise is independent of the entire earlier history. Replace the conditional joint of the two sets of fine links by the separate [reverse kernels (1)](WILSON_SYM27_REVERSE_TV.md#1-a-bound-uniform-in-the-depth) on $X_{A^{+r}},X_{(B')^{+r}}$. This costs the bound in (2). Now apply [the posterior estimate (1)](WILSON_SYM27_FINITE_READOUT.md#1-statement) on $A^{+r}\subset R_A$. Keep $O_{R_A}$ and all exterior data. In the integral we may replace the first kernel by its conditional mean given $O_{R_A}$ alone at cost $C|A|(1+r)^4e^{-cr}$. The second emission record can be generated from the exterior data with independent noise. Next apply the same estimate on the other side, keeping the already averaged first kernel and both records. Total variation contracts under kernels. The additional powers of $1+r$ are absorbed by decreasing the exponent. The separate conditional means can be replaced by the actual conditionals with the single-set reverse errors by marginalization. This proves (2). The same proof works if on the second side we use the extended data alone outside $R_A$, omitting the second reverse step.

Here is another formulation useful on a time cylinder. If $F=F(U_A)$ and $G=G(U_{B'})$ are bounded by one and $F_r={\bf E}(F\mid O_{R_A})$, then
$$
                   |{\bf E}[(F-F_r)G]|
                           \le C(|A|+|B'|)e^{-c r}.                 \tag{3}
$$
In the approximation keeping the records, this expression is zero. The true expectation is bounded by the total variation error times four.

## 3. Passing to a transfer inequality

Use $A,B'$ the projections of the two complete spatial cuts at fine times $0,n/2$, each with $(2^{h+1}m)^3$ base cells. For large enough $m$ their separation exceeds $8r$. Let $q_f$ be the fine joint law and $q'$ the approximation obtained from $q$ in (2). Write $M_p$ for the kernel with entries the pointwise square roots of a joint density in a product reference. Then $P(p)=\|M_p\|_4^4$ in Schatten norms, also for continuous data with integration replacing summation.

By [the two-channel inequalities (4)–(5)](WILSON_COARSE_PRESSURE.md#2-which-comparison-bounds-the-pressure-from-above),
$$
 \begin{split}
 \mathcal P_n^{1/4}
 &:=\left(\frac{Z(2n,2n,2n,2n)}{Z(n,2n,2n,2n)^2}\right)^{1/4}
     =\|M_{q_f}\|_4\\
 &\ge \|M_{q'}\|_4-\sqrt{2\|q_f-q'\|_{\rm TV}}
  \ \ge P(q)^{1/4}-C m^{3/2}e^{-cr/2}.                            \tag{4}
 \end{split}
$$
The equality uses the two identical transfer factors around the two halves of the fine ring. The first inequality follows from the scalar square-root estimate in Hilbert–Schmidt norm. For the second, a channel on one variable increases the Gram kernel of the pointwise square root on the other variable by Cauchy–Schwarz on each fiber. Its squared integral thus increases. Use this once on each side.

Take $A_0$ large enough for the last error to be $\le10^{-3}$ for sufficiently large $m$. For $P(q)\ge0.945$, the fourth power after this loss is at least $0.945-4\cdot10^{-3}>0.94$. The [finite entropy test](WILSON_FINITE_ENTROPY.md#1-statement) with $n\ge3500$ proves (1). To use the alternative total variation premise one can apply (2) directly. Since the marginals are exact, the fine distance to product is at most the observed distance plus the right side of (2). Taking the latter $\le0.005$ gives $\mathcal P_n\ge(1-0.015)^4>0.94$ by [the Hellinger test](WILSON_AVERAGE_CUT.md#1-what-to-measure).

The error in (4) can be bounded by any prescribed negative power of $m$ with a sufficiently large constant multiplying $\log m$. If a verification gives a whole table to total variation error $\delta$, simply subtract another $\sqrt{2\delta}$ from the fourth root. This statement needs certified error for the **whole** table.

## 4. What a failure would force

Fix $h$ and the channel. For $m$ above the cutoff, a failure of the gap conclusion on any one side $L\ge2n$ forces both $P(q)<0.945$ and distance from product $>0.01$ on that one table. In particular, suppose a sequence of runs with $k\to\infty$ and spatial sizes $L/2^k\to\infty$ has $2^k\gamma_B(L)\to0$. By diagonal extraction all the tables for every fixed sufficiently large integer $m$ have simultaneous limiting values along a subsequence. For **every** such $m$, writing $D_m=\|q_m-q_{m,1}\otimes q_{m,2}\|_{\rm TV}$, if $\varepsilon_m=C m^3 e^{-cr}$ bounds (2), the exact inequalities at each fixed $m$ are
$$
            P(q_m)^{1/4}\le0.94^{1/4}+\sqrt{2\varepsilon_m},
       \qquad D_m\ge 1-0.94^{1/4}-\varepsilon_m.              \tag{5}
$$
Indeed eventually $\mathcal P_n<0.94$ at that $m$, or [the same entropy test](WILSON_FINITE_ENTROPY.md#1-statement) would contradict the sequence. Take limits in (4) and the total variation bound. In particular $\limsup_m P(q_m)\le0.94$ and $\liminf_m D_m\ge 1-0.94^{1/4}$. This argument uses finite probability simplices and does not assert that the laws at different physical periods can be identified.

Conversely, if every such simultaneous limit has some $m$ above the cutoff passing the strict version $P(q_m)>0.945$, then a uniform positive lower bound on $2^k\gamma_B(L)$ holds for all sufficiently large $k$ and $L/2^k$. This follows by contradiction with the extracted sequence. The [fixed spatial size estimate](WILSON_SYM27_BENT_SWITCH.md) covers bounded terminal sizes on the dyadic spatial subsequence separately.


## 5. Visibility of the low spectrum

There is a separate consequence on the infinite-time cylinder at fixed finite spatial period $L=2^k m$ with the same divisibilities and analytic estimates. Set $d=2^i$ ticks. In this section all temporal lengths used to index the block readings are in units of $d$ ticks. Let $Q$ be the Perron transform of the one-tick Wilson transfer, acting on $L^2(\pi)$ for the invariant cut law $\pi$. Its nonzero eigenfunctions are bounded, since the finite-lattice transfer kernel is continuous and strictly positive, and its Perron function has positive minimum. No uniform bound on these suprema is assumed. Take the infinite-time stationary law and evolve the auxiliary observations from it. Formula (3) holds there by taking time periods to infinity through the allowed multiples. For fixed depths and windows this convergence is in total variation on the local data, by trace-norm convergence of the long complementary transfer power and the bounded local kernels. Conditional means of bounded functions given finite records pass in $L^1$, ignoring zero-probability atoms.

For observed bands of radius $2r$ centered at $0$ and $s$ form the matrix $D_r(s)$ of **joint probabilities** of their two record lists in this stationary law. There exists $\omega>0$ independent of $k,m$ with the following property. For every fixed lattice there is a finite $r_*$ such that for all $r\ge r_*$ and each eigenvalue $e^{-E}$ of $Q^d$ with $E\le\omega$, the asymptotic spectral expansion of $D_r(s)$ contains that exponential with coefficient matrix of rank equal to its full multiplicity. In particular no low electric sector can be lost merely by discarding the records and observing bounded-degree polynomials. This rank assertion uses fixed lattice first. The value of $r_*$ in this argument can depend on that lattice.

**Proof.** By locality of the normalized transitions the observation at $0$ uses the fine links and independent seeds in a slab inside ticks $[-a_rd,a_rd]$ where $a_r\le 2r+C_h$ is an integer. Indeed the radius in cells from decoding and the earlier stencils is bounded by a geometric sum under the successive projections, as in [the localization proof](WILSON_SYM27_DEFECT_SHEETS.md#4-reflecting-at-the-original-spacing). Use full cut data at the two ends, allowing a spare tick. Denote the corresponding left and right cuts by $X_-,X_+$. For each outcome $u$ put
$$
     f_u^-(x)=\Pr\{u\mid X_-=x\},\qquad
     f_u^+(x)=\Pr\{u\mid X_+=x\}.
$$
For $s>2a_r$, by the ordinary Markov property and disjoint seeds,
$$
 D_r(s)_{uv}
       =\langle f_u^+,Q^{d(s-2a_r)} f_v^-\rangle_{\pi}
       =\sum_E e^{-E(s-2a_r)}
                 \sum_{j=1}^{m_E}\langle f_u^+,\phi_{Ej}\rangle
                                     \langle\phi_{Ej}, f_v^-\rangle , \tag{6}
$$
where the $\phi_{Ej}$ are a real orthonormal basis of the eigenspace, of dimension $m_E$. No reflection symmetry of the auxiliary map is required. The sums are absolutely convergent by Cauchy–Schwarz, and the coefficients are unique by taking successive long-separation limits, since $Q^d$ is compact.

If the right overlap map has a kernel on this space, choose a unit eigenfunction $\phi$ there with $\langle \phi,f_u^+\rangle=0$ for every $u$. In (3) take the fine cut at zero with $F=\phi$, and the fine cut at $10r$ with $G=\phi$. The conditional predictor $F_r$ is a function of the record at zero. Its correlation with $G$ vanishes, by the right overlap and the Markov property at $X_+$. But the two original cuts have correlation $e^{-10r E}$, so (3) gives
$$
        e^{-10r E}\le C (2^h m)^3\|\phi\|_\infty^2 e^{-cr}.           \tag{7}
$$
For $\omega=c/20$ this fails for sufficiently large $r$, uniformly over unit vectors in the finitely many indicated eigenspaces on the given lattice. Reverse the ordering of the two fine cuts, keeping the observed band at zero and using the remote cut at $-10r$, to get the same contradiction for the left overlap. Both matrices of inner products therefore have full column rank, and their product in (6) has rank $m_E$. This proves the statement.

In particular, subtract the product of the marginals from $D_r(s)$ and call its largest absolute entry $d_r(s)$. For sufficiently large $r$ the decay exponent $\liminf_{s\to\infty}-s^{-1}\log d_r(s)$, **capped at $\omega$**, is exactly $\min(\omega,2^i\gamma_B(L))$. Use $+\infty$ if the difference vanishes identically. If $2^i\gamma_B(L)\le\omega$, at least one entry has the corresponding nonzero leading coefficient. Otherwise the operator norm on the mean-zero subspace bounds all entries. For a uniform gap proof, establishing a fixed positive exponential rate on this finite-alphabet process for every sufficiently wide band would thus suffice, even with prefactors depending on the lattice and band. This result does not assume such a rate.

## 6. Scope

This reduces the long-distance question to probabilities or correlations of actual blocked physical links. In particular the per-link alphabet is fixed before refinement and the Wilson spectrum in (6) is the original one. These are conditional implications. They do not establish the requisite infrared probability bound, the full analytic construction assumed in §1, or the matching of units and nontrivial field reconstruction for continuum Yang–Mills.


## 7. Further results and finite controls

The [comparison of different time rings](WILSON_SYM27_RING_JOIN.md) and [spectral projector estimate](WILSON_SYM27_LOW_PROJECTOR.md) give a width $r=C m^3$ uniform through refinement in §5, with two-sided bounds on singular values. They use the same analytic assumptions.

[Twenty-three Lean lemmas](UnifiedTheory/Audit/WilsonReadout.lean) cover the positive splitting, the weighted permutation bound for arbitrary finite sets, graph and support inequalities, the error before the change of time, overlap and threshold calculations. The [audit](scripts/CheckWilsonReadout.lean) uses only the standard axioms. The [exact small-model controls](scripts/wilson_readout.py) check 21 polynomial kernel moments using integer character products, 5,396 positive exchange patterns with hard constraints and transported records, 24,576 obstacle grids, 49,680 edge adjacencies in 162 joins, and a four-state example with a repeated level and asymmetric observations at five separations. Rerun with `python3 -B scripts/wilson_readout.py` and compare to the [saved output](data/wilson_readout.json). These are controls of finite parts of the arguments, not verification of the analytic estimates.
