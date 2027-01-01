# A uniform block gap for the conditional fine field

27 December 2026 · Proof for review · [Energy](WILSON_PINNED_ENERGY.md) · [Local estimates](WILSON_BLOCK_BURN_IN.md) · [Clustering and scores](WILSON_CONDITIONAL_CLUSTERING.md)

## 1. Theorem

Use the exact Wilson law with $J$ successive normalized observations [as specified here](WILSON_PINNED_ENERGY.md#1-model-and-conclusion), $N=2^J$, output $V$ prescribed, and $\nu$ the posterior in the simultaneous tree section. There are constants $C,k,\gamma>0$ and a block side $L=L(N)\le C N^k$ such that
$$
 b\ge C N^k,\qquad \delta(V)\le (C N^k)^{-1}
       \quad\Longrightarrow\quad
 \boxed{\displaystyle
   \gamma\operatorname{Var}_\nu f\ \le\ \langle f,(1-K)f\rangle_\nu .}   \tag{1}
$$
This holds for all square-integrable functions and **all** finite rectangular periods in final lattice units. Here $K$ is the [independent-block update averaged over translations](WILSON_BLOCK_BURN_IN.md#3-common-random-translated-blocks). Its gap is in units of this parallel step. The time constants in the proof are independent of the four periods, of $b$ and of $J$. For one step of blocking this uses one fixed block side. The polynomial is existential.

The spins being integrated range over the **whole compact group**. The proof below uses the stationary field only as an origin, imposes no cutoff on the sampler, and begins at arbitrary configurations. The condition on the *output* is essential to this proof. The theorem does not bound the probability of that condition in a large torus. A posterior block gap and a physical transfer gap are different quantities.

## 2. Starting with a single discrepancy

Use the estimates (4)–(7) from [the local proof](WILSON_BLOCK_BURN_IN.md). Couple two copies from configurations differing at one final cell. Use exactly the same translated packing at each step and independent translations between steps. For each selected block with identical exteriors on the interaction layer use identical draws. For other blocks couple independently from block to block given the past and translation, using the indicated coupling in each time interval below. Marginal transition kernels always equal $K$.

At time $t$ the two configurations agree outside the deterministic ball of radius $t(2L+2R)$ about the initial discrepancy. Indeed a difference can be created only in a block whose exterior layer contains a difference. The diameter of a block is at most $2L$, including a saturated coordinate. All relevant layers and blocks during $3T$ steps fit in one deterministic ball $\mathcal A$ of size at most $P(1+T)^4$, with $P$ polynomial in $N$ as in the local proof. Its projection to a short period does not increase this count.

Take $T=\lceil A\log b\rceil$, for an absolute $A$ large enough that
$$
             \theta^T\le b^{-12},\qquad (1-4^{-4})^T\le b^{-12},
                         \qquad \theta=1-4^{-4}/2 .
$$
Use any coupling obeying the identical-exterior rule through time $T$. For $T\le t\le2T$ let $\mathcal G_t$ be the event that both fields are good at every site of $\mathcal A$ at all integer times from $T$ through $t$. A bad site has $Y_x\ge1/P$. The pointwise estimate (5), Markov and a union bound give
$$
                \Pr(\mathcal G_{2T}^c)\le P(1+T)^5/b .               \tag{2}
$$
This concerns the influence region only. In particular no factor $|\Lambda|$ occurs.

## 3. Contracting the chord distance

Between times $T$ and $2T$, on a selected block that can differ, first couple the two indicators of all-good output for that block, each with its correct conditional probability. If both indicators are one and both outside layers good, draw the pair by (6). Otherwise use the correct conditional laws given the indicators in any joining. Retain the identical-exterior rule. This constructs actual draws, including the unrestricted complement of the log chart.

Write $D_t=\mathcal D_\Lambda(U_t,U'_t)$. Conditional on the past in $\mathcal G_t$ and the translation, the contribution from unchanged sites to $\mathbb E[D_{t+1}\mathbf1_{\mathcal G_{t+1}}]$ costs at most their old sum. The contribution from a block is at most $P$ times its outside-layer sum, because for a block that can differ the new event requires both indicators one. Dropping all other new restrictions only increases this bound. Averaging the translation with (4) gives
$$
 \mathbb E[D_{t+1}\mathbf1_{\mathcal G_{t+1}}]
           \le(1-p+C P R p/L)\,\mathbb E[D_t\mathbf1_{\mathcal G_t}]
           \le\theta\,\mathbb E[D_t\mathbf1_{\mathcal G_t}].
$$
This is an estimate on a killed expectation. Conditioning the whole dynamics on the future success of the good event could change its kernels.

Since $D_T\le P(1+T)^4$, Cauchy on all free links of $\mathcal A$ yields
$$
     \mathbb E\left[\mathbf1_{\mathcal G_{2T}}
               \sum_e |U_{2T,e}-U'_{2T,e}|\right]
                        \le P(1+T)^4 b^{-6}.                        \tag{3}
$$

## 4. Exact matching and the root of the contraction

In the last $T$ steps use maximal couplings on all blocks. Until a block coupling fails, the sum of chord distances cannot increase. By the unrestricted TV estimate (7), the probability that $\mathcal G_{2T}$ holds but a coupling subsequently fails is at most $P(1+T)^5 b^{-5}$ by (3). A site can lie in the exterior of at most a polynomial number of selected blocks. For each site the probability of missing all final updates is $(1-p)^T\le b^{-12}$. A union bound over $\mathcal A$ suffices. If neither kind of failure occurs the two chains coincide at time $3T$.

On failure there are at most $|\mathcal A|$ disagreements. Thus for Hamming distance in final-cell variables, (2)–(3) give
$$
       \mathbb E\,d_{\rm Ham}(U_{3T},U'_{3T})
             \le P(1+T)^9/b \le b^{-1/2}.                           \tag{4}
$$
The last step follows on enlarging the original polynomial lower bound on $b$. Only a fixed number of polynomial factors has been used. There is no loss $P^T$ in (3) or (4).

For any bounded measurable $f$, write $\operatorname{osc}_1 f$ for its largest change on pairs differing at one site. Telescoping on sites gives a bound by this number times Hamming distance for any pair. Therefore (4) implies $\operatorname{osc}_1 K^{3T}f\le b^{-1/2}\operatorname{osc}_1 f$. Iterating on a fixed finite torus, for centered bounded $f$,
$$
       \|K^{3Tm} f\|_2\le|\Lambda|\, b^{-m/2}\operatorname{osc}_1 f.
$$
Bounded representatives suffice. Because $K$ is a positive self-adjoint operator, its spectral measure on such $f$ is supported in $[0,b^{-1/(6T)}]$, by sending $m\to\infty$. Density gives the statement on the entire centered subspace. For $b\ge e$ the upper endpoint is at most $\exp[-1/(6(A+1))]<1$, proving (1).

The polynomial improvement in (4) is important. A fixed contraction factor at $3T$ steps alone would have given a rate declining with $\log b$.

## 5. Consequences for local dynamics

For a fixed translation $\sigma$ let $\mathcal B_\sigma$ be its family of selected blocks. Write $E_B(f)=\mathbb E_\nu\operatorname{Var}(f\mid U_{B^c})$. Conditional independence and the product variance inequality give
$$
             \gamma\operatorname{Var}_\nu f
                 \le \mathbb E_\sigma\sum_{B\in\mathcal B_\sigma} E_B(f). \tag{5}
$$
In particular (5) controls simultaneous local resamplings with no hidden diameter dependent on $b$ at fixed $J$. The blocks are generally much larger than a single binary cell.

For single-link updates a rougher conclusion follows. In each block the conditional density has oscillation ratio at most $\exp(P b)$ relative to product Haar by bounded local costs and the normalized likelihood. The ratio of normalized densities is bounded from each side with the same allowance. Compare first to Haar, apply tensorization and then compare each conditional single-link variance back to $\nu$, using its infimum over functions omitting the chosen link. This yields
$$
 \operatorname{Var}_\nu f\le e^{Pb}\sum_e E_{\{e\}}(f),
       \qquad
 \operatorname{Var}_\nu f\le e^{Pb}\sum_e\mathbb E_\nu|\nabla_e f|^2 .   \tag{6}
$$
For the latter use the usual Poincaré inequality on a unit three-sphere and comparison in the block. Here $e$ ranges over free links, and the derivative statement initially uses smooth functions. This loses the uniform large-$b$ rate for single-link dynamics.

These two bounds with a possibly larger $P$ also hold before gauge fixing. Append the independent vertex rotations of [the simultaneous section](WILSON_PINNED_ENERGY.md#2-reference-and-local-comparison), assigned to cells by their finest positions. Product variance first conditions on them, then bounds the variance of the remaining mean by the sum of single-rotation variances using Jensen. Equivalently add their independent resampling to (5) with bounded multiplicity. A change of one free link changes only its counterpart at fixed rotations. A change of one rotation changes only links incident to that vertex on the levels where it occurs, at most $8J$ links. The squared gradient cost follows by the chain rule and bi-invariance. For single-link variances in the original variables, a conditional mean outside the affected set is unchanged by the rotation. Thus the energy of that rotation in the product representation is bounded by the original variance given the exterior of the affected set, by least squares. Compare the conditional law on that small set to product Haar as above. Incidence counts grow at most polynomially. This proves (6) in the full variables too.

These estimates address posterior relaxation on a prescribed small-curvature output. The unrestricted coarse marginal and its large-distance transfer spectrum require further arguments.

