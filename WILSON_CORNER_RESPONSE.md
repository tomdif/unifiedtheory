# A frozen corner test for the Wave 15 overlap calculation

23 December 2026 · [Gemini's report](mass_gap_swarm_20261221/route_f_formal_comp/WAVE15_B44_W2_CHASM_LAB.md) · [Original log, lines 99–106](mass_gap_swarm_20261221/route_f_formal_comp/wave15_b44_lab.log#L99) · [Replay with Route F's C source](scripts/wilson_corner_route_f.py) · [Results](data/wilson_corner_route_f.json) · [Weak-coupling theorem](WILSON_OVERLAP_RAMP.md)

**Material numerical discrepancy.** At $L=4$, $b=1.20$ and exactly the Wave 15 boundary `CHAMP5_EXT`, the following scalar test gives **$1.10764\pm0.00160$**, using the original Wave 15 C source, with the factor $\sqrt7/4$ included. At $b=1.18$ it gives $1.07911\pm0.00155$. The same test at $1.15$ gives $1.03281\pm0.00220$. The conjectured uniform contraction through $1.20$ is in conflict with these estimates. These are statistical estimates of a rigorous lower-bound functional. Their reported errors do not certify a counterexample by interval arithmetic.

## 1. An explicit test requiring only two expectations

Use the even corner $v=(L-1,0,0,L-1)$. The eight spokes $U_a$ are oriented from odd site to $v$, ordered $+0,-0,+1,-1,+2,-2,+3,-3$ as in Wave 15. Write $X_{ab}=U_a U_b^\dagger$. On the 18 cut pairs of that corner, in the following exact order, take the indicated integers.

| $ab$ | 02 | 03 | 04 | 05 | 06 | 07 | 13 | 15 | 16 | 25 | 26 | 34 | 35 | 36 | 37 | 46 | 56 | 57 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| $z_{ab}$ | −1 | −5 | −2 | −4 | −2 | −4 | 1 | −4 | 4 | 3 | 2 | 3 | −5 | 4 | −4 | 1 | 5 | 1 |

Set $u=z/\sqrt{205}$, so $\|u\|_2=1$. The boundary at **every** star has $W_{ab}=\sigma_{ab} I$, where $\sigma_{ab}=-1$ on $02,05,07,26,56$ and $+1$ on other cut pairs. For any fixed imaginary unit $T$ put
$$
    F=\sum u_{ab}\langle T,\operatorname{Im} X_{ab}\rangle,\qquad
    W_{ab}(s)=\sigma_{ab}\exp(s\,\sigma_{ab} u_{ab}T)
$$
on the 18 pairs, leaving every other input fixed. The input speed is one. The derivative of the log weight is $bF$ since the two signs cancel. The mean of $F$ vanishes by global conjugation. Every endpoint of the 18 pairs lies outside the strictly interior odd gauge group. These functions are therefore well-defined on the quotient.

This input can even be realized by ordinary exterior links. At an external opposite even star displaced outside the cube in one coordinate, all its cut pairs use the unique inward spoke in that coordinate. The requested products thus form a star graph. If outside in two coordinates there is only one incident cut pair. No other external even site meets a cut plaquette. Assign the common spoke arbitrarily and set the other spokes by the prescribed products. Distinct exterior stars have disjoint links. The construction applies on sufficiently large tori without wrap identifications.

Let $g_a$ be the three-vector derivative of $F$ under $U_a\mapsto U_a\exp(X_a)$, and let $O$ swap opposite spokes. For the full corner-pair metric set
$$
 d_F=\sum_{a,c} (7I-O)_{ac}\,g_a\cdot g_c/48,\qquad
 A=\mathbb E d_F,\qquad B=\mathbb E F^2 .
$$
Indeed the tangent metric is the graph energy $\sum_{a<b,\ a/2\ne b/2}|X_a-X_b|^2$ with integer axis indices. Its Laplacian has eigenvalues $6$ on opposite differences and $8$ on axis-constant zero-mean vectors. The gradient sums to zero by the even gauge symmetry. This gives exactly the displayed inverse quadratic form. Since $F$ is invariant under interior odd gauges, the dual norm is the same on the quotient.

For the coefficient of [Wave 17, §1](mass_gap_swarm_20261221/route_c_crossover/WAVE17_BL4_SCALING_AND_R0_MODES.md) one necessarily has
$$
 \boxed{\displaystyle \theta\ge
       b\frac{\sqrt{2L-1}}L\,\frac B{\sqrt A}.}                       \tag{1}
$$
The derivative of the expected observable is $bB$ by differentiating the normalized finite integral. Couple nearby output laws and apply Cauchy to the first variation of $F$. The Taylor remainder is bounded by a constant times the squared distance on this compact space, so vanishes after division by the parameter increment in any Lipschitz coupling. Equivalently use the eight-spoke quotient by its common right rotation, which is smoothly embedded by the 24 pair coordinates. Other stars can only increase the full norm. Gauge optimization leaves $F$ unchanged. The same argument works for chords via the infinitesimal metric. This proves (1) without a projection onto any preselected variational sector.

For $L=4$, $b=6/5$, exclusion thus follows from **$63 B^2>100 A$**. The reported values are $A\simeq0.38023$ and $B\simeq0.86050$, leaving about $0.086$ in $(63/100)B^2-A$. An exact proof needs control of the expectations. The algebraic comparison alone cannot supply that control.

## 2. Reproduction with the Wave 15 kernel

The [driver](scripts/wilson_corner_route_f.py) compiles the original [C source](mass_gap_swarm_20261221/route_f_formal_comp/_wave15_b44_kernel.c) in a temporary directory. It calls the original Python geometry and exterior functions and passes exactly the three color components of $F$ to the kernel. The returned centered covariance has the sample mean product added back, since the population means are exactly zero. The contraction of the sample boundary mean against the signed coefficients is checked against the sample mean of $F$ independently. Both moments are averaged over the three color directions by conjugation symmetry.

Run on the original Mac from the repository root.

~~~sh
python3 -B scripts/wilson_corner_route_f.py --beta 1.2 1.18 1.12 1.1 1.15
~~~

Each point uses 16 new chains with 512 warmup sweeps, 4096 records, one heat bath and one overrelaxation per sweep. Starts alternate between Haar and identity. The [record](data/wilson_corner_route_f.json) includes chain-level values and the kernel source hash. The errors below are between-chain standard errors from the first-order expansion of $B/\sqrt A$ around its sample means. They assume adequate equilibration and independent chains. They do not bound initialization or other systematic errors.

| $b$ | $A$ | $B$ | Score (1) | Standard error |
|---:|---:|---:|---:|---:|
| 1.10 | 0.36892 | 0.79714 | 0.95488 | 0.00162 |
| 1.12 | 0.37115 | 0.81135 | 0.98660 | 0.00294 |
| 1.15 | 0.37443 | 0.83084 | 1.03281 | 0.00220 |
| 1.18 | 0.37788 | 0.84991 | 1.07911 | 0.00155 |
| 1.20 | 0.38023 | 0.86050 | 1.10764 | 0.00160 |

## 3. How the direction was found

An [independent heat bath](scripts/wilson_corner_sampler.cpp) samples the entire block including its interior interactions. Its staple routines check the energy change against recomputing the entire action. It records the eight spokes and the six opposite products on interior faces per corner. The [analysis](scripts/wilson_corner_response.py) uses exact conjugation averaging. The same formulas work for $L=6$ where many more internal gauge freedoms occur.

For any two oriented pairs $p=ab,q=cd$ put $G_{ac}=\langle U_a,U_c\rangle$. The per-color covariance is the expectation of $\operatorname{Im}X_p\cdot\operatorname{Im}X_q/3$. The gradient Gram entry is the expectation of
$$
 \frac{(e_a-e_b)^T(7I-O)(e_c-e_d)}{144}
           \left(2G_{ac}G_{bd}+2G_{ad}G_{bc}-G_{ab}G_{cd}\right).
$$
To obtain it, differentiate a pair by $\operatorname{Im}(U_a X U_b^\dagger)$ and the opposite derivative at $b$. Contract over an orthonormal imaginary basis for $X$ and over output colors. Quaternion multiplication gives the expression in parentheses. The script checks this identity against the direct derivatives. The six partner pairs are on distinct neighboring stars and their diagonal dual entries are $(7/24)(1-\mathbb E|\operatorname{Im}X|^2/3)$. The input perturbations in these tests still use only the 18 cut pairs of one corner.

We searched the training data separately for linear combinations of the 18 cut pairs, all 28 pairs including opposite directions, and the extended 34 products. For a chosen feature direction $f$ and a unit input direction $h$ with signs absorbed, replace $B$ in (1) by the covariance $f^T C h$ and $A$ by the gradient form of $f$. The singular vectors of the covariance after whitening the output gradient form optimize this finite problem. Freeze both vectors from chains 0–7 before evaluating chains 8–15. For the specified corner the results at $b=1.20$ were

| Side | Cut only | All 28 | With six neighbors |
|---:|---:|---:|---:|
| [4](data/wilson_corner_L4.json) | 1.11446 ± 0.00185 | 1.15390 ± 0.00164 | 1.16656 ± 0.00166 |
| [6](data/wilson_corner_L6.json) | 0.92995 ± 0.00244 | 0.96259 ± 0.00239 | 0.97275 ± 0.00233 |

These exploratory errors do not correct for comparing multiple corners and features. The integer direction in §1 was rounded from the trained input direction. Its validation in §2 was on fresh simulations, with all choices frozen.

## 4. What the original result tests

In [the Wave 15 basis construction](mass_gap_swarm_20261221/route_f_formal_comp/wave15_b44_lab.py#L1149), the local corner sector includes seven lifted directions per color at the first maximally frustrated corner. That is a proper subspace of even the 18 cut-pair functions. Optimizing a variational lower bound on a subspace cannot yield an upper bound on the unrestricted response. Sampling a finite list of exteriors also leaves the supremum open. At $b=1.20$ the original log itself reports $0.9870$ combined, $1.016$ corner, $1.0594$ all-chain U-statistic. Different held-out optimizers and noise can give such an ordering.

The [cross-validation routine](mass_gap_swarm_20261221/route_f_formal_comp/wave15_b44_lab.py#L1500) divides by a random measured denominator and uses overlapping training sets across folds. Independence of each held-out pair from its own training set does not make that ratio unbiased or the folds independent. The ordinary finite-sample covariance correction also does not cancel autocorrelations within each Markov chain. These issues are separate from the missing variational directions.

The [nine Lean results in SwarmWave15](mass_gap_swarm_20261221/route_f_formal_comp/SwarmWave15.lean#L1059) concern truncation algebra, combinatorics, marginal estimates and analytic inequalities. None certifies an upper bound on these two sampled moments or the supremum over boundary conditions. Failure of this sufficient contraction test would leave the underlying mass-gap question open.

## 5. Seven-star test and independent validation

The two-link functions have a further limitation. The optimizing observable may be nonlinear in each star, and the input may be spread over many stars. The following test uses the same exterior. The six even neighbors of $v$ lie opposite it on interior faces. Each is strictly inside in two coordinates and on the boundary in the other two. None of its spokes can terminate at a strictly interior odd vertex. All seven sets of 28 two-spoke products are therefore available. The input has $18+6\cdot11=84$ cut pairs and can be realized as in §1.

At the corner add a vector function
$$
    P=\sum_{p=1}^{28}\left(a_p+\sum_{q=1}^{28} w_{pq}\tau(X_q)\right)
                                         \operatorname{Im}X_p .
$$
Use a linear combination of $P$ and the 196 pair vectors on the seven stars, projected on a fixed color, for the output $F$. For the score $G$ use a unit linear combination of the corresponding 84 input imaginary components in that color, with boundary signs absorbed in the input tangent. Conjugation still gives zero expectations. Use (1) with $B=\mathbb E FG$ and $A$ the sum of the seven inverse metric gradient energies. The independent right rotations of the stars explain the direct sum. The corresponding test at either size needs just **two scalar expectations**.

The [polynomial training script](scripts/wilson_corner_polynomial.py) uses the $L=6$ training data of §3. It fits the 812 functions at the corner together with six neighbor products, retaining the 812 coefficients of the regularization $0.001$ for $P$. The [seven-star script](scripts/wilson_corner_cluster.py) adds $P$ as a single column to the 196 pair functions. At both sizes the new weights for these 197 outputs and the 84 inputs were trained on eight new chains at $b=1.20$. In both calculations the regularizer is added to the gradient matrix only when selecting a direction. The evaluation uses the unregularized form. The [polynomial coefficients](data/wilson_corner_polynomial.json), [side four model](data/wilson_corner_cluster_L4.json) and [side six model](data/wilson_corner_cluster_L6.json) completely specify the two tests. The final column in each output vector multiplies $P$. The positions marked by the column list in the input vector have the 84 coefficients, and the rest are zero.

For the final comparison, the [validation driver](scripts/wilson_corner_validate.py) takes those coefficients as fixed, generates **new, independent runs** at every point and evaluates derivatives directly in all 168 right-spoke coordinates. This avoids reusing the training code's gradient Gram identity. Central differences on eight random seven-star configurations agree in the mean energy within $3\cdot10^{-11}$. No maximization is performed on any of the data in the following table. Each entry uses 16 chains with 768 warmup sweeps and 8192 measurements per chain. Standard errors use the same between-chain procedure as §2. The last two columns show splits by initial state.

| Side | $b$ | Score | Standard error | Haar start | Identity start |
|---:|---:|---:|---:|---:|---:|
| 4 | 1.00 | 0.86206 | 0.00113 | 0.86147 | 0.86265 |
| 4 | 1.05 | 0.94578 | 0.00095 | 0.94682 | 0.94475 |
| 4 | 1.08 | 0.99345 | 0.00128 | 0.99168 | 0.99522 |
| 4 | 1.10 | **1.02819** | 0.00141 | 1.02936 | 1.02703 |
| 4 | 1.18 | **1.16987** | 0.00121 | 1.17036 | 1.16938 |
| 4 | 1.20 | **1.20610** | 0.00184 | 1.20928 | 1.20292 |
| 6 | 1.18 | 0.97761 | 0.00143 | 0.97995 | 0.97527 |
| 6 | 1.20 | **1.00622** | 0.00191 | 1.00370 | 1.00874 |
| 6 | 1.25 | **1.08573** | 0.00118 | 1.08629 | 1.08516 |

Run the frozen validation from the root with

~~~sh
python3 -B scripts/wilson_corner_validate.py
~~~

The [validation record](data/wilson_corner_validation.json) contains model hashes, seeds, scalar moments, checks and individual chain results. The close side-six result at 1.20 deserves particular caution about systematic errors. Scores below one in a restricted test do not prove contraction. The side-four scores at 1.18 and 1.20 are far above one by this test and cannot support using the reported $2.30\to1.18$ coupling estimate by itself. In addition, a comparison of the blocked law with the Wilson reference would be needed even for an exact scalar running coefficient.

### Reproducing the separate training data

Use a temporary folder per run, name the files 0.bin through 15.bin, and compile scripts/wilson_corner_sampler.cpp with C++17 and optimization. Its arguments in order are side, $b$, exterior name, seed, warmup count, records, sweeps per record, identity-start bit, file name, and optionally the word cluster. Use the exterior name champ, $b=1.20$, one sweep per record and identity-start bit equal to the chain index modulo two. The four training runs used the following parameters, with index $i=0,\ldots,15$.

| Data | Seed | Warmup | Records | Last argument |
|---|---:|---:|---:|---|
| Side 4 pairs | $4091039+13 i$ | 512 | 8192 | omit |
| Side 6 pairs and polynomial | $6091039+17 i$ | 500 | 4096 | omit |
| Side 4 cluster | $210011+1597 i$ | 500 | 8192 | cluster |
| Side 6 cluster | $900109+1481 i$ | 500 | 8192 | cluster |

Apply scripts/wilson_corner_response.py to each pairs folder with the corresponding --L value. Apply scripts/wilson_corner_polynomial.py to the side six pairs folder with --ridge .01 .001 .0001 .1. Apply scripts/wilson_corner_cluster.py to each cluster folder with the polynomial JSON as the second argument and the corresponding --L value. Ordinary Monte Carlo and floating point linear algebra are used for these selections. Signs of singular vectors may vary across systems.


## 6. Side six with the original Wave 16 kernel

The [Wave 16 log](mass_gap_swarm_20261221/route_f_formal_comp/wave16_b64_lab.log#L48) reports $0.9752\pm0.0122$ on CHAMP5_EXT at $b=1.30$, with a fitted crossing at $1.3177\pm0.0077$. The exact same 18 integers as in §1, at $(5,0,0,5)$, give the following [independent observations](data/wilson_corner_route_f_L6.json) using the original [Wave 16 C code](mass_gap_swarm_20261221/route_f_formal_comp/_wave16_b64_kernel.c). All entries include the multiplier $\sqrt{11}/6$ in the score.

| $b$ | $A$ | $B$ | Score (1) | Standard error |
|---:|---:|---:|---:|---:|
| 1.20 | 0.38073 | 0.86296 | 0.92770 | 0.00277 |
| 1.25 | 0.38520 | 0.89224 | 0.99333 | 0.00279 |
| 1.30 | 0.39044 | 0.92512 | **1.06392** | 0.00251 |

The larger independently tested space in §5 already exceeds one at $1.25$. These estimates challenge the interpretation of the fitted crossing as a uniform threshold. They provide no rigorous threshold for side six.

~~~sh
python3 -B scripts/wilson_corner_route_f.py --L 6 --beta 1.30 1.25 1.20 --warm 500 --records 2048 --workers 2 --seed 3114403
~~~

