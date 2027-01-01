# A local posterior map that can also be read in the other direction

27 December 2026 (New York) · Conditional proof for review · [Pinned principal blocks](WILSON_PINNED_WHITENING.md) · [First circuit](WILSON_LOCAL_POSTERIOR_CIRCUIT.md) · [Comparison of predictions](WILSON_BOX_PREDICTION_SANDWICH.md)

## 1. Two experiments

Use the hypotheses of [the raw-site estimate](WILSON_PINNED_WHITENING.md), including the actual sampled history. Take $h<N$ sufficiently high at a fixed physical $\delta>0$. Call $Y=U_h$ and let $\omega$ be one uniform coordinate at every cell of the stages below, assigned to a physical point as in [the local construction](WILSON_LOCAL_POSTERIOR_CIRCUIT.md). Use $\mathcal V=(Y,\omega)$ and the following two laws.

* Under $\mathsf A$, draw the actual marginal $Y$, take all the uniforms independent of each other and $Y$, and run the circuit with the **raw** groups of the pinned-site estimate to produce the finer fields, frames and tags. Write $\Psi_N(\mathcal V)$ for the resulting finest field.
* Under $\mathsf B$, draw the actual fine Wilson field and run the original stochastic forward history down to level $h$. Recover all raw groups and fill in $\omega$ using the local kernels in §2.

The radius for producing any output from $\mathcal V$ under $\mathsf A$ is at most $\delta$. Conversely under $\mathsf B$ any collection of variables $\mathcal V$ is generated from the actual fine field in its $\delta$ enlargement and independent randomness. The statement for collections uses the **same** forward noises throughout. In particular exterior outputs assembled together do not need to query the interior across a buffer of width $\delta$.

Let $C$ be a physical cube of radius $R$ and $\mathscr R_C$ the raw groups and the actual finer-level records with locations in $C$. Then, retaining **all** $Y$ in both experiments,
$$
 \boxed{\displaystyle
  \|\mathcal L_{\mathsf A}(Y,\mathscr R_C,\omega_C)
           -\mathcal L_{\mathsf B}(Y,\mathscr R_C,\omega_C)\|_{\rm TV}
       \le C_\delta(1+R)^4 e^{-c_\delta D_h/b_h^{80}} .}             \tag{1}
$$
The finest links in this comparison are $\Psi_N(\mathcal V)$ under $\mathsf A$ and the original Wilson links under $\mathsf B$. Neither an exact deterministic inverse nor independence of the recovered uniforms under $\mathsf B$ is claimed.

## 2. Reading the uniforms

Use (1) in the raw-site estimate in the proof of [the sixteen-stage construction](WILSON_SEED_CONDITIONING.md#3-sixteen-sampling-stages-for-one-step). Each cell output is now a group of $X$ coordinates, including the raw $z$ values themselves. For any realization of the earlier data $p$ in its deterministic parent list, write one cell's kernel as
$$
           X_{\rm cell}=T(p,\omega_{\rm cell}) .
$$
The list $p$ uses the lower field and earlier raw outputs in the indicated neighborhood. Its size and location are deterministic for each mesh. All spaces are standard Borel. Let $J(p,y,du)$ be a conditional kernel for the uniform $u$ given $p$ and $T(p,u)=y$ in this experiment. One may use regular disintegration with the $\mathsf A$ distribution of $p$ and define an arbitrary version elsewhere. Choose a probability kernel on the unit interval also on the exceptional values. There is no continuity or density requirement.

Under $\mathsf A$, given $Y$ and the complete list of raw outputs, the uniforms have the product of these cellwise conditional laws. In fact for fixed parents the equality of kernels, almost surely on those parents, is
$$
    du\,\delta_{T(p,u)}(dy)
       =\mathcal L(T(p,u)\mid p)(dy)\,J(p,y,du).
$$
Apply this successively in the acyclic generation order. Later maps use the old uniforms only through their raw outputs. In particular fixing a later output does not impose a further constraint given all those raw values. This proves the product assertion by iterated integration. It includes discrete tags and kernels with atoms.

Under $\mathsf B$ compute $z$ by (T5) from the gauge-fixed links, the frames by the chosen block trees, and take the realized step tags. The logarithm cut has probability zero, and it is harmless to define a version there. For each cell apply the same $J$ to its true parent values and its true raw output, using independent fresh randomness for these draws. This gives the stipulated local kernel. It avoids inverting the global matrix $S$ of (2) in the whitening argument. That matrix was used only to **prove** the conditional estimate for the raw groups.

## 3. Read radii and total variation

Use the step distances from [the first circuit](WILSON_LOCAL_POSTERIOR_CIRCUIT.md#3-costs-across-the-entire-history), reducing $c_0$ by a fixed factor if necessary. The forward history and recovery of $X$ require per-step radii at most $\mathcal L_{b_i}/D_{i-1}$. Their sum over $i>h$ tends to zero uniformly with $h$. The additional read cost for $J$ at step $i$ is at most $10 d_i/D_{i-1}$, including the cell and its parents. No reverse computation of an earlier uniform is involved. Thus, taking $h$ sufficiently large and $c_0$ sufficiently small, both claimed bounds are at most $\delta$. The same holds when a group is assigned to a cell by the location of its coarse site, with polylogarithmic reconstruction halos included.

Under $\mathsf A$ keep the raw variables as outputs of the sixteen-stage kernels. The polynomial factor $(1+d_i)^4$ from the raw-site estimate is absorbed in the summation of [the all-level comparison](WILSON_LOCAL_POSTERIOR_CIRCUIT.md#3-costs-across-the-entire-history). Keep all of $Y$, and all raw, frame, tag and field entries in $C$ enlarged by $2\delta$ so as to include every read of the kernels $J$ requested on $C$. Before reading uniforms this gives (1) with the enlarged volume factor. Now apply the same product of local $J$ kernels to the two records and discard unused variables. This proves (1). At no point is an inverse map evaluated on two approximately equal real numbers and declared to agree.

The local comparison is uniform in the upper depth. With $h$ fixed it has an additive error. To make this error vanish in a later application we explicitly take $h$ arbitrarily high after passing to the fine limits.
