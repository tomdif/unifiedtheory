# Keeping the discarded factors of a marked step

23 December 2026 AST · Research proof for review · [Insertion calculation](WILSON_SYM27_INSERTIONS.md) · [Marked flow](WILSON_SYM27_MARKED_FLOW.md) · [Rectangular norm](WILSON_SYM27_RECTANGLES.md)

## 1. Which variables to keep

Use the main construction of §§2–6 of the marked flow under its stated analytic and counting hypotheses. Write $b=b_i$, $b_+=b_{i+1}$, $x_i=b_i+O(1)$. Prescribe $D>1$ and use higher accuracy, for example $10D+20$, for the main construction including the grade cutoff. Fix all its multiples of $b$ before $\lambda,H$ of the rectangular norm.

In (4) of the marked flow keep a record for each retained label $P$. Replace $z_P$ by a nonnegative kernel of that mass, written $z_P d\chi_P$ for positive mass. There are no extra variables at initialization. Define the kernels recursively.

* In a new component $C$ keep the vectors $Y$ on its entire reading set $S_C$, including the dummy vectors, the separate physical links selected by the large-displacement split, and the records of every old label in the component. Use the marginal on $S_C$ of the restricted compact law on $D_C=B_R(S_C)$ in §3 of the insertion calculation. Multiply by all local factors of that component, using the old kernels at the reconstructed input links. The mass is exactly the earlier component integral since old record factors integrate to their masses.
* For a retained $C$ apply also the numerical single-label multiplier in (9) of the [gas proof](WILSON_SYM27_GRADED_GAS.md#3-exclusions-against-fixed-retained-components). This leaves its conditional record distribution unchanged. A free $C$ uses its kernel before such multipliers. Zero masses contribute the zero measure.
* Include a copy of $C$ and its record in the local data at every cell of $S_C$. This is a convention for reading a **single** integration variable. The old label and record at any fine cell can be read at its projection, since the projection of its footprint belongs to the new reading set.

For fixed admissible $V,\Gamma'$ and retained family with records use the following probability law $\mathbb P$ for the remaining variables. Choose the compatible free gas avoiding the retained labels with the activities and records just described. On the complement of
$$
                  S=\bigcup_{\text{retained and free } C}S_C
$$
sample the **global** compact law $\mu_O$ of (6) of the [compact calculation](WILSON_SYM27_COMPACT_REFERENCE.md#4-a-reference-with-a-specified-output-mask), conditioned on the recorded vectors on $S$. Reconstruct the input $U$ from $\bar U$, $Y$ and the separate physical links in the rooted tree gauge. Read the old families from the components. This is a system of the kind used in [the log integral estimate](WILSON_SYM27_DECORATED_GAS.md). In (1) there one can take $s=\delta/4$ for large $b$ by (7) of the gas proof, with $\delta$ the grade parameter. Use §6.3 of the marked flow for the covering and diameter bounds.

A gauge on the output roots lifts to the constant gauge on each input cell. The vectors, including dummy vectors, transform by the corresponding adjoint rotations, the exceptional links by endpoint transformations, and earlier records recursively by the induced transformations. Haar, radial cutoffs, the compact potential and all the physical tests have the resulting covariance. Taking marginals and conditioning commute with those transformations. The priority comparisons below group all vectors of a cell. Thus the kernel construction and the scalar corrections are equivariant by induction. The elementary tree change of variables takes product Haar into the free links and independent Haar gauges at nonroot vertices. To recover the unfixed input restore these independent gauges, acting on the records too. Their integration has unit mass, and the face tests are invariant.

## 2. The exact log multiplier

Denote the additional input log interaction on the extended variables by $U_i^{\rm err}$. Compare the original integrand, including this interaction, with the calculation using independent component integrals, before processing the free logarithm in §5 of the marked flow. Use
$$
                  L_i^N=b\mathcal B_i^N+D_i^N+F_i^{\#,N}
$$
in the notation of the insertion proof. The missing log multiplier under $\mathbb P$ is
$$
 \begin{split}
 \Delta={}&U_i^{\rm err}
        -(L_i-L_i^N)+b(\mathcal B_{i+1}-\mathcal B_{i+1}^N)\\
   &-b\left(\sum_{\rm deleted}q_x^N+
                         \sum_{\rm deleted} l_h^N\cdot t Y_h\right)\\
   &-E_{\rm norm}+\sum_x e_x
       +\log\frac{p_{\mu_O,S}(Y_S)}
                 {\prod_C p_{\mu_{O,D_C},S_C}(Y_{S_C})}.              \tag{1}
 \end{split}
$$
Here $t=b^{-1/2}$, $e_x$ is from (8) of the compact calculation and the action differences use the same physical fields and masks. The last line uses **compact marginal** densities before multiplying by the insertions. Their common single-site factors cancel, and we use the continuous versions after cancellation. There is no division by an exceptional-link density or by an old label weight.

To check the signs, in (2) of the insertion proof substitute (7) of the compact calculation. The scalar exponent outside the normalized vector law becomes $-b\mathcal B_{i+1}-D^N(\bar U)+\log Z_O$. The leading terms of $-\Psi_O-\Xi$ give $-b(\mathcal B_i^N+\alpha W-\mathcal B_{i+1}^N)$. Their sum contains the extra $-b(\mathcal B_{i+1}-\mathcal B_{i+1}^N)$, explaining the plus sign in (1). The input needs the negative of its action difference. Deletions from $\Xi$ must also be restored with a minus sign. Splitting the global compact law into its marginal on $S$ and the conditional complement gives the last quotient since the latter conditional is kept exactly.

Consequently the additional multiplier at fixed retained output is
$$
                             \mathbb E_{\mathbb P} e^\Delta .         \tag{2}
$$
The identity holds on the support of the component measures. Their local tests ensure admissibility of the input there for every remaining displacement in the allowed ball by the margin in the quiet test. The identity preserves zero summands since the compact marginal replacement has positive finite density ratio after the common factors cancel.

## 3. Local versions of each fresh term

We show that $\Delta-U_i^{\rm err}$ admits a sum of terms $h_B$ reading only the records, output data and hidden vectors on $B$, with
$$
       \sup_v\sum_{B\ni v}(1+|B|)e^{1.7\lambda d_B}
                              \|h_B\|_\infty\le e^{-3D b}.            \tag{3}
$$
Here $d_B$ is capped diameter in output cells. Take $\lambda$ sufficiently small after fixing all other constants. It suffices to give per anchor finitely many local terms of size $O(e^{-6D b})$ and radius $C b$, and streams indexed by $j\ge C' b$ with radii $C b+C j$ and size $C b^p e^{-c j}$, starting far enough out that $c C'>6D$. Increase the truncation multiples when necessary in the order of §6 of the marked flow. Polynomial costs from the balls and slots can then be absorbed.

### 3.1 Action tails and local deletions

At a fixed base telescope the cutoff in each action difference in (1) from $N$ to infinity. The charged word estimate for ordinary terms, the distance taper estimate and the consecutive-clamp comparison for $f^\#$ give $C b^p e^{-c j}$ at radius $C j$ in the physical variables. The clamp uses the largest allowed cube up to $j$ and never moves links in an actual decision. The limit uses the periodic lift even after a cube winds in a shorter direction. To read $U$ add the finite data radius of $\bar U$ and the records at projected cells. The deleted terms in (1) are local at their anchors and exponentially small there by (3) of the insertion calculation and the stationarity estimates following it. A deleted $l_h^N$ is paired with a bounded $tY_h$.

### 3.2 Compact normalization

Use the anchored decomposition in §5 of the compact calculation for $E_{\rm norm}$. Add the two incidences of every chosen finite signed transfer so their sum is exactly zero. Choose the local $e_x$ by freezing the vector exterior of a radius-$N$ ball about the anchor, using the three interpolations there, and making the stated finite cuts in other anchored terms. Retain this only at distances at most $N$ from the output marks. The finite value dropped farther away is $O(b^p e^{-cN})$ at every base by that proof.

Keep the regular law in (6) there at its **fixed original cutoff** when passing from the local normalization back to the exact one. Increase only the radius of the active ball, from $N$ onward. For each interpolated expectation the error against the global expectation at radius $j$ is $C b^p e^{-c j}$ by the weighted covariance and moment calculation there. This applies to balls that already contain complete coordinate circles. Every remaining frozen site is still farther than $j$. One can start the telescope at $j=C_2 N$ larger than the full dependence radius of the anchored integrand. The first change then costs $C b^p e^{-cN}$ by that same comparison at $N$. For larger balls all data of a varying term are in their $C N$ collar. The other output word, taper and clamp tails use §3.1. No replacement of a cover determinant by a torus determinant is made outside the anchored difference. The full-size ball gives exactly the actual torus expectation, including all winding effects.

### 3.3 The density quotient

Give each cell of the torus an independent continuous uniform priority. Factor numerator and denominator of (1) by their conditional marginal densities in increasing priority, grouping the vectors at each cell. Use the same priorities in the different components. Average the resulting **log identity** over the priorities. No ordering variable remains in a record.

For $v\in S_C$ compare the one-cell log densities at its recorded value, conditioning respectively on all preceding pins in $S$ and just the preceding pins in $S_C$. In the second law also freeze the exterior of $D_C$ at zero. At radius $j$ freeze in addition the exterior of $B_j(v)$ in each law, ignoring preceding pins there. At $j=R$ the difference is exactly zero. Indeed $B_R(v)\subset D_C$ and the ball sees no other component. For $j\ge R$ changing the radius by one costs at most $C b e^{-c j}$ in each one-cell log density by (7) of the [marginal comparison](WILSON_SYM27_LOCAL_SAMPLING.md#3-from-an-oscillation-to-a-density-ratio). It is a change between freezing, fixing and integrating remote vectors with the same interior pins. This holds even at very unlikely recorded values. At the final radius we have the required difference.

Each increment is computed on $B_{j+1}(v)$ with the regular data collar. Membership in $S_C,D_C$ follows from the record. Comparisons with earlier pins use only the priorities in this ball. Their average thus has a common local formula. At $v\notin S$ give every increment zero. This proves (3) for the last term, choosing $R$ with the indicated accuracy. The diameter of a long retained component is not charged to every raw discrepancy along it.

### 3.4 Extension and common bounds

During comparisons it can be convenient to replace just some of the identical record copies. Use each formula on its support with a fixed convention for inconsistent data, for instance zero whenever its local reading is undefined. Clip the scalar function at the stated common envelope. On actual inputs no clipping changes the value. This defines bounded measurable interactions on the product variables needed by the compact comparison. The same device applies to the earlier $U_i^{\rm err}$ term by term. It avoids deciding whether arbitrary boundary data extend to a globally admissible torus. The common envelopes, tests and clipping are gauge invariant. One can use sums of increment bounds as numerical envelopes even when on a particular torus a telescope has already terminated.

## 4. Costs after summing the free choices

The free logarithm before including (2) is exactly that of the gas proof. In §5 of the marked flow keep the following remaining terms as signed log functions on the output, with signs given by the actual log weight minus the part included in the main representation.

1. Keep (3) of the gas proof at grades $j>K$ with its exact exclusion indicator. Retain also the regraded quadratic singletons with $2k>K$.
2. At sites farther than $L_k b$ from $\Gamma'$ keep $l_{x,k}+(s_{i,k})_x^\#$ of (9) of the marked flow. The other sites have their corrections already accounted for by nonnegative optional interactions and the numerical multipliers.
3. Keep no further error for contact rearrangement or subtraction at the identity in (7) there. Both are exact identities.

These terms, denoted by $J_{\rm out}$, have a local decomposition satisfying
$$
                    {\cal E}_{b_+}(J_{\rm out})\le e^{-2D b}.        \tag{4}
$$
Indeed the second item has fixed radius times $b$ and the chosen high precision at every site. The quadratic tails have the same property by $2r_k\ge\delta K$ and the high grade choice. For the other log terms distribute each coefficient uniformly over the sites of its union of readings, grouping at each site by total grade $j$. The absolute sum at that site is at most $e^{-\delta x_{i+1}j}$ by (7) of the gas proof. The reads, tests for contact with the retained family, and required data neighborhoods lie in a ball of radius $C_\infty' b j$, by §6 of the marked flow. Give the term that entire ball, promoting an axis to full when its width exceeds the cap. Its capped diameter is at most $2 C_\infty' b j+2$. Taking $\lambda$ small in terms of $\delta,C_\infty'$ and using $\delta K>10D$ proves (4) with room for polynomial counts. Grouping is absolutely convergent even for repeated components in the logarithm.

At initialization the difference between the exact action and the finite-range initial construction in §3 of the marked flow is just a taper or action tail with the appropriate sign. Its decomposition follows from §3.1 at the same accuracy. In particular the initial extended interaction can have $\mathcal E_{b_0}\le e^{-D x_0}$.

