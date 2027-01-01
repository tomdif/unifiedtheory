# Joint laws of separated Wilson link records

[Progress](WILSON_MASS_GAP_PROGRESS.md) · [Single insertion estimate](WILSON_THRESHOLD_INSERTION.md) · [Nearby sparse links](WILSON_SPARSE_LINKS.md) · [Checks](scripts/wilson_separated_records.py) · [Record](data/wilson_separated_records.json)

## 1. Results

Work at a fixed physical period on the prescribed reference cubes. Use the assumptions of [the single insertion argument §§1–4](WILSON_THRESHOLD_INSERTION.md#1-result-and-inputs), including its finite chessboard root estimate (6). This is a conditional analytic argument. It uses neither a changed calendar nor an upper bound on any susceptibility. A pairwise covariance estimate alone would be insufficient.

Place $m$ records $X_i$ at arbitrary bases of pairwise periodic sup distance at least $R\ge n^\eta$ in ticks for some fixed $\eta>0$. Each record consists of **all link matrices** on a fixed finite stencil, with finitely many allowed shapes. Translations, axis permutations and reversals are allowed. Let $P$ be the joint law and $\Pi$ the product of its actual one-record marginals. Put
$$
             \rho=n^{o(1)}R^{-25/8}.
$$
Here and below a common factor bounded by $C_\epsilon n^\epsilon$ for every $\epsilon>0$ can be enlarged. Use total variation tested against functions of modulus at most one. Then
$$
 \boxed{\displaystyle \|P-\Pi\|_{\rm TV}
            \le (1+\rho)^m-1-m\rho .}                             \tag{1}
$$
In particular $m\le n^{-c}R^{25/8}$ for any fixed $c>0$ suffices for convergence to zero. No restriction on the number of discontinuities, input precision or complexity of a bounded test of the records is involved.

If each record is reduced to a bit $B_i$ with marginal probability $p_i\in(0,1)$, use the corresponding laws $P_B,\Pi_B$. There is an improved bound
$$
 \boxed{\displaystyle
 \int\left|\frac{dP_B}{d\Pi_B}-1\right|^2\,d\Pi_B
       \le e^a-1-a,\qquad
        a=\rho^2\sum_i\frac1{p_i(1-p_i)} .}                       \tag{2}
$$
For individual plaquette thresholds in a compact subset of $(0,\infty)$ in scaled units, the probabilities are uniformly interior by [the Gaussian one-face limit](WILSON_COUNT_BANDS.md#2-a-uniform-estimate-for-two-indicator-entries). Only the direct box calculation of that section is needed. Thus $m\le n^{-c}R^{25/4}$ suffices even for an arbitrary test of the entire bit string. The thresholds may differ.

**Examples.** Take a four-dimensional array at spacing comparable to $n^\gamma$, restricted if desired to a slab leaving a fixed fraction of the period free. Such an array can have order $n^{4(1-\gamma)}$ entries. The thresholds for convergence are $\gamma>32/57$ for whole link stencils and $\gamma>16/41$ for bits of uniformly interior probability. These permit respectively just under $n^{100/57}$ and $n^{100/41}$ records. On a three-dimensional array in one slice the corresponding conditions are $\gamma>24/49$ and $\gamma>12/37$.

## 2. A product bound with no prescribed alignment

Let $A_i$ be real gauge-invariant readings on fixed stencils with uniform bound one. First condition each reading on all links outside its own stencil. Call the resulting smooth local function $D_i$, and let $H_i=D_i-\mathbb E D_i$. Enlarged stencils are disjoint. The replacement preserves all mixed moments using each reading at most once. We claim uniformly for any nonempty subset $S$ that
$$
      \left|\mathbb E\prod_{i\in S} H_i\right|\le\rho^{|S|}.       \tag{3}
$$
We use two facts about the individual functions.

* A centered function $H_i$ and each of its coordinate motions has chessboard root at most $n^{o(1)}d^{-25/8}$ on the centered tiling at every admissible side $d=D_N/D_l\ge n^{\eta/2}$ with $l\ge\mathrm{ref}(3)$. This is precisely [the insertion estimate (6)](WILSON_THRESHOLD_INSERTION.md#4-uniform-choices-of-levels-and-placements).
* Each fixed number of ordinary derivatives of $D_i$ in smooth compact charts costs at most a fixed polynomial in $1+b$. Differentiate the finite conditional ratio. Derivatives of each Boltzmann weight are bounded by the same positive weight times such a polynomial, uniformly in the integrated variables. The numerator reading is independent of the exterior variables. Differentiation of the quotient gives the assertion. Here $b\asymp\log n$.

We spell out the seam issue for a growing number of points. Choose the first $j\ge\mathrm{ref}(3)$ with $L=D_N/D_j\le R/4$. As in [the two-point placement](WILSON_THRESHOLD_INSERTION.md#4-uniform-choices-of-levels-and-placements), $L\ge R n^{-o(1)}$. Set $l=j+\lceil\sqrt{\log n}\rceil$ and $d=D_N/D_l$. The block factors between these levels are at least three and at most $C(1+\log n)^{1/4}$. Thus $l<N$ eventually, $d\mid L$, $d/L=o(1)$ and $d\ge Rn^{-o(1)}$. The number of cells of side $L$ on each axis is even.

Translate this tiling uniformly. The expected proportion of bases in $S$ at distance less than $3d$ from any wall of their cell is $O((d+1)/L)=o(1)$. Fix a translate with at most this proportion. At each remaining base use `offset` in `Push/RELAY_DIFFERENCE/Placement.lean` to transfer the centered estimate to its actual location inside its cell of side $L$. Its cost is at most $n^{o(1)}R^{-25/8}$. No cell meeting a good stencil meets any other stencil, by $L\le R/4$ and fixed stencil diameter.

The exceptional stencils can straddle walls. For each of them expand $H_i$ as an absolutely convergent sum of products of single-link functions of modulus at most one with sum of absolute coefficients bounded by $(1+b)^C$ times a fixed constant. To see this take a finite smooth partition of unity on each copy of $SU(2)$ subordinate to interior coordinate patches. Multiply by the product of cutoffs. In the product chart extend by zero to a larger periodic box and use its Fourier series. Integrating by parts to order greater than the fixed total dimension gives the required coefficient sum by the second fact above. Each exponential separates by link. Set its individual factors to zero outside their respective patches. This procedure uses only a fixed derivative order.

Each elementary link belongs to a closed cell. Assign its factor to one such cell. Multiply factors assigned to the same cell. All cells outside the good stencils now have tests of modulus at most one. The ordinary site-reflection chessboard inequality applies also to these functions of closed cells, even if an individual factor has no gauge symmetry. Here is the justification of that extension.

For a reflection across two opposite site walls, condition on all links lying in the walls. The two open halves with their incident normal links are independent and reflected copies because no Wilson plaquette meets both open halves. Cauchy–Schwarz of the two conditional expectations proves the folding inequality for arbitrary bounded measurable half functions, including shared wall variables. In a cell array written with alternating reflected copies and conjugation, a fold simply copies one half of the array onto the other. Divide every cell label by its all-copies root plus $\varepsilon>0$. Maximize the absolute expectation over the finite set of arrays with these labels. At a positive maximum both possible folds across any opposite pair of cell walls also maximize. A constant array can be obtained by folds. Along an axis start with one layer, preserve a run of identical layers ending at a wall and fold it into the neighboring run, doubling until at least half the axis is filled. Then copy a full half. Repeat on the other axes. A constant normalized array has absolute expectation at most one. Undo normalization and let $\varepsilon\downarrow0$. This proves the product inequality including zero roots, with the same root on interior gauge-invariant labels as in the pinned argument.

Apply it termwise, using root at most one on all exceptional factors. For $k=|S|$ and at most $\tau_n k$ exceptional stencils, $\tau_n=o(1)$, the result is bounded by
$$
 \left[(C(1+b)^C)^{\tau_n}
          (n^{o(1)}R^{-25/8})^{1-\tau_n}\right]^k
        \le (n^{o(1)}R^{-25/8})^k .
$$
This proves (3). A translation can be chosen separately for every subset. It would be incorrect to presume that some translate places every point deep inside a cell.

## 3. Whole link matrices and bits

Condition on all links outside the union of the measured stencils. The conditional density relative to product Haar is $\prod_i K_i(x_i;U)$, since no interacting face touches two of the stencils. Here each $K_i$ is a positive normalized Boltzmann ratio depending on a fixed neighborhood and the supplied value $x_i$ of the links. If the stencil contains $q$ links then
$$
                      0\le K_i\le C(1+b)^{3q}.
$$
Indeed the log weight varies by at most a constant on a product of balls of radius $(1+b)^{-1}$ about a maximizer. The product Haar volume of these balls is at least $c(1+b)^{-3q}$.

For each fixed $x_i$, average this local function of $U$ over gauge transformations at all vertices on which it depends. This gives a gauge-invariant mark $A_i(x_i;U)$. The vertex sets are disjoint, so invariance of the Wilson law preserves every subset product expectation at fixed supplied values. In particular $\mathbb E A_i(x_i;U)=p_i(x_i)$ is the one-record Haar density. Divide by the polynomial bound, apply §2 including its conditional smoothing to these gauge-invariant marks, and absorb that polynomial into the subpower factor. We obtain
$$
  \sup_{(x_i)}\left|\mathbb E\prod_{i\in S}(A_i(x_i;U)-p_i(x_i))\right|
                   \le \rho^{|S|}.
$$
In the expansion of $\mathbb E\prod_i A_i(x_i;U)$ the constant term is the product density. Singletons vanish. Integrating the absolute values of all other terms uses Haar volume one on $S$ and marginal densities of integral one on its complement. This proves (1). It controls tests of the original link matrices, even gauge-dependent tests.

For bits gauge average the local indicator itself and apply (3) in the same way. With $p_i$ now the probability of a one, the products of $(B_i-p_i)/\sqrt{p_i(1-p_i)}$ on subsets form an orthonormal basis under the independent law. Their expectations under the joint law are the coefficients of the density. Discard the constant and the zero singletons. Parseval bounds the squared distance in (2) by
$$
    \prod_i(1+a_i)-1-\sum_i a_i,\qquad a_i=\rho^2/[p_i(1-p_i)].
$$
This proves (2) by $1+x\le e^x$. If all $p_i$ stay in $[c_0,1-c_0]$, bounding the absolute value of each basis term pointwise also gives
$$
 \left\|\frac{dP_B}{d\Pi_B}-1\right\|_\infty
   \le (1+C_{c_0}\rho)^m-1-m C_{c_0}\rho .                       \tag{4}
$$

## 4. Reflected signals

Suppose the stencils lie in a time slab of width $r$ with $d_0=n-2r$. Take an integer free gap $g$ with $g,d_0-g\ge R$ and $\theta_n g\le C$. Reduce $R$ by a constant factor if necessary to allow for the fixed stencil radius. The original and reflected arrays together satisfy the separation requirement. A bounded test $f$ of the original record, centered to give $F$, has
$$
        \nu_F(E\le\theta_n)
                 \le C'\,\|P_{2m}-\Pi_{2m}\|_{\rm TV}.             \tag{5}
$$
Here the test has modulus at most one before centering. Indeed its reflected covariance vanishes under the product law. Comparing the mixed expectation and both means costs at most three times the indicated distance, and the heat multiplier is at least $e^{-C}$ on the specified signed band. Use (1) or Cauchy–Schwarz with (2). In particular these estimates cover all fixed physical energy cutoffs at macroscopic free space. They apply even to tests selected anew at each mesh.

For bits of uniformly interior probabilities and $m\le n^{-c}R^{25/8}$ this can be made **relative to the variance**, however small. Write $\delta=o(1)$ for the right side of (4) on $2m$ bits. Subtract the product mean of $f$ and divide by its product standard deviation. Under the actual law the normalized test has mean of modulus at most $\delta$ and second moment between $1-\delta$ and $1+\delta$. Its reflected covariance has modulus at most $\delta+\delta^2$ by the density comparison and product independence. Thus for positive variance
$$
  \frac{\nu_F(E\le\theta_n)}{\operatorname{Var}(f)}
           \le e^C\,\frac{\delta+\delta^2}{1-\delta-\delta^2}.
$$
This also covers a test selecting a single rare bit string. The smaller density bound needed here entails stricter sparsity than (2). None of these arguments controls a dense array of adjacent link matrices or establishes exponential decay with physical separation.

The [finite checks](scripts/wilson_separated_records.py) examine the moment expansion, both density bounds, the placement loss and the spacing exponents. The main analytic input is (6) of [the insertion estimate](WILSON_THRESHOLD_INSERTION.md#4-uniform-choices-of-levels-and-placements).
