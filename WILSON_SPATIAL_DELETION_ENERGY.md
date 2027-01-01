# Deleting a spatial region from a thin band in the true transfer problem

28 December 2026 · Conditional estimate · [Local matching](WILSON_LOCAL_PREDICTION_FLOOR.md) · [Auxiliary dynamics for comparison](WILSON_REGIONAL_CONSEQUENCES.md) · [One-cube inputs](WILSON_CUBE_PRESSURE_INDUCTION.md)

## 1. A statement for functions of the whole spatial cut

Use the hypotheses and width restrictions of [the local estimate](WILSON_LOCAL_PREDICTION_FLOOR.md#1-statement) on the ordinary stationary cylinder. Write $\pi$ for its one-cut law and $P_u$ for the reversible transfer over physical time $u$ in stationary coordinates. Let $I$ embed a cut function in the path space by evaluating it at time zero. Thus $I^*$ is conditional expectation given the time-zero cut.

Use all outgoing links whose base points lie in $|t|\le1/16$ **and** outside a fixed spatial cube of physical radius $R$ in maximum distance. Denote this record by $\mathcal O$, and on path space put $D=1-\mathbb E[\,\cdot\mid\mathcal O]$. The conditional mean keeps only those exterior band data. For every real function of the **entire** cut with $|F|\le1$, and $0<v\le1$,
$$
 \boxed{\quad \|DIF\|_2^2\ge v
      \quad\Longrightarrow\quad
       \langle F,(1-P_4)F\rangle
       \ge \exp[-C_{r_0,\epsilon}((1+R)^3+\log(2/v))^{1+\epsilon}].
       \quad}                                                      \tag{1}
$$
All constants are independent of the surrounding spatial volume and mesh under the hypotheses. The time thickness may be decreased to any **fixed positive** value by decreasing the inherited loss of the matching operation and allowing constants depending on the new thickness. This statement does not follow with thickness zero by exchanging limits.

Put $G=(P_2 F)(X_2)$ on the path, with $X_t$ the spatial cut at time $t$. By reversibility this is the best predictor of $IF$ given $X_2$. The left quadratic form in the conclusion is $\|IF-G\|_2^2$. If it is at least $v/4$ we are done after increasing the constant. Otherwise $\|DG\|_2\ge\sqrt v/2$ by contraction. Draw two paths independently **given the same** $\mathcal O$ of its true law. Each has the true marginal and
$$
               \mathbb E |G^0-G^1|^2=2\|DG\|_2^2\ge v/2 .
$$
As $|G|\le1$, the event $|G^0-G^1|^2\ge v/4$ has probability at least $v/16$. Condition on it.

Use the local matching in [§2 of the local proof](WILSON_LOCAL_PREDICTION_FLOOR.md#2-matching-the-local-data-at-spatial-volume-cost), starting at $m=\log(16/v)$. It gives new individual log bounds $M\le C_{r_0,\epsilon}[m+(1+R)^3]^{1+\epsilon}$. In addition to the new cores, require the inherited agreement of [the transport operation](WILSON_REPAIR_ACROSS_PERIODS.md) at each class. On lifting to the block only guarantee previous agreement where the outgoing links are wholly in that block. Every modified site and its $.001$ neighborhood are well inside the common embedding. Elsewhere the original fields are kept. Thus old agreement loses at most $.0005$ per class on the rectangle. After all eight classes this is less than both the original time half-width and one unit of spatial distance. All time-zero sites beyond radius $R+1$ therefore retain agreement. The cores at integer offsets through $R+2$ cover the rest with slack for rounding and erosion. This argument is the reason for keeping a band rather than taking only the exterior part of the time-zero cut.

Now the two complete time-zero cuts agree, and the cuts at time 2 have not changed. The squared errors on the two branches sum to at least $v/8$. Consequently $2e^M\|IF-G\|_2^2\ge v/8$, proving (1).

## 2. Spectral weight of a residual after observing the exterior

Write $\Pi_\lambda$ for the spectral projection of the physical logarithmic transfer energies in $[0,\lambda]$. Unlike the rates of an auxiliary resampling process, these energies generate the original time translations. For any real measurable $|U|\le1$ on the path, use the cut vector
$$
                      g=I^* D U .
$$
This first subtracts the best prediction from the exterior band and then averages onto the actual time-zero cut. For $0<\alpha<1$ there are $c,C>0$ independent of the ambient size such that
$$
     \boxed{\displaystyle
       \|\Pi_{1/T}g\|_2^2\le C\exp[-c(\log T)^\alpha],
             \qquad \log T\ge C(1+R)^{3/\alpha}.}                   \tag{2}
$$
Here $T$ can be restricted to positive integers or rounded up in the transfer below.

Indeed $\|g\|_2\le1$, $|g|\le2$ and $\mathbb E_\pi g=0$. Put $F=P_{\lceil T\rceil}g/2$. It has absolute value at most one. By the spectral theorem,
$$
    \langle F,(1-P_4)F\rangle\le
       \tfrac14\sup_{E\ge0} (1-e^{-4E})e^{-2TE}\le1/(2eT).
$$
Null transfer modes have already been killed. Take $\epsilon=1/\alpha-1$ in (1), $v=\exp[-c_1(\log T)^\alpha]$ with $c_1$ small and increase the threshold constant. The right side of (1) is at least $T^{-1/2}$, so $\|DIF\|_2<\sqrt v$. Then
$$
   \|\Pi_{1/T}g\|_2^2
        \le e^2\langle g,P_{\lceil T\rceil}g\rangle
        = 2e^2\langle U,DIF\rangle\le 2e^2\sqrt v .
$$
Constants absorb the factor and change in exponent. In particular, every bounded cut function $u$ has a decomposition
$$
           u=I^*\mathbb E[Iu\mid\mathcal O]+I^*DIu,
$$
with the second term satisfying (2) after scaling by its input sup norm. This is a controlled replacement of a test on low energies by the projection of its exterior predictor. It is not an estimate of the low-energy weight of that predictor.

## 3. Why a positive threshold still needs another argument

The exterior band can carry information about a slow global state. Even in a two-mode decay curve $C(t)=a e^{-t}+(1-a)e^{-\eta t}$ with $0<a<1$, a uniform one-step loss is consistent with $\eta\downarrow0$. Moreover (2) is a bound tending to zero with the spectral window, not a statement of vanishing on a fixed interval. An iteration would have to control the support, variance and norm of new predictors or establish an additional decay estimate for them. Neither (1) nor (2) gives the infrared Wilson estimate required for a continuum gap.

## 4. A spread-out slow state which survives this test

There is a simple failure mechanism even for strict positive reversible transfers. This example is not a Wilson model. Let the cut consist of $n$ signs. Draw an unbiased hidden sign $S$ and, conditionally independently, report it correctly at each site with probability $4/5$. Only the reports $x$ form the cut, with law $\pi$. Write
$$
       h_n(x)=\mathbb E[S\mid x],\quad s_n=\|h_n\|^2,\qquad
       k(x,y)=1+(1-1/n)h_n(x)h_n(y)
$$
for the kernel relative to $\pi$. It is strictly positive with nonnegative spectrum. Its only nonconstant positive eigenvalue $q_n=(1-1/n)s_n$ tends to one. Indeed $1-s_n\le(4/5)^n$ by the affinity of the two conditional product laws. For their densities $p_+,p_-$ the integrand for $1-s_n$ is $2p_+p_-/(p_++p_-)\le\sqrt{p_+p_-}$.

For the one-site observable $x_1$ the weight in this slow level is $(3/5)^2/s_n\ge9/25$. Yet the four-step energy loss is
$$
               1-\frac{9}{25s_n}q_n^4\ge 16/25 .
$$
If the exterior records any $n-k$ sites at time zero, then for **every** $|U|\le1$ the squared projection of $I^*DU$ onto the slow eigenvector is at most
$$
              \frac{\|DIh_n\|^2}{s_n}
                    \le\frac{s_n-s_{n-k}}{s_n}
                    \le (4/5)^{n-k}/s_n .
$$
Use the tower property on the available reports. Additional exterior information only reduces the upper bound. This holds for any fixed $k$ as $n\to\infty$, even though the original reading has a substantial slow component. For example on conditioning $x_1$ on the other $n-1$ signs, its residual has squared slow weight $(9/25)(1-s_{n-1})^2/s_n$. At $n=96$ this is below $10^{-16}$.

The [model checks](scripts/wilson_midpoint_checks.py) use exact rationals for these sign tests, and also check 1,800 reflection steps on noncommensurate and commensurate periods and 225 spectral projection comparisons on finite reversible chains. [Recorded counts](data/wilson_midpoint_checks.json). This example identifies a missing implication even if the residual bounds could be improved substantially. One needs an independent restriction on the information carried by the exterior, or a different argument.

## 5. Infinitely many distinct positive energies

A single extra level collapsing to zero could still leave a gap above a finite vacuum cluster. For a stronger control take independent copies of §4 indexed by $j\ge1$ with $n_j=2^j$. Use the product Markov operator, first on cylinder functions and then by contraction in the product probability space. Place the reports of layer $j$ at positions $1,\ldots,n_j$. This model has an unlimited record at a position. No spatial translation symmetry, relativistic covariance or local Wilson action is asserted.

Products of finitely many factor eigenvectors and constants elsewhere form a complete orthonormal basis. In particular the invariant space at eigenvalue one consists only of constants. For each $j$ there is a one-factor excitation at the positive energy $E_j=-\log q_{n_j}$. These energies decrease to zero and, for large $j$,
$$
                        1/n_j \le E_j\le 4/n_j .
$$
Use $-\log(1-1/n_j)\ge1/n_j$ and the upper bound on $1-s_{n_j}$. Strict decrease follows since $s_n$ is nondecreasing by conditional projection and $1-1/n$ strictly increases. The bounded reading at position one
$$
                           u=\sum_{j\ge1} 2^{-j} x_{j,1}
$$
has squared weight at least $9/(25n_j^2)$ at each of these energies. In particular for large $T$ choose the first $n_j\ge4T$. Its contribution alone gives $\langle u,P_T u\rangle\ge 9/(1600 e T^2)$ at integer times. There is no spectral gap above the simple vacuum.

In contrast, let the exterior keep all but the first $k$ positions at time zero, with any additional observations allowed. For $T>k$ each finite product of nonconstant factor eigenvectors with total energy in $(0,1/T]$ uses only indices with $n_j\ge T$. The conditional expectation given just the time-zero exterior maps the normalized vector $h_{n_j}/\sqrt{s_{n_j}}$ to the posterior of the signal on its remaining reports divided by $\sqrt{s_{n_j}}$. Distinct index sets give orthogonal images, by independence and zero means. Thus on this whole low-energy subspace the squared norm loss of exterior projection for a unit vector is bounded by
$$
      1-\prod_{n_j\ge T}\frac{s_{n_j-k}}{s_{n_j}}
         \le \sum_{n_j\ge T}\frac{(4/5)^{n_j-k}}{s_{n_j}}
         \le C(4/5)^{\lceil T\rceil-k}.
$$
For extra observations the loss only decreases. By taking adjoints this bounds the squared operator norm of $\Pi_{1/T} I^*D$ as well, since the constant is killed. Hence even **exponentially small residual weight as a function of inverse energy** at every fixed deletion size does not suffice as an abstract spectral argument. A Yang–Mills proof must use further structure to control the exterior predictor itself.

