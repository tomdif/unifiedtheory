# Energy correlations beyond the cube-root scale in the infinite Wilson lattice

29 December 2026 · Proof for review · [Fourier estimates](WILSON_BULK_NEUTRAL_RATES.md) · [Window asymptotics](WILSON_NEUTRAL_WINDOW_PRODUCTS.md) · [Finite-volume spectra](WILSON_NEUTRAL_SPECTRAL_WINDOW.md)

## 1. Result

Let $\nu$ be any periodic Gibbs state for the four-dimensional isotropic $SU(2)$ Wilson specification, $X_f=b(1-\operatorname{Re}U_f)$, $S=\lfloor b^{1/3}\rfloor$. Set $r=1+|x|_\infty$ between lattice bases. Write $A_\alpha$ for the average of the four parallel $X$ plaquettes of orientation $\alpha$ in one unit four-cell and take $F,H$ to be differences of two such averages. For all orientations $\alpha,\beta$ and sufficiently large $b$,
$$
 \boxed{\begin{aligned}
   |\operatorname{Cov}_\nu(X_\alpha(0),X_\beta(x))-a_b|
                      &\le C\left(r^{-8}+S^{-6}r^{-2}\right),\\
   |\operatorname{Cov}_\nu(F,\tau_x H)|
                      &\le C\left(r^{-8}+S^{-4}r^{-4}\right).
 \end{aligned}}                                                     \tag{1}
$$
Here $0\le a_b\le C S^{-8}$ is the common zero-momentum atom from [the bulk estimates](WILSON_BULK_NEUTRAL_RATES.md#1-density-bounds). It vanishes for translation-ergodic states and also at every coefficient with finite $\kappa(b)$ there. Constants are uniform over states. For the first bound the second term is $O(b^{-2}r^{-2})$. These are power laws. Exponential clustering remains open.

## 2. Averaging at the separation scale

Use two finite lists of centered readings. The first consists of the six raw centered prices **after subtracting their projection onto translation invariants**. This projection, say $Z$, is common to all six by the scalar atom statement, with $\mathbb E Z^2=a_b$. The second list consists of all centered cell differences. They have zero invariant projection. Both lists transform into themselves up to lattice shifts under the axial and diagonal reflections of [the mirror theorem](WILSON_PERIODIC_MIRRORS.md#1-claim-and-scope). Indeed reflections preserve the invariant subspace, and take $Z$ to the projection of a translated and reoriented centered price, hence to $Z$ itself. This variable can be approximated in $L^2$ from either half-space by translating local approximants arbitrarily far into that half. Thus the first list may be used in a reflected Hilbert space at exactly the same support margins as the raw faces. Its covariance is the full covariance with the atom subtracted.

For a list write $B_{ij}(x)$ for the matrix of covariances. In either case split this kernel into a finite-range part supported at $|x|_\infty\le C_0 S$ and a remainder with no atom, by [the prediction decomposition](WILSON_PREDICTION_REMAINDER.md#1-a-finite-range-part-and-a-prediction). By [the density bounds (1)](WILSON_BULK_NEUTRAL_RATES.md#1-density-bounds), the remainder densities have bounds respectively
$$
            C(S^{-4}+S^{-6}s(p)^{-2}),\qquad C S^{-4}.             \tag{2}
$$
For the cell differences, use that the cell multiplier differs from the raw difference by $O(s(p))$, and positivity of the prediction density for mixed entries. All entries of $B$ are at most $C S^{-8}$ in modulus beyond a fixed multiple of $S$, by the same decomposition. On scales through any fixed multiple of $S$ the bound $C r^{-8}$ follows from [the local comparison](WILSON_PREDICTION_REMAINDER.md#1-a-finite-range-part-and-a-prediction), allowing bounded shifts and single-face moments near zero.

Let $L=|x|_\infty\ge 4 C_0 S$ and fix a small constant $\eta>0$. Average $B_{ij}(x+y)$ with a smooth nonnegative bump sampled at $y/(\eta L)$, supported in $|y|_\infty\le\eta L$ and normalized to sum one. Take $S$ sufficiently large once $\eta$ is chosen. The finite-range part vanishes throughout the support. The Fourier multiplier is at most $C_N(1+\eta L s(p))^{-N}$ in absolute value by summation by parts in a maximizing coordinate, since normalizing costs order $(\eta L)^4$ and each difference gains $(\eta L)^{-1}$. Integrate (2) in dimension four with $N>4$. The absolute value of the average is bounded respectively by
$$
 \begin{aligned}
      C_\eta(S^{-4} L^{-4}+S^{-6} L^{-2})
                               &\le C'_\eta S^{-6} L^{-2},\\
      C_\eta S^{-4} L^{-4} . 
 \end{aligned}                                                       \tag{3}
$$
We next pass from averages back to points, retaining these same powers.

## 3. Returning to a point

For the given list define
$$
             M(l)=\sup_{|z|_\infty\ge l,\,i,j}|B_{ij}(z)|.
$$
For all the unit axial and two-coordinate diagonal steps $v$, whenever $|z\cdot v|\ge L/3$ and $|z|_\infty\le2L$ we have
$$
              |\Delta_v B_{ij}(z)|\le C L^{-1} M(cL)              \tag{4}
$$
for some fixed $0<c<1$. Indeed put the marks on opposite sides of a perpendicular mirror. Advance by $v$ in the reflected Hilbert space, with wall translations unitary, as in [the directional proof (8)](WILSON_BULK_COVARIANCE.md#4-regularity-off-the-exceptional-characters). There are $m\ge c' L$ free steps after the fixed offsets, absorbing a possible height-one remainder on the diagonal sublattice into one mark. As in [the strengthened estimate (4)](WILSON_BULK_NEUTRAL_RATES.md#2-outside-a-ball-of-radius-proportional-to-1s), give $\lfloor m/4\rfloor$ steps to each end. Each squared norm is the translated mark paired with its reflection at displacement at least $cL$. Since the reflected reading is in the same list up to a bounded shift, both squared norms are at most $M(cL)$. For the first list this is an identity with the invariant projections already removed. In the middle use $\sup_{0\le q\le1}q^{\lfloor m/2\rfloor}(1-q)\le C/L$. For reverse direction take the corresponding reversed difference. This proves (4).

To move from $x$ to any $x+y$ in the bump, one may take $O(\eta L)$ ordinary coordinate steps. At an intermediate position $z$ there is a coordinate $i$ with $|z_i|\ge (1-\eta)L$. If the required step is in direction $j$ with $|z_j|\ge L/3$, use (4) directly. Otherwise express this step as a step in $e_i\pm e_j$ and one in $-e_i$, with sign chosen for the desired displacement. Both have large separation along their directions. Thus the oscillation from the center is at most $C\eta M(cL)$, with constants independent of sufficiently small $\eta$ (decrease $c$ as needed).

Let $\gamma=2$ for the first list and $4$ for the second. Taking the supremum at distances at least $l\ge 4 C_0 S$ in (3) and the oscillation bound gives
$$
          M(l)\le C_\eta S^{\gamma-8}l^{-\gamma}
                                      + C\eta M(cl).
$$
Choose $\eta$ so that $C\eta c^{-\gamma}<1/2$. Below the start of this recursion down to $4c C_0 S$, the bound $M(l)\le C' S^{\gamma-8}l^{-\gamma}$ follows from §2. Iterating to that scale proves (1). This step does not differentiate the far prediction process in a reflected space. Only the original single-face and cell lists are used for (4).

## 4. Low positive energies in an infinite-volume clock

Take the time axis 4 and a centered mark on the slice such as $X_{12}$ with $Z$ removed, or the reflection-even scalar mark of [the spectral calculation (1)](WILSON_NEUTRAL_SPECTRAL_WINDOW.md#1-slice-and-slab-observables) with $6Z$ removed. Use the reflected Hilbert space and translate the mark by zero or one step, respectively, into the closed positive half. Its clock moments at nonnegative integer $k$ are correlations at $k$ or $k+2$, by reflection. Likewise an arbitrary cell difference occupies $[0,1]$, even about its middle, so the moments use $k+1$. Let $\nu_{\rm raw}$ denote the resulting energy measure in either of the first two cases and $\nu_{\rm diff}$ the third, writing $\lambda=-\log q$ for clock eigenvalue $q>0$. A nullspace of the clock plays no role for positive $k$.

For $0<\epsilon\le1$,
$$
 \boxed{\begin{aligned}
         \nu_{\rm raw}([0,\epsilon])
                    &\le C(\epsilon^8+S^{-6}\epsilon^2),\\
         \nu_{\rm diff}([0,\epsilon])
                    &\le C(\epsilon^8+S^{-4}\epsilon^4).
 \end{aligned}}                                                     \tag{5}
$$
Take $k=\lfloor1/\epsilon\rfloor$ and bound $e^{-k\lambda}$ below by $e^{-1}$ on the indicated interval. Then (1) gives (5), including the bounded shifts of the scalar mark. Thus the energy measures of these projected readings have no atom at zero. At fixed $b$ the negative moments of order strictly below two and four respectively are finite at zero, by summing dyadic bands. For $\epsilon S\to\infty$, $\epsilon\downarrow0$, the asymptotic in [the spectral calculation (5)](WILSON_NEUTRAL_SPECTRAL_WINDOW.md#4-how-far-down-the-spectrum-this-reaches) holds for the first two infinite-volume readings by the same positive-time transform proof. The subtracted atom costs $O((\epsilon S)^{-8})$ after rescaling. The spatial translations on the wall commute with the reflected clock as in [the clock representation](WILSON_BULK_COVARIANCE.md#3-what-the-two-signs-of-reflection-give).

This infinite-volume estimate does not bound an arbitrary finite spatial torus uniformly at energies below its inverse linear size. Nor does it give an empty positive spectral interval, even in the displayed channels on the infinite lattice.

