# A quantitative separation of the scalar remainder in infinite volume

29 December 2026 · Proof for review · [Positive decomposition](WILSON_PREDICTION_REMAINDER.md) · [Clock interpolation](WILSON_CLOCK_INTERPOLATION.md) · [Spatial decay](WILSON_BULK_NEUTRAL_DECAY.md)

## 1. Density bounds

Take any periodic Gibbs state at large $b$ for the four-dimensional isotropic $SU(2)$ Wilson specification. Use $X_f=b(1-\operatorname{Re}U_f)$, $Y_f$ its local prediction, $C_X=D+C_Y$ and $S=\lfloor b^{1/3}\rfloor$ from [the positive decomposition (1)](WILSON_PREDICTION_REMAINDER.md#1-a-finite-range-part-and-a-prediction). Let $u$ be the all-ones vector on the six plaquette orientations, $Q=I-uu^*/6$, $s(p)=\max_j|\sin(p_j/2)|$, and $dp$ probability Haar measure on the momentum torus.

The positive matrix measure of the predictions is
$$
             M_Y=a_b uu^*\,\delta_0 + R_b(p)\,dp,
               \qquad 0\le a_b\le C S^{-8},\quad R_b\succeq0 .
$$
The atom is absent in translation-ergodic states. Indeed the [bulk spectral argument](WILSON_BULK_COVARIANCE.md#4-regularity-off-the-exceptional-characters) gives exactly this singular-part description for $M_X$, the finite-range part has a density, and the total prediction variance bounds the atom. We prove
$$
 \boxed{\begin{aligned}
       \|R_b(p)\| &\le C S^{-4}\big(1+(S s(p))^{-2}\big),\\
           Q R_b(p)Q&\preceq C S^{-4} Q
                              \qquad\text{for a.e. }p. 
 \end{aligned}}                                                     \tag{1}
$$
In particular with $W(p)=Q+s(p)uu^*/6$, the full density $S_b=\widehat D+R_b$ and $\widehat G$ the transform of the free energy covariance,
$$
               \|W(p)(S_b(p)-\widehat G(p))W(p)\|
                                     \le C b^{-1/2}                 \tag{2}
$$
almost everywhere. This follows from the row-sum error of $D$ and positivity of $R_b$, bounding the trace of $W R_b W$. The explicit control of the prediction term in (1) is stronger for large-distance applications than (2).

## 2. Outside a ball of radius proportional to $1/S$

We first show for any fixed $c>0$ that
$$
                       \|R_b(p)\|\le C_c S^{-4}
                                      \quad(s(p)\ge c/S).          \tag{3}
$$
Use a smooth cutoff at displacements $|x|_\infty\le C_3 S$ with $C_3$ large enough for the support of $D$. The part of $C_Y$ there has absolute row sum $O(S^{-4})$ from (1) of the positive decomposition. In the remaining dyadic shells of radii $L\ge C_3 S$, $C_Y=C_X$ on the supports of the differences used below.

We use an improvement of [the directional estimate (8)](WILSON_BULK_COVARIANCE.md#4-regularity-off-the-exceptional-characters). For any axial or diagonal step $v=e_i$ or $e_i\pm e_j$, at $|x\cdot v|\ge c' L$ on such a shell,
$$
                 |\Delta_v^k C_X(x)|\le C_{k,c'} S^{-8} L^{-k},
                 \qquad 0\le k\le 6 .                             \tag{4}
$$
To see it, use the reflected Hilbert space with positive contraction $T$ advancing one step in the $v$ direction. A large separation leaves $m\ge c''L$ free steps between the two marks after bounded offsets and a wall translation. Move $\lfloor m/4\rfloor$ of these steps onto each vector. Its new squared norm is a covariance of the mark with its reflection at distance comparable to $m$. The reflected single face may have a changed orientation or base, but is still a centered single face by symmetry. The squared norm is at most $C S^{-8}$ by [the large-separation estimate](WILSON_PREDICTION_REMAINDER.md#1-a-finite-range-part-and-a-prediction), increasing $C_3$ if needed. In the remaining middle use $\sup_{0\le z\le1} z^{\lfloor m/2\rfloor}(1-z)^k\le C_k L^{-k}$. A negative displacement uses the reverse direction and bounded shifts. This proves (4), including the atom in the zeroth-order estimate.

Use [the phase and displacement selection](WILSON_BULK_SUSCEPTIBILITY.md#4-a-direction-for-both-the-displacement-and-the-phase). More explicitly, partition each shell smoothly into a bounded number of sectors with some $|x_i|\ge c'L$. If $|e^{ip_i}-1|\ge s(p)$, take its axis. Otherwise for a maximizing $j$ both $e_i\pm e_j$ have phase difference at least $s(p)$ by the triangle inequality. Subdivide the sector to pick a sign with large displacement. All $k$-th differences of the cutoffs cost $O_k(L^{-k})$. Using six differences in summation by parts with (4), or the zeroth-order bound, the shell sum in Fourier variables is at most
$$
                       C S^{-8} L^4(1+s(p)L)^{-6}.
$$
This is summable with total $O_c(S^{-4})$ for $s\ge c/S$. The sums converge locally uniformly away from zero and distributionally against smooth tests to the given measure. Thus (3) holds, with no corners omitted.

## 3. The even and odd clocks

Set $a=1/S$. It remains to consider $0<s(p)<a/32$. All interpolations below are of the **full** clock density, using the density of the finite-range part as the comparison polynomial. By the support and decay bounds in [the positive decomposition](WILSON_PREDICTION_REMAINDER.md#3-why-the-sign-matters), its derivatives through order six in the ordinary angles are bounded by $C S^2$. This persists under fixed finite translations and averaging and under passage to a diagonal sublattice. The signed permutations preserve the predictions because the conditioning cubes were defined at the face centers. Thus the finite-range polynomial of a reflected even or odd autocovariance is even in the relevant clock angle at fixed transverse frequency. Section 3 of [the interpolation proof](WILSON_CLOCK_INTERPOLATION.md#3-bounds-for-a-clock-polynomial) gives the required $C a^{-2}$ third-derivative bound in $t=2-2\cos\theta$.

For a raw face diagonal, use the ordinary axis with $|\sin(p_j/2)|=s(p)$. It is an even mark of zero or one step. At each comparison angle $t_i=i a^2$, $1\le i\le4$, the error from the finite-range polynomial is $O(a^4)$ by (3). Applying [the even estimate (4)](WILSON_CLOCK_INTERPOLATION.md#1-three-comparison-angles) gives the diagonal bound $C a^6/s(p)^2$. Sum the six diagonal bounds for the positive matrix $R_b$.

For the other five directions use a unit four-cell, writing $A_{ik}$ for its average over the four parallel faces in orientation $ik$, with the scaling of $X$. For distinct $i,j,k$ the mark $A_{ik}-A_{jk}$ is odd under the diagonal reflection of height $x_i+x_j=1$. It has width one in steps $v=e_i+e_j$. Use the clock on $\mathbb Z v+L_v$ with $L_v$ its integer perpendicular wall. If $d_A(p)$ is the multiplier from the raw face readings to this cell difference (column convention), the prediction density for this clock is
$$
    \tfrac12\left(d_A(p)^*R_b(p)d_A(p)
        +d_A(p+\pi v)^*R_b(p+\pi v)d_A(p+\pi v)\right).            \tag{5}
$$
Indeed these are the two preimages for angle $\theta=p_i+p_j$ and transverse frequencies $p_i-p_j$ and the other two components, by [the folding formula (11)](WILSON_BULK_COVARIANCE.md#5-controlling-the-five-other-combinations-at-zero). At a comparison angle of size comparable to $a$, both preimages have $s\ge c a$ because $|e^{i\theta}-1|\le4s$. Thus the same $O(a^4)$ comparison applies. Now [the odd estimate (4)](WILSON_CLOCK_INTERPOLATION.md#1-three-comparison-angles) bounds (5) above by $C a^4$ at the original small angle. Both summands are nonnegative. This step gains two powers over bounding the variation of the comparison polynomial by its second spatial moment.

Finally $d_A(p)$ differs from the raw difference $d=e_{ik}-e_{jk}$ by $O(s(p))$. The first bound in (1) gives $O(a^6)$ for the squared cost of this change in $R_b$ in the small region. These raw differences span the orthogonal complement of $u$ since the graph of two-element subsets joined by common indices is connected. Positivity and the triangle inequality in the $R_b$ seminorm now give the second bound of (1). Frequency hyperplanes of zero angle can be omitted in the almost-everywhere assertions.

## 4. If the scalar pressure has finite curvature

Use
$$
  \kappa(b)=b^2\liminf_{h\downarrow0}
        \frac{f(b+h)+f(b-h)-2f(b)}{h^2},\qquad d_b=u^*\widehat D(0)u .
$$
For finite $\kappa(b)$ we obtain
$$
  a_b=0,\qquad \kappa(b)\ge d_b,\qquad
     \operatorname*{ess\,sup}_p\|R_b(p)\|
                               \le C(\kappa(b)-d_b+S^{-4}).        \tag{6}
$$
In fact the [cell pressure bound (4)](WILSON_BULK_SUSCEPTIBILITY.md#2-how-much-of-the-pressure-is-available) removes the atom and bounds the full scalar cell density by $\kappa(b)$ almost everywhere. The finite-range scalar cell polynomial is continuous and equals $d_b$ at zero. Nonnegativity of the prediction contribution proves $\kappa(b)\ge d_b$.

For the upper bound on this contribution let $u_A$ denote the scalar cell multiplier. At small $p$ use [the comparison with a smaller angle (5)](WILSON_CLOCK_INTERPOLATION.md#1-three-comparison-angles) in each of the four coordinate clocks. The scalar mark is even of width one in each. In each comparison, at $t_2,t_3$ the prediction density is bounded by (3) uniformly in the other frequencies. Hence for almost every small $p$ and almost every $p'$ with $0<|p'_i|<|p_i|$ for all $i$, successive replacements give
$$
         u_A(p)^* R_b(p)u_A(p)
             \le u_A(p')^* R_b(p')u_A(p')+C S^{-4}.
$$
Fubini justifies the choices of the four new angles. Let $p'$ approach zero through such choices, using the full scalar bound and continuity of the finite-range term. Since $u_A(p)-u=O(s(p))$, the first line of (1) controls the change back to $u$ as before. The other directions are bounded by (1). This proves (6).

In particular $d_b=9/2+O(b^{-1/2})$ by the absolute row error, and
$$
        \operatorname*{ess\,sup}_p\|S_b(p)-\widehat G(p)\|
                  \le C\big(b^{-1/2}+(\kappa(b)-9/2)_+\big).        \tag{7}
$$
By [the interval estimate (5)](WILSON_PREDICTION_REMAINDER.md#2-pressure-response), averaged over any interval $J\subset[B/2,2B]$ of positive length the right side has mean at most
$$
                          C(B^{-1/2}+B^{-1/3}/|J|).
$$
Here $B$ denotes a coupling in this last display, and the assertion uses the almost-everywhere identification of $\kappa$ with the absolutely continuous pressure response by differentiation of measures. Thus some common coefficient for **all** periodic states and all finite weights in $J$ has this operator accuracy. This statement still allows exceptional prescribed coefficients.

