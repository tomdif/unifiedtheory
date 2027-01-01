# Four separated copies on one periodic lattice

26 December 2026 (New York) · Proof for review · [Signed energies](WILSON_SLAB_PERIODS.md) · [Two-cut test](WILSON_TWO_CUT_REFERENCE.md) · [Exact matrix tests](scripts/wilson_thermal_columns.py) · [Record](data/wilson_thermal_columns.json) · [Finite comparisons](UnifiedTheory/Audit/WilsonThermalColumns.lean)

## 1. Why use four copies?

A field with a diverging normalization can have a large ordinary variance even if all its reflected correlation functions at separated points are finite. The estimate below controls the error of vacuum replacement using a four-point function with **four separate supports** on the same thermal ring. It also treats a product of many fields as one reading. We need no ordinary variance bound in the limit and no matching of renormalized readings between two different rings.

Let $K$ be the physical transfer in Perron units. Use an even time period $L$, eigenvalues $\lambda_j=e^{-E_j}>0$, $\lambda_0=1$ and
$$
 z=\operatorname{Tr}K^L=1+U,\qquad p_j=\lambda_j^L/z.
$$
In the ordinary Wilson model we keep all sectors. The estimates apply to other positive self-adjoint transfers with the same trace and insertion rules. Take a complex slab reading $F$ of width $w$ in ticks, its insertion operator $A$ in the same units, and a delay $t\ge0$ in ticks. Include the half weights at the two ends of a slab. Reflecting and conjugating inserts $A^*$. Assume
$$
      d=2w+t<L/2,\quad H=L/2-d,\qquad B=A^*K^t A.
$$
For a simple statement take bounded readings at each cutoff, allowing their bounds to grow arbitrarily. Pad inside each slab by a free tick at both ends for transfers with a null space. Then zero eigenvectors do not contribute. For cut readings one can also work on the positive space by projection with positive intervening gaps.

Define the reflected pair $C(t)$ and a four-copy measurement $Q(t,u)$ by
$$
 C(t)=\frac{\operatorname{Tr} B K^{L-d}}{z},\qquad
 Q(t,u)=\frac{\operatorname{Tr} B K^u B K^{2H-u}}{z},
                    \qquad 0\le u\le 2H.                         \tag{1}
$$
Each copy of $B$ occupies $d$ ticks. In particular $u$ may be a fixed positive physical spacing when the period tends to infinity. With interior padding in $F$, even $t=0$ leaves a positive separation between the two actual supports if the padding has positive physical width.

## 2. Which states can contribute?

Use any orthonormal eigenbasis, for example one diagonalizing spatial translations as well. Holding the column $j$ fixed, put
$$
 r_j(t)=\sum_i |A_{ij}|^2 \lambda_j^{-2w}e^{-t(E_i-E_j)}.
$$
These are positive sums over **signed** differences, possibly including zero and large negative energies. One has
$$
 \begin{split}
 C(t)&=\sum_j p_j r_j(t),\\
 \boxed{\sum_j p_j r_j(t)^2\ \le\ Q(t,H)\ \le\ Q(t,u).}          \tag{2}
 \end{split}
$$
Indeed $r_j(t)=B_{jj}\lambda_j^{-d}$. Thus the first inequality keeps just the diagonal in
$$
 Q(t,H)=\frac{1}{z}\sum_{i,j}|B_{ij}|^2\lambda_i^H\lambda_j^H .
$$
In $Q(t,u)$ the powers on these two eigenvalues are $u,2H-u$. Pair each term with the one with $i,j$ interchanged. Their arithmetic mean dominates their geometric mean and $B$ is Hermitian. Truncating the sums first and using nonnegativity proves the result also for countably many eigenvalues. For non-null insertions with endpoints $u=0,2H$ use the full basis for the zero power or restrict to interior $u$.

Let $S$ be any set of initial states and $p=p(S)$ its thermal probability. Abbreviate $C=C(t),Q=Q(t,u)$ and write $C_S=\sum_{j\in S}p_j r_j(t)$. Then
$$
 \boxed{C_S^2\le pQ,\qquad |C_S-pC|^2\le p(1-p)(Q-C^2).}         \tag{3}
$$
Apply Cauchy–Schwarz first to the indicator of $S$, then to the centered indicator against $r_j-C$. The first bound also applies to any part of the positive sum in those columns. It is sharp for general transfers. On a two-state diagonal transfer with entries $1,\rho$ and $0<\rho<1$, take $F$ to be the indicator of the second state. For $S$ that one state, $C_S=C=Q=p=\rho^L/(1+\rho^L)$. The same example after division by $p^{1/4}$ has bounded four-copy measurement and contribution $\sqrt p$.

## 3. Removing excited states without a norm bound

Suppose the largest eigenvalue is simple and the finite spatial gap is at least $g>0$ in ticks. Replace the mark by $F-\mathbb E_L F$, using the thermal mean on this very ring. All symbols including $Q$ in this section refer to the centered mark. Define the positive measure
$$
 \nu=\sum_{i,j}p_j |A_{ij}|^2\lambda_j^{-2w}\delta_{E_i-E_j}.
$$
With $R(t,u)=\sqrt{U(1+U)Q(t,u)}$ one has
$$
 \boxed{\begin{aligned}
    \int_{(-\infty,g)} e^{-tE}\,d\nu(E)&\le R(t,u),\\
    C(t)&\le e^{-gt}C(0)+R(t,u).
 \end{aligned}}                                                   \tag{4}
$$
In particular growth due to a negative energy at positive $t$ is already included on the right. No multiplier $e^{t|E|}$ needs to be estimated separately.

For the proof put $a=p_0=1/z,\ b=1-a,\ Y=\sum_{j>0}p_j r_j(t)$ and $X=a|A_{00}|^2$. The identity $\sum_j p_j \lambda_j^{-w} A_{jj}=0$ gives
$$
              aX\le b\sum_{j>0}p_j\lambda_j^{-2w}|A_{jj}|^2\le bY .
$$
This uses just diagonal entries, which carry zero signed energy. By (3), $Y^2\le bQ$. All terms with $j=0,i>0$ have energy at least $g$. The rest, including the thermal centering error in the vacuum, sum to at most $X+Y\le Y/a\le R$. This proves (4).

For instance a measurement $U\le1/99$ on a given ring gives $R^2\le(100/9801) Q$. In a scaling argument the important feature is $R\to0$ whenever $UQ\to0$ and $U$ stays bounded. The suppression uses the original clock $L$, even when the supports and their padding occupy a fixed fraction below the geometric limit in (1).

## 4. A direct implication for a continuum extraction

Here is one sufficient set of hypotheses for transferring the [arbitrary-stride estimate (2)](WILSON_TWO_CUT_REFERENCE.md#2-periods-between-multiples-of-the-stride) through the **periodic** state. Write $D$ for ticks per physical unit. Use the original isotropic Wilson coefficient for each pair of cutoff and volume, with even cubic period $L=PD$. Suppose on the extraction giving the fields there are integers $n\le cD$ with $c$ fixed such that
$$
                 U(4n;(6n)^3)\le .01020.                          \tag{5}
$$
This involves a separate small rectangle at exactly that same coefficient. It is enough that (5) holds eventually in the prescribed order of limits. More generally take any transfer argument giving $Dg\ge m>0$ and $U(L;L^3)\to0$ in those limits.

Assume a reflection-positive limiting hierarchy with the following properties.

1. A dense span in the centered space is represented by centered finite sums of positive-time words. Their reflected pairings at fixed translations $\tau\ge0$, including zero, are limits of $C(t)$ with $t/D\to\tau$. All readings in any one sum can be enclosed in a common padded slab of bounded physical width. Take finite-cutoff means before passing to the limit.
2. For each such sum and fixed delay, one can choose $u$ with $Q(t,u)$ bounded in upper limit. A bound on products of four separated copies in a fixed physical box suffices. For a word consisting of several primary fields this concerns up to four times its word length. There is no coincidence required between fields inside the four copies. If only generic point convergence is available, one needs the bound also at the reflected and translated placements with spatial ties, or corresponding smeared bounds.
3. The limits reconstruct the Hamiltonian and vacuum on the space in question. If there is an extra approximation parameter, take it last, or use uniform bounds on the required products for a diagonal sequence. Cutoff dependence of the local insertions is allowed. Under the bounded approximations in [the local decay criterion](../yang_mills_mass_gap/circle/plaquette_gap_20261211/physical/transfer/decay.md#1-assumptions-and-conclusion), at a fixed approximation grid a uniform sup bound already gives the second condition. For a stochastic history one must use disjoint sampling cones or justify the product comparisons in another way.

Under (5) take $j=\lfloor L/n\rfloor$. Eventually $j\ge200$ and $6n\le L\le2jn$. The cited estimate gives
$$
 U(L;L^3)\le e^{-.0267 j},\qquad Dg\ge .0267/c .
$$
Thus (4), at each **fixed** $\tau$, implies
$$
           \langle v,e^{-\tau H_{\rm phys}}v\rangle
                       \le e^{-\tau m}\|v\|^2,\qquad m=.0267/c .
$$
Pass first for the indicated sums, then by continuity for every centered vector. The spectral theorem excludes $[0,m)$ on that space, including an additional invariant vector. When working on the full state this conclusion requires a single vacuum there. To apply the argument to one component separately, the convergence hypotheses must describe that component or the conclusion must first be proved in the full state.

The [fixed interval](WILSON_MAGNETIC_INTERVAL.md) supplies (5) for $n=1$ through $b=1.020$. It does not supply (5) on a trajectory with $b\to\infty$ or construct nonzero continuum vectors on the fixed interval.

## 5. Conditioning on a positive fraction of thermal states

There is another consequence without assuming (5), a gap, a bound on $z$ or even a preferred eigenvector. Suppose $C(t)\to C_\infty(\tau)$ and at fixed physical spacing $r>0$ the four-copy functions with $u/D\to r$ converge to $Q_\infty(\tau,r)$. If
$$
          \liminf_{r\to\infty} Q_\infty(\tau,r)= C_\infty(\tau)^2,   \tag{6}
$$
then $r_j(t)\to C_\infty(\tau)$ in thermal mean square. Indeed its variance is bounded by $Q(t,u)-C(t)^2$ for *each fixed* $r$, by (2). This also works with upper limits in the hypothesis. Condition (6) holds when the separated-product limits have time clustering for the composite pair. In a mixture of phases the condition requires its own check.

Consequently any varying set of initial states of probability bounded below by a positive constant gives the same limiting reflected pairings after conditioning, by (3). In applications one can test $S$ using energies and momentum labels, with no knowledge of the insertion. If (6) holds for all fixed delays, the conclusion identifies the limiting tilted spectral measures as well. For example choose a fixed delay $\tau_*>0$ and use consecutive tick powers of a common mesh step tending to a fixed positive time. Equivalently, use the continuous exponential interpolations of the sums. On compact subintervals of $0<\tau<\infty$ their first derivatives in physical time are bounded by constant multiples of the values at two exterior times, using $|x|e^{-\tau x}$ on the two half-lines. Thus pointwise convergence at rounded ticks suffices for the interpolations. At $\tau_*$ the measures with weights $e^{-\tau_* D(E_i-E_j)}$ are tight by the exponential bounds at $\tau_*/2$ and $2\tau_*$. Every weak limit has the same Laplace transform around zero by uniform integrability on a smaller interval. Analytic continuation in a strip and uniqueness of the Fourier transform identify the measures. This argument also works for the unconditioned measures without (6), assuming convergence at all fixed delays.

### Exact finite checks

~~~sh
python3 -B scripts/wilson_thermal_columns.py
~~~

The script uses exact fractions on transfers with repeated energies, nonsymmetric marks, almost degenerate leading levels and different delays. It tests all subsets of the columns in each example. The Lean file checks finite scalar and sum inequalities including (2) after the spectral expansion. The operator argument, local field hypotheses and limits are separate from those checks.
