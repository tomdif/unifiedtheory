# Low-energy plaquette sums at the prescribed Wilson coupling

The first estimate below uses only the weaker curvature estimate from the disk argument. [The operator limit](WILSON_PLAQUETTE_LIMIT.md) further covers macroscopic slabs on the reference cube using the sharp susceptibility.

[Progress](WILSON_MASS_GAP_PROGRESS.md) · [Vacuum response](WILSON_VACUUM_RESPONSE.md) · [Orientation bound](WILSON_ORIENTATION_CURVATURE.md) · [Checks](scripts/wilson_vacuum_token.py) · [Lean](UnifiedTheory/Audit/WilsonVacuumToken.lean)

Consider the periodic four-dimensional $SU(2)$ construction at the specified real level-zero target. Keep its period index $p$ fixed during refinement. Write $P=P_p$, $D=D_N$, $n=PD$, $\ell=1+\log D$ and $\gamma=31/1024$. We use $n\in4\mathbb N$, $n\ge128$. Use the **prescribed bare coefficient** $b=t_N\asymp\ell$. There is no choice of offsets or subsequence.

We take the real trial, gain, one-step and level-zero estimates specified in [the vacuum calculation](WILSON_VACUUM_RESPONSE.md) as inputs. The conclusion for all plaquette orientations also uses the ordinary and diagonal transfer arguments and the one-cube pressure bound A6 at this coefficient on a cube with side at most $n/4$, of fixed positive physical size. It suffices, for example, to assume [RC37](../yang_mills_mass_gap/circle/plaquette_gap_20261211/physical/rows/uniform.md) at the center. These hypotheses have to hold on the **same history**.

## 1. What disappears

Let $G$ be a centered linear combination of the half traces of distinct plaquettes contained in a slab from time 0 to time $r$, $1\le r<n/2$. Spatial weights, orientations, and inter-row cancellations are arbitrary. Count each face once, assigning spatial boundary faces to either adjacent row inside the slab and temporal faces to their unique row. Write $m$ for the number of one-tick rows used by the assignment. Let $U(G)$ be the ordinary variance and use the [reflected transfer measure](WILSON_PLAQUETTE_COLLECTIVE.md#2-the-positive-mixed-difference) at zero free gap with signed tick energies. For $\theta\ge0$ and $U(G)>0$,
$$
 \boxed{\displaystyle
 \frac{\nu_G((-\infty,\theta])}{U(G)}
       \le C_p\,m\ell^2\left(\theta+\frac1{n-2r}\right).}          \tag{1}
$$
For a fixed physical energy $E_*$ set $\theta=E_*/D$. The estimate then has three useful consequences.

* The fraction for a single row is $O_{p,E_*}(\ell^2/D)$. This is uniform over the entire nine-species coefficient space. Zero spatial momentum, static weight and negative transitions are included.
* For any fixed $\varepsilon>0$ the fraction tends to zero when $r\le(1/2-\varepsilon)n$ and $m=o(D/\ell^2)$. A dense slab of that many ticks qualifies, as do sparse rows spread over a fixed physical interval within the stated width.
* For translates of just the symmetric elementary four-cell, with the noncancellation condition in §2, $m\ell^2$ can be replaced by $m\ell^{1+\gamma}$. This assertion needs **no** A6 or diagonal transfer estimate.

**Sharper bound.** Under [the leading susceptibility estimates](WILSON_VACUUM_LEADING.md), (1) holds with $\ell^2$ replaced by $1$. Indeed $f_n''=O_p(b^{-2})$ and [the marked rectangle calculation](WILSON_MARKED_RECTANGLES.md) replaces $H$ in the two Fourier and row estimates used in §2 by $O_p(b^{-2})$. Thus (2) below gains $b^{-2}$ on the right in every orientation. The scalar cell version has the same gain without A6. Under the sharp input we can also use $T=\ell^{-2}$ in §4, giving the same improvement on comparison cubes satisfying (3). This last claim uses only an upper bound on the comparison cube curvature.

The statements bound the fraction of ordinary variance. A renormalized field whose ordinary variance diverges can retain finite separated correlations. General nonlinear functions of the plaquettes and absence of spectrum in a common positive interval are open.

## 2. From curvature to a one-row estimate

With $W_a=\frac12\operatorname{Tr} U_a$ define $f_n''(b)=n^{-4}\operatorname{Var}_b\sum_a W_a$. The [prescribed vacuum estimate](WILSON_VACUUM_RESPONSE.md#1-statement) yields
$$
 f_n''(b)\le C_p\ell^{-1+\gamma}.
$$
Thus $b^2 f_n''(b)=o(n)$, the quantity needed in the [orientation bound](WILSON_ORIENTATION_CURVATURE.md). In particular the exceptional behavior of the elementary action needed for a surviving signal is excluded **under the cited source estimates**. The same conclusion follows with a weaker power of $\ell$ from any bare zero-free radius bounded below by an inverse polynomial in $\ell$, using the real-part estimate in [the trial calculation](WILSON_SEQUENCE_SELECTION.md#6-where-an-exact-center-fisher-zero-must-occur).

Let $J$ be a centered one-row combination with squared coefficient sum $q$. The first line of [the Fourier estimate (9)](WILSON_ORIENTATION_CURVATURE.md#4-a-bound-on-all-four-dimensional-fourier-modes) is bounded by $C_p$ at every four-dimensional momentum. Thus $U(J)\le C_p q$ by spatial and temporal Parseval, using Cauchy–Schwarz over six orientations. Equation (2) of that calculation gives
$$
        \nu_J(E\le s)\le C_p q\,(s+1/(n-1)),\qquad s\ge0.           \tag{2}
$$
The reversed conjugate row has the same bound. For the scalar cell alone take $q$ to be the squared norm of the **cell coefficients** given by $q=\sum |w_x|^2$. By [the cell calculation (1)](WILSON_CELL_CURVATURE.md#1-the-scalar-estimate) we can replace $C_p$ in (2) by $f_n''(b)$. The noncancellation condition for the relative cell conclusion is that the squared norm of the final distinct plaquette coefficients be at least a fixed positive multiple of the total squared norm of the cell coefficients across rows. Disjoint cells or nonnegative cell coefficients suffice.

## 3. Signed energies for many rows

Write $K$ for the transfer and $J_j$ for the centered mark operator of row $j$, indexed so the marked slab has operator
$$
         \sum_{j=0}^{r-1}K^j J_j K^{r-1-j}.
$$
In a transfer eigenbasis let $\lambda_a,\lambda_b>0$ and $E=-\log(\lambda_a/\lambda_b)$. The slab measure has matrix-entry weights equal to the absolute square of this operator times $\lambda_b^{n-2r}/Z$. Cauchy–Schwarz costs at most $m$ on the sum over occupied rows. For one term the weight is
$$
    |(J_j)_{ab}|^2\lambda_b^{n-2}e^{-2jE}/Z.
$$
At $0\le E\le\theta$ discard the exponential and use (2). At $E=-u<0$ rewrite it as
$$
       |(J_j^*)_{ba}|^2\lambda_a^{n-2}
                         e^{-(n-2-2j)u}/Z .
$$
This is the opposite row at positive energy $u$ with a damping exponent at least $n-2r$. Zero eigenvalues introduce no further finite-energy contribution. For any $L>0$, integration by layers and (2) give
$$
  \int_{u>0}e^{-Lu}d\nu_{J_j^*}(u)
   =\int_0^\infty Le^{-Ls}\nu_{J_j^*}(0<u\le s)\,ds
   \le C_p q_j(1/L+1/(n-1)).
$$
Taking $L=n-2r$ controls the whole negative half-line. Sum over the rows with the factor $m$. Finally the [two-link variance bound](WILSON_CELL_CURVATURE.md#3-a-uniform-lower-bound-on-the-ordinary-variance) gives $U(G)\ge c b^{-2}\sum_j q_j$ for the distinct-plaquette assignment. The cell case uses the same lower bound with the stated noncancellation constant. This proves (1) and its scalar version.

## 4. Comparison boxes at the very same coefficient

The curvature estimate can be transferred without differentiating a volume comparison. Write $f_Q=V_Q^{-1}\log Z_Q$ for the pressure on a periodic rectangle and $f_0$ for that of the reference cube. Fix $0<c<C$ and take all side lengths between $cD$ and $CD$. Put
$$
      T=\ell^{-1+\gamma},\qquad h=D^{-2}/\sqrt T .
$$
The reference curvature bound in a neighborhood of $b$ gives $\Delta_h f_0(b)\le C_p D^{-4}$, where $\Delta_h f=f(b+h)+f(b-h)-2f(b)$. Suppose
$$
   f_Q(b)\ge f_0(b)-K D^{-4},\qquad
   f_Q(b\pm h)\le f_0(b\pm h)+K D^{-4}.                           \tag{3}
$$
Then $\Delta_h f_Q(b)\le (C_p+4K)D^{-4}$. With $S,S'$ independent copies of the sum of the face traces on $Q$ at $b$,
$$
  1+h^2 V_Q f_Q''(b)
    \le\mathbb E_b\cosh(h(S-S'))=\exp(V_Q\Delta_h f_Q(b)).
$$
The equality is unaffected by a linear subtraction in the Wilson action. Since $c^4D^4\le V_Q\le C^4D^4$, this proves $f_Q''(b)\le C_{p,c,C,K} T$ simultaneously.

* For boxes with every side at least $PD$, the two endpoint inequalities hold with zero cost by monotonicity of pressure in each length. For the central inequality it suffices to have A6 at a fixed positive length no larger than $P$. There is no pressure hypothesis on any nearby trial in this case.
* For smaller comparison boxes one sufficient input is [RC37 on nearby trials](WILSON_SEQUENCE_SELECTION.md#3-one-pressure-test-for-every-comparison-box), as well as at the center. Monotonicity sandwiches both pressures within $O(D^{-4})$ of their common bulk at each of the three coefficients. This three-point comparison alone cannot infer the two endpoint inequalities from a central bound. The [complex transfer argument](WILSON_VACUUM_SIZE.md#1-input-and-conclusions) now recovers the leading curvature on comparable rectangles, including smaller boxes, using the sharp reference input and A6 just at the center on a strictly shorter cube.

On comparable **cubes**, (1) now follows whenever the geometric and pressure hypotheses in §1 apply to those cubes, with their own tick side in the denominator. Only the curvature comparison has been asserted here for general rectangles.

The [numerical script](scripts/wilson_vacuum_token.py) tests the sign reversal and the pressure arithmetic. The [Lean file](UnifiedTheory/Audit/WilsonVacuumToken.lean) verifies finite implications including the sum of vacuum increments, the pressure comparison and the Cauchy–Schwarz step. The analytic inputs and the spectral proof remain subject to mathematical review.
