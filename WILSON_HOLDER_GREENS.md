# The physical Green function at a curved stationary history

26 December 2026 · Proof for review · [Stationary lifts](WILSON_COVARIANT_LIFTS.md) · [Flat Hölder estimate](WILSON_HOLDER_CURVATURE.md) · [Absolute minimum](WILSON_ISOTROPIC_MINIMUM.md)

## 1. Result

Use the four-dimensional $SU(2)$ Wilson stack of the preceding links, with isotropic transverse paths, classical pin precision 12 and $c=1/401$. Work at its absolute minimum for $\delta_s=\max_p|1-V_p|$ sufficiently small. Write $G_{ik}$ for the inverse of the joint Hessian on the gauge quotient, represented on links at levels $i,k$ in the **interpolated tangent section** of §2. The common leading coefficient has been removed. Denote by $\mathfrak d_i$ the derivative of the imaginary plaquette vector in this section. Put $N_i=2^{s-i}$, and use ordinary counting $\ell^2$ on each level.

**Theorem.** With constants independent of $s$ and the periods, the operator norms between two final cells $X,Y$ satisfy, for $i,k<s$,
$$
 \boxed{\begin{aligned}
   \|G_{ik}(X,Y)\| &\le C N_iN_k e^{-c' d(X,Y)},\\
   \|(\mathfrak d_i G_{ik})(X,Y)\| &\le C N_k e^{-c'd(X,Y)},\\
   \|(\mathfrak d_i G_{ik}\mathfrak d_k^*)(X,Y)\|
                                         &\le C e^{-c'd(X,Y)} .
 \end{aligned}}                                                       \tag{1}
$$
The same first estimate on the direct sum of all integrated levels has prefactor $C4^s$. The last bound does not grow linearly in $s$.

For a face field $f$ on level $i$ put
$$
 \|f\|_{C^\alpha(U^i,N_i)}=\|f\|_\infty+
      \sup_{\substack{x,y\\0<d(x,y)\le N_i}}
       \frac{|f(x)-\mathsf T^i_{x\leftarrow y}f(y)|}
                      {(d(x,y)/N_i)^\alpha}.
$$
Use the supremum over shortest transports. For $0<\alpha<\eta=1-\log_2\sqrt{35/18}$, in particular for $\alpha=1/2$,
$$
        \|\mathfrak d_i G_{ii}\mathfrak d_i^* f\|_{C^\alpha(U^i,N_i)}
                             \le C_\alpha\|f\|_{C^\alpha(U^i,N_i)}.    \tag{2}
$$
There is also an absolute comparison with the flat kernel. Use $D_i^0=I$, $D_i^1=\mathfrak d_i$ as superscripts indicating the leg, and let $K_i^{ab}=D_i^a G_{ii}(D_i^b)^*$ for $a,b=0,1$. Use $K_{i,\rm fl}^{ab}$ for the same expression at identity and lift each entry by a shortest transport directly in $U^i$ on the cover before summation over periodic images. With the exponential row **and** column norm $|T|_\rho$ using weight $e^{\rho d(x,y)/N_i}$,
$$
        \boxed{\displaystyle
       |K_i^{ab}-[K_{i,\rm fl}^{ab}]_{U^i}|_\rho
                            \le C\delta_s N_i^{\,2-a-b}.}             \tag{3}
$$
Thus even for two curvature legs the absolute **difference** has no logarithmic loss, though the absolute sums of the two kernels individually are only bounded here by $C(s-i)$.

These results give a physical, gauge-dependent formulation of the uniform curved estimates sought in [MH1X](mass_gap_swarm_20261221/route_a_pressure/MECHANISM_HUNT1X_ALL_ALIAS_PROPAGATOR_AND_SADREG_CLOSURE.md). The chosen section is part of the result. We do not substitute the shifted full-rank Gaussian inverse for the physical one, or deduce a small ordinary difference from small curvature.

## 2. Diagonalizing the Hessian on the quotient

Use the minimizing history $U^l$ and notation of [the tangent lift theorem](WILSON_COVARIANT_LIFTS.md). For each $j<s$ let $\xi_j$ have zero tree-link coordinates and be arbitrary on the free links of that one step. Define a tangent to the full stack by
$$
            a_s=0,\qquad a_j=\xi_j+J_j^U a_{j+1}.
$$
A vertical transformation at level $j$ vanishing on its coarse roots acts freely on its tree links and is uniquely determined by their variations. Given an arbitrary tangent, start at $s-1$ and move downwards. Correct its tree links at $j$ by that vertical transformation so $a_j-J_j^U a_{j+1}$ has zero tree part. Extend the transformation to all earlier levels by assigning the corresponding gauge parameters at coinciding sites. This does not change levels above $j$. Uniqueness in this procedure also follows by counting the independent site parameters or by fixing the remaining ones in the same descending order. Thus this is a linear section for the full gauge quotient.

By the stationary lift equations, the quadratic form in these coordinates is $\sum_{j<s}\langle\xi_j,H_j\xi_j\rangle$, with the one-step pivots of [§2 of the lift proof](WILSON_COVARIANT_LIFTS.md#2-one-step). Indeed complete each square in order starting at the finest end. The vertical correction in the lift has zero pairing with the fine and mixed Hessians, and the remaining Schur complement is exactly the Hessian of $A_{j+1}$ plus the higher pins. The coordinate chain rule has no fine first-derivative term by stationarity. Write $C_j$ for $H_j^{-1}$ extended by zero on the cell tree links. We have
$$
      G_{ik}=\sum_{j=\max(i,k)}^{s-1} P^U_{ij} C_j(P^U_{kj})^*,
                    \qquad |C_j(X,Y)|\le C e^{-c d_j(X,Y)},           \tag{4}
$$
where $d_j$ uses level-$j$ units. A face leg replaces $P^U$ by $R^U$. This is the covariance on the represented tangent subspace, equivalently the inverse quadratic form on sources restricted to the section. It agrees with any other section on gauge-invariant linear sources. No change to the background minimizer or its prices was made.

## 3. Absolute comparison

Fix $i$ and abbreviate $N=N_i$, $n=2^{j-i}$. For $a=0,1$ let $L_j^a$ denote respectively $P^U_{ij},R^U_{ij}$. The [row comparison (1)](WILSON_COVARIANT_LIFTS.md#1-the-gauge-of-a-variation-matters) gives row bounds $C n^{-1-a}$ and column bounds $C n^{3-a}$, both with a fixed exponential at distance scale $n$. For columns use counting volume $O(n^4)$ and a smaller exponent. The errors from the transported flat versions have an extra $\delta_j$, and those for the pivots $C_j$ an extra $\delta_{j+1}$. Consequently the $j$ summand of $K_i^{ab}$ has absolute row and column bound $C n^{2-a-b}$. Replacing the factors by their respective flat lifts costs $C\delta_{j+1} n^{2-a-b}$ in that bound, by the prefix curvature estimate
$$
                    \delta_l\le C4^{-(j-l)}\delta_j\quad(l\le j).     \tag{5}
$$
All weights can be taken at scale $n$ here since the pivot connects level-$j$ sites.

Compare the resulting concatenated transport with the direct one on the lower level $i$. Project the direct path up to level $j$ by [the transport estimate (10)](WILSON_COVARIANT_LIFTS.md#4-changing-scales-without-changing-the-comparison-frame). The cost is $\le C(1+d_i(x,y)/n)^2\delta_j$. For the other path the two outer factors are lifted on level $j$ and the middle one on $j+1$. Replace the two outer transports by pullbacks one more step, and project the direct one likewise. Compare the paths with common endpoints by elementary swaps on level $j+1$. The total error is bounded by $C\delta_{j+1}$ times a quadratic polynomial in the three path lengths measured at their respective upper levels and $d_i(x,y)/n$. All such factors are absorbed in the spare exponent. The center link frames at successive ancestors agree by the background trees. This compares like cover displacements, including those that wind after periodization.

After these replacements the kernel is the direct lift of the flat summand. Since $\delta_{j+1}\le C(2n/N)^2\delta_s$, summing the differences costs at most
$$
                  C \sum_{j=i}^{s-1} \delta_{j+1} n^{2-a-b}
                       \le C'\delta_s N^{2-a-b},
$$
as claimed in (3). For the uncorrected bound this argument yields $C N^{2-a-b}$ when $a+b<2$, and $C(s-i)$ otherwise.

## 4. Cancellation at a curved background

The column sum of the flat curvature response $R_{ij}$ is zero componentwise, by exact curl on the lower lattice. For a fixed level-$j$ site $X$ put $x_0=n X$ in level-$i$ units. In a covariantly constant input test at $X$ the defect of cancellation has the following bound on the cover:
$$
 \left\|\sum_y R^U_{ij}(y,X)^* \mathsf T^i_{y\leftarrow x_0}\right\|
                          \le C n^2\delta_j.                          \tag{6}
$$
First replace $R^U$ by the lift of $R_{ij}$, with that error by the column comparison. Project the transports to level $j$ by the same path argument as in §3. Their discrepancy from inverse outer-leg paths costs $C(1+|y-x_0|_1/n)^2\delta_j$. Sum with the flat exponential column bound. What remains is the zero sum. One may use any shortest transport for each pair of cover endpoints.

For $\|f\|_{C^\alpha(U^i,N)}\le1$, (6) and the column bound give
$$
             |((R^U_{ij})^* f)(X)|
                    \le C n^2\big(\delta_j+(n/N)^\alpha\big)
                    \le C' n^2 (n/N)^\alpha.                         \tag{7}
$$
Indeed subtract the transported value $f(x_0)$. At distance $r$ the change costs $C(r/N)^\alpha$. This applies also to periodic $f$ lifted to the cover: at $r$ beyond half the shortest period use the sup norm, since the shortest lower period is at least $N$. Thus winding displacements cause no loss. The last inequality uses (5) and $\alpha<2$.

Multiplying by $C_j$ and the other response row, the $j$ summand of the output has norm at most $C(n/N)^\alpha$. By [the common-anchor increment (2)](WILSON_COVARIANT_LIFTS.md#5-increments-with-a-common-anchor) its transported increment at distance $t$ costs at most
$$
                 C(n/N)^\alpha\min\{1,(t/n)^\eta\}.
$$
Use the value bound if $t>n$. Sum the dyadic series at $n=t$ as in [the flat proof §4](WILSON_HOLDER_CURVATURE.md#4-summation-in-hölder-norm). This proves (2).


## 5. Energy bounds with an exponential weight

Use the same real function $\psi$ on the final continuous torus at all levels, with Lipschitz constant at most a small $\kappa>0$. Write $w_l(x)=\exp(\psi(x/N_l))$. All bounds below apply for either sign of $\psi$. Multiplication by $w_j$ and $w_j^{-1}$ on the two sides of $C_j$ leaves a uniformly bounded operator by (4). Let
$$
        \widehat R_{ij}=w_i R^U_{ij} w_j^{-1},\qquad
        \widehat P_{ij}=w_i P^U_{ij} w_j^{-1}.
$$
The row, column and increment bounds for $\widehat R$ persist, with a reduction of the exponent, since the weight ratio is at most $\exp(\kappa d_i(y,nX)/N)$ and changes relatively by $O(t/N)$ over $t\le n$. In (6) the weighted error becomes $C n^2(\delta_j+n/N)$ by subtracting the value of the ratio at $x_0$ and using the spare exponential. These statements can first be used on the cover with the lifted periodic weights.

We need the operator taking **all independent scales** to a curvature:
$$
              \mathscr R_i(v)=\sum_{j=i}^{s-1}\widehat R_{ij} v_j,
                  \qquad \|\mathscr R_i\|_{2\to2}\le C .              \tag{8}
$$
Here the source norm is the square root of the sum of the squared counting norms on the different grids. To prove (8), take $i\le h\le j$, $r=2^{h-i}$, $n=2^{j-i}$. At sites $X$ of level $h$ and $Y$ of level $j$ one has on the cover
$$
      |(\widehat R_{ih}^*\widehat R_{ij})(X,Y)|
        \le C(r/n)^{2+\eta}\exp(-c|rX-nY|_1/n).                       \tag{9}
$$
In the sum over a lower site $y$ subtract from the second row at $y$ its value at $x_0=rX$ transported from there. The subtracted part costs
$$
   C r^2(\delta_h+r/N)n^{-2}\exp(-c|rX-nY|_1/n),
$$
which obeys (9) by (5) and $r/N\le(r/n)^\eta$. For the difference use the row increment estimate with $t=|y-x_0|_1$. When $t\le n$ this costs $Cn^{-2}(t/n)^\eta$ times the indicated exponential. When $t>n$ use the two row estimates with an extra factor at most $C e^{c t/n}$ by the triangle inequality, choosing $c$ smaller than the exponent on the first column. The sum of the first column times $(t/n)^\eta e^{c t/n}$ is at most $C r^2(r/n)^\eta$ by its exponential decay at scale $r$. This proves (9).

Summing that bound over $Y$ costs $C(r/n)^{2+\eta}$ and over $X$ costs $C(r/n)^{2+\eta}(n/r)^4$. These are bounds also after summing periodic images. The row-column inequality gives
$$
         \|\widehat R_{ih}^*\widehat R_{ij}\|_{2\to2}
                                    \le C 2^{-\eta|j-h|}.
$$
By adjunction this includes the other order. Sum the scalar convolution in $h,j$ against $\|v_h\|_2\|v_j\|_2$ to obtain (8).

For links define $\mathscr L_i$ in the same way with $\widehat P_{ij}$. Its norm is at most $C N_i$ since the weighted row and column bounds give $\|\widehat P_{ij}\|_{2\to2}\le C2^{j-i}$ and the squared geometric series is bounded by $C N_i^2$. Define it to vanish on sources with $j<i$, likewise for $\mathscr R_i$. Apply (4) with these left maps and the adjoints of the right maps constructed with the **opposite** weight. The middle operator is the direct sum of $w_j C_j w_j^{-1}$. This gives the three bounds of (1) for the weighted whole-space operators without the distance factors. The stacked link map has norm at most $C(\sum_i N_i^2)^{1/2}\le C'2^s$, giving the direct-sum assertion.

Finally choose $\psi$ proportional to distance from the source cell. Within either unit final cell its variation is bounded. Restricting the weighted bound to the two cells gives the exponentials in (1). Summing over cells also gives an exponentially weighted row norm of cell operator norms at any sufficiently small positive exponent.

## 6. Limits of the conclusion

The proof concerns the actual physical quadratic form at a regular absolute minimum. It controls the inverse across all scales without an assumed microscopic chart in which every background link is close to identity. It does not prove a complex continuation of the full inverse uniformly through the same domain, control fluctuation integrals about rough exterior data, or estimate the errors of quantum iteration for a number of steps proportional to the bare coupling. In particular the scale $N_i$ in (1) is a prescribed blocking length. Exponential decay in units of that length for a **pinned** inverse gives no decay estimate for the remaining unpinned variables.


The [finite diagnostic](scripts/wilson_holder_greens.py) directly walks all 632 directed paths for a two-cell final torus and differentiates the normalized pin and Wilson gradients by complex steps. The [record](data/wilson_holder_greens.json) compares the tangent equations, Schur complement, gauge laws and stationary derivatives, the latter also by re-solving at two displaced real endpoints. The [Lean file](UnifiedTheory/Audit/WilsonHolderGreens.lean) checks the nonlinear scalar bootstrap of the stationary proof, weight and scaling inequalities and the final finite convolution. These checks do not formalize the kernel estimates.
