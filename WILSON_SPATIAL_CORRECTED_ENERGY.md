# A positive spatial energy with a power error on Wilson variations

27 December 2026 (New York) · Proof for review · [Spatial square](WILSON_FINITE_SPIN_PROJECTION.md) · [Configuration derivatives](WILSON_FINITE_DERIVATIVE_COSTS.md) · [Consequence](WILSON_POLYNOMIAL_SUPPORT_GAP.md)

## 1. A spatially corrected list

Use [the quantitative conventions](WILSON_QUANTITATIVE_SPIN_CONTROL.md), including the moment and support conditions of §4. Use $s=\lfloor B^{1/100}\rfloor$ then $n=\lfloor s^{1/20000}\rfloor$. On $\mathscr G$ work in the common gauge and use the actual product filters of [the spatial square §1](WILSON_FINITE_SPIN_PROJECTION.md#1-finite-stencils) and [the derivative test §1](WILSON_FINITE_DERIVATIVE_COSTS.md#1-estimate). Set
$$
     f^\sharp=f+h\left[
         L_n(\Delta)\delta^*(W f+J^* r_n)+t(X\times f)\right] .
$$
All filters here are finite. The support of $f^\sharp$ is in a cube of side at most $m+C n$, and
$$
       \delta f^\sharp/h=q+U_n+V_n+Y_n,\qquad
          \|f^\sharp-f\|\le C h n^3 A\|f\| .                         \tag{1}
$$
Indeed the first equality is direct substitution. The norm follows by summing shifts and coefficient bounds on $\mathscr G$, since $r_n$ costs at most $C n A\|f\|$, $L_n$ has absolute sum $n/16$ and $t$ has absolute sum $C n^3$. No assertion that $f^\sharp$ is horizontal is needed.

Assume the integrated form $\mathcal B_b(f)$ is at most 100, with $\mathbb E\|f\|^2=1$ as in the conventions. Then
$$
 \boxed{\displaystyle
     \mathcal B_b(f)\ \ge\
          \mathbb E[{\bf1}_{\mathscr G}\|\delta f^\sharp/h\|^2]
                                              -C n^{-1/2} .}         \tag{2}
$$
In particular this bound keeps spatial variation on intermediate scales within the support. The error is additive at the given normalization.

## 2. Combining the two completions

On $\mathscr G$, by (1) and [the finite spatial formula (4)](WILSON_FINITE_SPIN_PROJECTION.md#3-the-square-before-the-configuration-derivative-test),
$$
 \begin{aligned}
     b H_U(f)+2\langle q,Y_n\rangle
       &=\|\delta f^\sharp/h\|^2+\mu_\infty\|f\|^2\\
       &\quad-2\langle U_n+V_n,Y_n\rangle-\|Y_n\|^2
                                      +O(n^{-1/2})\mathcal E(f).
 \end{aligned}
$$
For each of the last two pairings, freeze $f$ at the output and use [the quadratic tile replacement (2)](WILSON_QUANTITATIVE_SPIN_CONTROL.md#2-tile-estimates-without-a-growing-sobolev-constant). The range is $C n$ and the absolute coefficient sums in the quadratic are at most $C n^6$. The total error is at most $C n^6(s^{-1/1000}+A^2 h s)\mathcal E(f)\le C n^{-1}\mathcal E(f)$.

In the resulting Gaussian calculation $Y_n(v)$ is as in [the cell pairing (3)](WILSON_BOCHNER_CELL_SQUARE.md#2-pairing-with-the-horizontal-minimizing-field). In the mixed pairing, replacing $U_n(v),V_n(v)$ by their infinite limits costs at most $C n^{-1}|v|^2$. Indeed the multiplier on $\mathcal X$ in $Y_n$ includes one ordinary difference times $T_{k,n}$, bounded by an absolute constant since $|\sin p_k|\le\sqrt w$. Apply [the covariance comparison (2)](WILSON_FINITE_SPIN_PROJECTION.md#2-quantitative-gaussian-tails) to the other factors. Hence
$$
       -2\langle U_n+V_n,Y_n\rangle-\|Y_n\|^2
               =(4c_n-a_n)\|f\|^2+O(n^{-1})\mathcal E(f).
$$
The first mixed sign uses $Y_\infty(v)=-U(v)-V(v)$ in the Gaussian cell problem.

Integrate the resulting comparison and apply [the derivative lower bound (1)](WILSON_FINITE_DERIVATIVE_COSTS.md#1-estimate). The cost of discarding the bad event from the Hessian and any bounded multiple of $\|f\|^2$ is smaller than any fixed inverse power, and $\mathbb E[{\bf1}_{\mathscr G}\mathcal E(f)]$ is bounded. Including Ricci, the coefficient remaining with $\mathbb E\|f\|^2=1$ is
$$
      \mu_\infty+2+12G_4-\tfrac12+4c_n-2a_n
                =-48\int\frac{\sin^2 p_1}{w^2}
                                (1-p_n(w)^3)^2\,dp .
$$
This is the [exact finite loss (5)](WILSON_BOCHNER_CELL_SQUARE.md#3-the-scalar-cancellation). It has magnitude at most $C/n$ by $1-p_n^3\le3(1-w/16)^n$, the sine bound and the four-dimensional radial estimate. This proves (2).

## 3. A compactness consequence

Suppose $\mathcal B_b(f)\to0$ at this normalization. For any deterministic displacement $z$ the lifted ordinary translations obey
$$
 \left(\mathbb E[{\bf1}_{\mathscr G}
               \|f(\cdot+z)-f\|^2]\right)^{1/2}
     \le C h n^3 A+
           h|z|_1\big(\mathcal B_b(f)+C n^{-1/2}\big)^{1/2}.
$$
Use (1), telescope $f^\sharp$, and apply (2). This gives a necessary smoothness property in the common gauge of low integrated energy lists. The statement is on the lifted spatial array with zero extension. This argument gives no convergence rate for the probability of an arbitrary rare event beyond the specified moment-weighted exceptional bounds.
