# Comparing Wilson one-loop traces to a constant-field Fourier calculation

27 December 2026 (New York) · Proof for review · [Lower bound](WILSON_RELATIVE_VARIANCE_CORRECTION.md) · [Determinant evaluation](WILSON_FLAT_LOOP_DETERMINANT.md)

## 1. Uniform estimate

Use the [relative notation](WILSON_RELATIVE_COULOMB_OPERATORS.md), in particular $\kappa=B^{-1/50}$, $N=\lfloor B^{1/20}\rfloor$, $E(a)=\|a\|^2+m^2\langle a,\Delta a\rangle$. For a link list $a$ on $F$ set $a_i(x)=0$ when $(x,i)\notin F$. For $v$ a constant list of four color vectors, define $\mathcal Q_\infty(v)$ by the following Fourier traces on $\mathbb Z^4$ at constant background direction $v$. Write $g_i=e^{ip_i}-1$, $w=g^*g$ and
$$
                   C(p)=w^{-1}\big(1-gg^*/w\big)
$$
on links, with the color identity understood. For $p\ne0$ use $\mathcal L,\mathcal M$ of [the gauge differential](WILSON_RELATIVE_COULOMB_SLICE.md#3-gauge-jacobian) as symbols at the constant log list $t v$, so $\mathcal M(t,p)=w^{-1}g^*T(t v,p)$. For the action use $D_v(p),K_v(p)$ of the [Taylor definitions](WILSON_SMOOTHED_WILSON_HESSIAN.md#2-taylor-notation) on this translation-invariant lattice. They are the coefficient of $t$ and of $t^2$ respectively in the Fourier Hessian at $t v$. Put
$$
 \begin{aligned}
 \mathcal Q_\infty(v)=\int\big[
    &-\operatorname{Re}\operatorname{tr}
         (\mathcal L''-(\mathcal L')^2+\mathcal M''-(\mathcal M')^2)\\
    &+\operatorname{tr}(C K_v)
        -\tfrac12\operatorname{tr}(C D_v C D_v)\big]\,dp ,             \tag{1}
 \end{aligned}
$$
where primes differentiate in $t$ at zero, the link determinant includes all link directions, and Fourier measure is normalized on $[-\pi,\pi]^4$. Only this integrated expression is needed, with values at zero irrelevant. We claim
$$
    \boxed{\displaystyle
       \left|\mathcal Q_{\kappa,m}(a)-
                \sum_x\mathcal Q_\infty(a(x))\right|
                               \le C B^{-1/100} E(a) .}               \tag{2}
$$
In particular the error is measured in terms of the spatial variation of $a$. This use of a slowly varying test is essential for keeping the comparison uniform.

## 2. Truncation of the action contractions

Use $H=1-\Delta/16$, $\widetilde H=1-(\Delta+\kappa)/17$ and
$$
      L_N(t)=\tfrac1{16}\sum_{k<N}(1-t/16)^k,\qquad
        \widetilde L_N=\tfrac1{17}\sum_{k<N}\widetilde H^k.
$$
The finite covariance
$$
  C_N=(1-H^N)(1-\widetilde H^N) C_\kappa
       =\big(1-H^N-d_0 L_N(\Delta_0)d_0^*\big)\widetilde L_N
$$
has range at most $C N$. In fact $(1-H^N)(1-P)=d_0 L_N(\Delta_0)d_0^*$ by intertwining. It obeys $0\preceq C_N\preceq C_\kappa$ since the commuting heat multipliers lie between zero and one. The remainder $E_N=C_\kappa-C_N$ is bounded in positive order by
$$
                  \big(H^N+(1-\Delta/17)^N\big)\Delta^{-1}.
$$
Thus every entry of $E_N$ is $O(N^{-1})$ by [the diagonal tail (6)](WILSON_RELATIVE_COULOMB_OPERATORS.md#3-finite-smoothing-and-spectral-tails) and Cauchy, with identical proof for 17.

The sum of absolute entries of each of $K_a,D_a^2$ is bounded by $C\|a\|^2$. The first is a bounded-range quadratic list, and for the second square the absolute row sums of $D_a$ and sum using its bounded number of terms per row. Hence replacing $C_\kappa$ in the first action trace costs at most $C N^{-1}\|a\|^2$. For the trace with two covariances its change equals
$$
      \operatorname{Tr}\big(E_N D_a(C_\kappa+C_N)D_a\big)
                    \le 2\kappa^{-1}\operatorname{Tr}(E_N D_a^2)
                    \le C(\kappa N)^{-1}\|a\|^2 .
$$
The expression is nonnegative by positivity and symmetry.

## 3. Truncation of the gauge volume

Write $\mathcal M',\mathcal M''$ for derivatives at zero along $a$ in the finite box, $H_0=1-\Delta_0/16$, $p=1-H_0^N$ here only. Since $\mathcal M(0)=1$, the vertex determinant contribution is $-\operatorname{Tr}(\mathcal M''-(\mathcal M')^2)$. Replace each differentiated $\mathcal M$ by $\mathcal M' p$ or $\mathcal M'' p$ respectively. This costs at most $C N^{-1/2}\|a\|^2$. Indeed
$$
     \|\mathcal M' H_0^N\|_{\rm HS}\le C N^{-1/2}\|a\|,
        \qquad
     \|\mathcal M'' H_0^N\|_{\rm tr}\le C N^{-1/2}\|a\|^2 .
$$
Use [the derivative row proof](WILSON_RELATIVE_GAUGE_JACOBIAN.md#2-uniform-derivative-bounds), with endpoint rows of $\Delta_0^{-1/2}H_0^N$ now of length at most $C N^{-1/2}$ by the diagonal tail at $2N$. Apply the Hilbert–Schmidt product inequality and the corresponding initial bounds without $H_0^N$. By cyclicity the resulting volume traces are exactly the linear trace of $d_0^* T'' L_N(\Delta_0)$ and the trace of the square of $d_0^* T' L_N(\Delta_0)$ with the stated signs. Here $T',T''$ are derivatives in direction $a$ at zero. No truncation is needed for the link determinant.

## 4. Freezing the direction in finite traces

Expand the truncated traces as spatial sums. Each summand is a linear combination of products of two entries of $a$ within distance $C N$ of the base. The total absolute coefficient per base, and the sum bound usable after summing over bases, are at most $C N^2\kappa^{-2}$ in the following sense. Away from the boundary these are translation-invariant sums with that absolute coefficient bound. At the boundary each of the same path shapes can be omitted or reflected. The row bound below handles both possibilities.

The lazy walks have weights of total mass at most one per step. On a zero-boundary end use killing, and on a free end use a reflected walk. For a uniform estimate on quadratic sums **near the boundary** one can also avoid any path multiplicity bound. The absolute entries of each heat kernel are dominated by a symmetric substochastic matrix. Each $L_N$ has absolute row and column sums at most $C N$, and $\widetilde L_N$ at most $\kappa^{-1}$. Each local difference has absolute row and column sums bounded by a constant. Thus $C_N$ has an absolute majorant with row and column sums at most $C N\kappa^{-1}$. An insertion linear in $a$ from $D_a$ or $T'$ is a finite sum of bounded shifts and multiplications by entries of $a$, and the quadratic insertions are finite sums with two such multiplications. The same description holds at the boundary with partial shifts. Bound the product of the two entries of $a$ by half the sum of their squares. Cyclically put each square at the start and bound the remaining diagonal coefficient by the product of the absolute row sum bounds. Consequently bases in the strip $E_{cN}$ cost in total at most
$$
          C N^2\kappa^{-2}\|{\bf1}_{E_{c'N}}a\|^2
                  \le C N^2\kappa^{-2}(N/m) E(a) ,
$$
where $c'$ covers every possible displacement. This proof uses only range and row sums. It covers any omitted links or paths as well as the corresponding frozen full-lattice sums in that strip.

In the interior take $c$ larger than all stencil range constants. The coefficients are exactly the infinite-lattice finite polynomials and the bound $C N^2\kappa^{-2}$ follows by convolution of absolute coefficients. Bring both entries to the base site, using [the zero-extension shift bound after (8)](WILSON_RELATIVE_COULOMB_OPERATORS.md#3-finite-smoothing-and-spectral-tails) and Cauchy. The cost after summation is at most
$$
                 C N^2\kappa^{-2}\sqrt{N/m}\,E(a) .                  \tag{3}
$$
Place these frozen expressions at every base using the strip estimate, padding missing entries by zero. Traces based at interior vertices or links can all be summed with the same site set this way. For the frozen polynomials, the sum of the diagonal blocks per base is the normalized Fourier integral of the symbol trace.

## 5. Full Fourier integrals

At constant direction $v$ the action multipliers satisfy
$$
         \|D_v(p)\|\le C |v|\sqrt{w},\qquad
                       \|K_v(p)\|\le C |v|^2 .
$$
Indeed in the cubic $dX\cdot Q(X)$ a difference on a constant vanishes, leaving a curl on one varied list. All other stencils are bounded. The gauge terms have $\|\mathcal M'(p)\|\le C |v|/\sqrt w$, $\|\mathcal M''(p)\|\le C |v|^2$ by the explicit endpoint formula for $T$ and its linear first-order term. Thus (1) is integrable in dimension four, with absolute value of its integrand at most $C |v|^2/w$.

In the link contractions the finite covariance is the full $C(p)$ multiplied by
$$
       \frac{w}{w+\kappa}\big(1-(1-w/16)^N\big)
                              \big(1-(1-(w+\kappa)/17)^N\big).
$$
In each gauge derivative trace factor the scalar multiplier relative to the full one is $1-(1-w/16)^N$. Thus the total error of passing from these truncated integrals to (1) is at most
$$
       C |v|^2\int\frac1w
             \left(e^{-cN w}+\frac{\kappa}{w+\kappa}\right)dp
               \le C' |v|^2\big(N^{-1}+\kappa\log(2/\kappa)\big).
$$
Use the four-dimensional radial estimate near zero and boundedness elsewhere. Sum over $v=a(x)$ and combine with §§2–4. Each of $(\kappa N)^{-1}, N^{-1/2}, N^2\kappa^{-2}\sqrt{N/m}$ and $\kappa\log(2/\kappa)$ is $O(B^{-1/100})$. This proves (2).

