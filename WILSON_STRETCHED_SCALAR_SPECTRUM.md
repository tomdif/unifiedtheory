# The scalar transfer edge below a stretched exponential

29 December 2026 · Proposed deduction for review · [Product series](WILSON_STRETCHED_PRODUCT_SERIES.md) · [Transfer argument](WILSON_POLYNOMIAL_WILSON_SPECTRUM.md)

## 1. The length interval

Use the same symmetric scalar $A_b$, transfer representation, state and normalizations as in [the polynomial spectral calculation (1)](WILSON_POLYNOMIAL_WILSON_SPECTRUM.md#1-a-direct-upper-bound-for-the-scalar-energy). Let $B=\sqrt b$ and write
$$
         t_B=B^{1/100000}=b^{1/200000},\qquad S=e^{t_B}.
$$
For every fixed $\ell>0$ we obtain, with $D\to\infty$ and $D\le S^\ell$, at scaled displacements $(n,y)/D\to(t,x)$, $t>0$,
$$
       D^8 C_b(n,y)\longrightarrow \frac9{\pi^4(t^2+|x|^2)^4},
      \qquad C_b(n,y)=\mathbb E A_b(0) A_b(n,y).                     \tag{1}
$$
Moreover the atom at zero transfer energy and the bottom of the scalar's positive spectral support obey
$$
       \boxed{\displaystyle a_b=o(e^{-\ell t_B}),\qquad
                       \gamma_A(b)=o(e^{-\ell t_B}) }                \tag{2}
$$
for each such $\ell$. The bounds allow $\gamma_A(b)=0$.

To justify using arbitrary fixed multiples of $t_B$, replace it throughout the [growing-order argument](WILSON_UNIFORM_JOINT_ITERATION.md#1-setup) and its applications by $u_B=\ell' t_B$ for fixed $\ell'>\ell+1$ and use $N=\lceil u_B^4\rceil$. In the norm estimates $\log L\le 3u_B$, $C_p(2+N+T)\le B^{5/100000}$ for large $B$, and $u_B^4\log B$ still dominates $u_B^3$. In the [chart construction](WILSON_STRETCHED_WILSON_CHARTS.md#1-statement-and-schedule) factors of $\ell'$ multiply only fixed constants in the strict exponent inequalities. The logarithm of the accumulated failure multiplier remains $O_{\ell'}(t_B^2)$ and $B^{\xi/6}/u_B^3\to\infty$. This gives [the pair estimate (2)](WILSON_STRETCHED_PRODUCT_SERIES.md#1-result) to $S^{\ell'}$. This argument changes the **length** of the calculation, keeping the actual coupling fixed.

In particular at every displacement used in (1), all finitely many bounded offsets for the scalar have $m\asymp D$ and $m\le S^{\ell'}$. The scaled pair error is $O(B^{-9/5})$. Sum the free terms using the continuum projector as in [the direct spectral argument](WILSON_POLYNOMIAL_WILSON_SPECTRUM.md#1-a-direct-upper-bound-for-the-scalar-energy). This proves (1). By positivity $a_b\le C_b(n,0)$, hence the first assertion of (2) by choosing $n$ at a larger fixed power of $S$. The positive part is nonempty by (1). For $n=\lfloor S^{\ell+1}\rfloor$, the ratio of $C_b(n,0)-a_b$ to $C_b(2n,0)-a_b$ is $2^8+o(1)$, giving
$$
                  0\le \gamma_A(b)\le(8\log 2+o(1))/n .
$$
This proves (2).

## 2. Positive energies and the obstruction

As in [the positive measure argument](WILSON_POLYNOMIAL_WILSON_SPECTRUM.md#2-the-positive-scalar-measure), (1) at all $t>0$ and the negligible atom imply the following statement. The positive spectral measure with weights multiplied by $D^8$ in the coordinates $E=D\lambda$, $p=D q$ converges weakly after each fixed positive time tilt to the tilt of
$$
                \frac{3m^5}{512\pi^5}\,dm\,\frac{d^3p}{E},
                      \qquad E=\sqrt{m^2+|p|^2}.
$$
In particular every fixed interval of strictly positive energies has nonzero limiting weight. The argument requires tightness only at positive times, supplied by the smaller positive time bound and spatial averaging at distances $O(D)$ in (1). For the full energy marginal one can integrate over the spatial momentum and obtains $9E^7dE/(7!\pi^4)$ before the tilt.

Thus if the spectral estimate sought is a **lattice** lower bound $\gamma_{\rm full}(b)\ge c/D(b)$ on the full positive spectrum with $c>0$ and this scalar present, it requires
$$
                         (\log D(b))/b^{1/200000}\longrightarrow+\infty .
$$
Indeed $\gamma_{\rm full}\le\gamma_A$. This condition is compatible with $D(b)$ exponential in $b$. A limiting lower bound after rescaling is a separate question if some states lose all their weight.

A second limitation is that the coefficient estimates permit an order-dependent error much larger than an exponentially small physical effect. For instance deletion of masses $0<m<e^{-c b}$ from the displayed limiting profile, viewed as a comparison measure in lattice coordinates, gives a change at positive time $n$ bounded by $C e^{-6cb}/n^2$ as in [the measure example](WILSON_POLYNOMIAL_WILSON_SPECTRUM.md#3-limits-of-this-conclusion). Even multiplication by an arbitrary fixed power of $S$ cannot separate those measures through the errors above. This comparison makes no assertion that such deletions preserve the Wilson equations. A lower bound at physical distances still requires a dynamical input.

