# A conditional Bochner rate for Wilson heat in a four-dimensional box

27 December 2026 (New York) · Proof for review · [Interior tests](WILSON_INTERIOR_WARD_TESTS.md) · [Spectral consequence](WILSON_CONDITIONAL_SPECTRAL_BAND.md)

## 1. Result

Take the homogeneous four-dimensional $SU(2)$ Wilson law with coefficient $b$, $B=\sqrt b$ tending to infinity, all periods greater than $400m$ and
$$
                            B\le m\le B^{6/5}/3 .
$$
For $I=\{1,\ldots,m\}^4$ free the links $F$ with at least one endpoint in $I$. Take any field supported in $F$, smooth in those links and measurable in the others, equivariant and horizontal under vertex gauge transformations at $I$ only, as in [the free link conventions](WILSON_RELATIVE_WILSON_EDGES.md#1-geometry-and-hypotheses). Use counting norms and expectations over the full Wilson law. Suppose, with fixed $p>1$ and $C,D<\infty$,
$$
        V=\|f\|^2,\qquad 0<\mathbb E V<\infty,\qquad
                           \|V/\mathbb E V\|_{L^p}\le C b^D .
$$
Then for sufficiently large $B$,
$$
  \boxed{\displaystyle
    \mathcal R_F(f):=
    \frac{\mathbb E[\|\nabla^{\rm conf}_F f\|_{\rm HS}^2+
                          2\|f\|^2+b\,\operatorname{Hess}S_4(f,f)]}
         {\mathbb E V}
        \ \ge\ \frac{3\pi^2 b}{m^2}-C' B^{-1/4000000} .}              \tag{1}
$$
The constants and lower threshold may depend on the fixed moment parameters. Only derivatives in the free links occur. For a reading $u$ invariant at $I$, use the conditional generator on those links,
$$
       \mathscr L_F=-\Delta_F+b\,\nabla_F S_4\cdot\nabla_F.
$$
For $f=\nabla_F u$ the quotient is $\mathbb E|\mathscr L_F u|^2/\mathbb E|\nabla_F u|^2$, by [the integrated Bochner formula](WILSON_INTEGRATED_BOCHNER.md#1-the-operator-and-normalization) applied on each compact conditional product. Gradients satisfy the required symmetry by differentiating invariance and using the isometric gauge action. For such readings dependence on exterior links is unrestricted.

## 2. Proof

Rescale $f$ and use $m^{-4}$ weights once so that $\mathbb E\|f\|^2=1$ as in [the interior tests](WILSON_INTERIOR_WARD_TESTS.md#1-conditional-hypotheses-and-estimate). The ratio is unchanged. We can assume $\mathcal R_F\le100$, as the right side of (1) is at most $3\pi^2$. On the regular event set
$$
        f^\sharp=f+h\left[
           L_n(\Delta)\delta^*(W f+J^* r_n)+t(X\times f)\right] ,
$$
using the [relative projection notation](WILSON_RELATIVE_SPIN_SQUARE.md#2-local-gradient-projection) and [the derivative stencil](WILSON_INTERIOR_WARD_TESTS.md#1-conditional-hypotheses-and-estimate). The correction has norm at most $C h n^3 A\|f\|$ and $f^\sharp$ is supported on a cube of side at most $m+C n$ by the absolute coefficient and support bounds. The full difference $\delta f^\sharp/h$ agrees with $q+U_n+V_n+Y_n$ in every entry $\ell\ne i$.

Using [the relative spatial square (3)](WILSON_RELATIVE_SPIN_SQUARE.md#2-local-gradient-projection) and [the interior derivative bound (2)](WILSON_INTERIOR_WARD_TESTS.md#1-conditional-hypotheses-and-estimate), we get
$$
       \mathcal R_F\ge
        \mathbb E[{\bf1}_{\mathscr G}\|q+U_n+V_n+Y_n\|^2]
                                                 -C n^{-1/2}.         \tag{2}
$$
For detail the difference from the indicated square has lower bound, up to $O(n^{-1/2})$,
$$
   (3/2-36G_4)+2+(12G_4-1/2)-a_n
          -\mathbb E[{\bf1}_{\mathscr G}
                     (2\langle U_n+V_n,Y_n\rangle+\|Y_n\|^2)] .
$$
The last subtracted term including its sign is $4c_n-a_n+O(n^{-1})$ by [the full Gaussian computation §2](WILSON_SPATIAL_CORRECTED_ENERGY.md#2-combining-the-two-completions) using [the trace and product estimates](WILSON_RELATIVE_WILSON_EDGES.md#3-trace-and-products) at cost $C n^6(s^{-1/1000}+A^2\sqrt h\,s)$ in expectation. In these pairings all corrections are still full finite convolutions. Thus [the same scalar cancellation (5)](WILSON_BOCHNER_CELL_SQUARE.md#3-the-scalar-cancellation) leaves an error $O(n^{-1})$. The norm and expected energy errors on removing the exceptional set are as in (1) of the interior tests.

Retain only entries $\ell\ne i$ of the square in (2). On the enlarged cube of side $M\le m+C n$ the three separate one-dimensional zero-extension sine inequalities for each $i$ give
$$
     b\sum_i\sum_{\ell\ne i}\|\delta_\ell f^\sharp_i\|^2
          \ge 12 b\sin^2\!\left(\frac{\pi}{2(M+1)}\right)
                                             \|f^\sharp\|^2 .
$$
Its coefficient is at least $(3\pi^2 b/m^2)(1-C(n+1)/m)$. The expected norm square on the regular event is at least $1-C h n^3 A-O(B^{-1})$. Since $n=\lfloor\lfloor B^{1/100}\rfloor^{1/20000}\rfloor$ and $A=B^{10^{-9}}$, these losses are $O(n^{-1})$, and (1) follows from (2).

## 3. Flat check on the constant

At the identity the relative kinetic energy admits the constraint-satisfying field with one component $i$ constant along the entire free $i$-line and proportional to $\prod_{j\ne i}\sin(\pi x_j/(m+1))$ in the other coordinates. Take one fixed color and set all other link directions to zero. Its ordinary divergence in $I$ is zero. Its spatial quotient is exactly $12 b\sin^2(\pi/(2(m+1)))$. Thus no larger leading coefficient follows from the flat spatial comparison on relative lists alone. Attainment of (1) by actual sampled gradients is a separate issue.

