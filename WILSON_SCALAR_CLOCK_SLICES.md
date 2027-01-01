# Plane correlations of a shrinking scalar reading at fixed mass

29 December 2026 · Proof for review · [Scalar result](WILSON_SCALAR_CLOCK_RIGIDITY.md) · [Angular argument](WILSON_SCALAR_CLOCK_HARMONICS.md)

## 1. A point limit with lattice symmetries

Use translation-invariant infinite-lattice laws with the [axial and diagonal reflection hypotheses](WILSON_CROSS_CLOCK_SPECTRUM.md#1-reflected-spaces), invariant under signed coordinate permutations. Let $D\to\infty$ be the number of lattice steps per unit. Take real square-integrable marks $A_D$ supported within radius $o(D)$ of zero and invariant under signed coordinate permutations about zero. They can have divergent ordinary norms. Write
$$
                      C_D(z)=\mathbb E[A_D\,\tau_z A_D].
$$
Assume that at every fixed $t>0$ the numbers $C_D(\lfloor Dt\rfloor e_0)$ are bounded along the sequence, where $e_0$ is a time axis. This assumption can be made only on a sequence $t_n\downarrow0$ by transfer monotonicity beyond the mark. The invariant component, if present, is included in the bound. We can subtract ordinary means in defining $A_D$.

For either normal $c=e_0$ or $e_0+e_i$, take a positive-side representative by shifting the mark by $j_D c$, $j_D=o(D)$ large enough for the support. Since $\theta_c A_D=A_D$, the reflected two-point function after $n$ further normal steps and a wall shift $y$ is $C_D((2j_D+n)c+y)$. Thus at a prescribed positive normal separation the correlation has a positive spectral integral at $y=0$. Its absolute value at any wall displacement is at most this quantity. In particular
$$
       0\le C_D(k(e_0+e_i))\le C_D(k e_0)
$$
when $k$ exceeds the two support offsets. The same bounds hold after permuting the axes. Thus [the reflected norm condition](WILSON_CLOCK_CONE_LIMITS.md#1-measures-and-assumptions) holds for the whole translated and reflected family. For the original marks every positive physical separation is allowed. For translations take the displacement in that condition large enough to overcome the bounded possible amount translated back along the normal. In a diagonal clock a translation may be on the other parity layer. Its reflected norm is still $C_D(kc)$ with integer $k$ since $\theta_c$ is a lattice mirror and the displacement between reflected centers is a multiple of $c$.

Take any common subsequence giving axial and diagonal vague limits at finite scaled energies. It exists by [the same compactness argument](WILSON_CLOCK_CONE_LIMITS.md#1-measures-and-assumptions), with exponential tightness after each fixed positive tilt. In the axial limit denote the **full** positively measured spectrum by $\nu$ for this mark, with scaled variables $(E,p_i,s)$, where $s$ denotes the other two momenta. In the diagonal limit write $(E',p',s')$ for the scaled energy of a diagonal step and momentum of its opposite wall step, **both divided by $\sqrt2$**, and the unchanged spectators. The measure there is $\nu'$. Both satisfy the Euclidean cone by [spectator iteration](WILSON_SPECTATOR_MASS.md#1-the-cost-of-keeping-one-momentum) and passage to the limit. In particular the invariant mass $m\ge0$ is given by $m^2=E^2-p_i^2-|s|^2$ and the corresponding primed formula.

## 2. Equality and positivity under restriction of the mass

Take $t,x>0$ and a spectator displacement $y$. At the common displacement $(t,x,y)$ the correlation has three expressions
$$
 \begin{aligned}
 C(t,x,y)
   &= \int e^{-tE+ixp_i+iy\cdot s}\,d\nu
    = \int e^{-xE+itp_i+iy\cdot s}\,d\nu\\
   &= \int e^{-t'E'+ix'p'+iy\cdot s'}\,d\nu',
 \qquad t'=(t+x)/\sqrt2,\quad x'=(t-x)/\sqrt2 .                     \tag{1}
 \end{aligned}
$$
Indeed round $Dt,Dx$ to integers of the same parity, and round $Dy$ in the two transverse directions. The spectra in positive time give the limits for these same integer correlations. The offsets $2j_D/D$ vanish by using the tail estimate at a smaller positive time. Swapping the axes gives the second expression by the scalar symmetry. Sign changes give the evenness in the spatial variable. The same argument gives agreement on all overlaps of the corresponding open positive-time coordinate regions.

Each equality in (1) continues to hold with the integrals restricted to any common Borel set of $(m,s)$. Indeed apply $(\partial_t^2+\partial_x^2)^k$ to the equality for every $k\ge0$. The result inserts $(m^2+|s|^2)^k$ in every expression since the primed change of coordinates is orthogonal. All differentiations are justified by a smaller positive tilt in the appropriate direction. Vary $y$ and use Fourier uniqueness for the spectators. For each fixed restriction of them, the square-root lifting argument in [the mass window proof](WILSON_CLOCK_MASS_WINDOWS.md#2-equality-on-every-borel-window) gives equality of the finite complex measures in $m^2+|s|^2$. Rectangles and subtraction of $|s|^2$ give the assertion.

The energy-zero terms agree. To see this let $t=x\to\infty$ in (1) at $y=0$ and use dominated convergence and the two cones. Thus these atoms can be removed simultaneously. In particular at $t=x>0$ the first expression of (1) with $y=0$, restricted arbitrarily in $(m,s)$ and with the zero atom removed, is **nonnegative** by the diagonal expression. This positivity after restriction is stronger than the same fact for the unfiltered correlation.

## 3. Conditional plane functions

Use [the analytic shell density](WILSON_ANALYTIC_SHELL_DENSITY.md#1-statement-at-fixed-invariant-mass) on the positive axial measure, written in the form
$$
            d\nu=H_m(p)\frac{d^3p}{E_m(p)}\,d\tau(m),
       \qquad H_m(p)=E_m(p)e^{lE_m(p)} f_m(p).                      \tag{2}
$$
Here and below the measure at the origin is omitted. The function $H_m$ is nonnegative and real analytic at positive energy for almost every mass. The finite reference $\tau$ can be chosen the same for all directions. By symmetry it is permissible to take $H_m$ invariant under spatial signed permutations at almost every mass, since equality of the two measures gives equality of the densities almost everywhere and then by continuity. The product reference in $(m,s)$ is $d\tau(m)d^2s$.

For almost every $(m,s)$, put $\alpha=\sqrt{m^2+|s|^2}>0$ and
$$
      F(t,x)=\int_{\mathbb R} e^{-t\alpha\cosh u+ix\alpha\sinh u}
                         H_m(\alpha\sinh u,s)\,du,\qquad t>0 .       \tag{3}
$$
This uses $p_i=\alpha\sinh u$ and $dp_i/E=du$. The exceptional value $s=0$ is a Lebesgue-null set and will be treated by continuity of the eventual polynomial identities. At all positive times the integrals are absolutely convergent, first at countably many short times by (1) and Fubini and then by positivity and monotonicity at $x=0$. Therefore they are smooth in $t,x$ and satisfy
$$
              (\partial_t^2+\partial_x^2)F=\alpha^2 F .
$$
By the restricted equalities and positivity in §2,
$$
       F(t,-x)=F(t,x),\qquad F(t,x)=F(x,t)\ (x>0),\qquad
                             F(t,t)\ge0 .                           \tag{4}
$$
Take a common conull set first at rational arguments and then use continuity. Equations (3)–(4) give a smooth extension to the punctured plane by even reflection and swapping the two axes. Near either axis use the representation in which the other coordinate is treated as space and the positive absolute value of the nonzero coordinate as time. The differential equation holds everywhere on this punctured plane. Moreover $F(t,0)\ge0$ and $|F(t,x)|\le F(t,0)$ for $t>0$. These are the inputs to [the angular argument](WILSON_SCALAR_CLOCK_HARMONICS.md).

