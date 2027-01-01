# The square-root gain from a positive update floor

28 December 2026 · Analytic proof for review · [Variational estimate](WILSON_PROFILE_DUALITY.md) · [Maxwell comparison](WILSON_MAXWELL_FLOOR_GAIN.md) · [Exact arithmetic](scripts/wilson_shell_resampling_checks.py)

## 1. Two consequences for the same ball test

Use exactly the original [reference experiment](WILSON_BALL_RESPONSE_CRITERION.md#1-experiment-and-statement) with $p=(1-|x|^2)_+$, $C=p+\eta$ on $D=(-1,1)^4$, $U$ the unit ball, $I=\int p=\pi^2/6$ and $A=|\partial U|=12I$. The new sufficient threshold from the [variational estimate](WILSON_PROFILE_DUALITY.md#3-optimizing-this-bound) satisfies
$$
 \boxed{\displaystyle
 \frac{4\sup_v\Phi_C(v)}{2I}=1+\frac3{\sqrt8}\sqrt\eta+o(\sqrt\eta)
                               \qquad(\eta\downarrow0).}            \tag{1}
$$
At the specific rate $\eta=1/512$ one can allow
$$
                K=1.017\,\pi^2/3,\qquad
                m_{\rm selected}\ge1/(\sqrt{3000}\,a)               \tag{2}
$$
**if** the reference estimate with this $K$ and the other physical assumptions hold. The earlier threshold was $K<\pi^2/3$. This is an improvement to the implication for a given positive floor. The cost on the left of the experiment also depends on the floor. There is no measured or proved physical margin in (2).

## 2. The sharp first variation

Put $\ell=\sqrt{\eta/8}$ and $v_0=p/2$. By integration by parts using the [sphere distribution](WILSON_BALL_BOUNDARY_LAW.md#2-recovering-the-mixed-form), for $g\in H^1_0(D)$
$$
 \begin{aligned}
 \Phi_C(v_0)&=I/2+\tfrac14\int_U p\eta/(p+\eta),\\
 \Phi_C(v_0+g)-\Phi_C(v_0)
   &=\tfrac14\int_{\partial U}g+\int_U \frac{\eta g}{p+\eta}
         +2\int_{D\setminus U}g-\int_D\left(\tfrac18|\nabla g|^2+g^2/C\right).
 \end{aligned}                                                       \tag{3}
$$
For the upper bound absorb the interior linear term with the interior $g^2/C$, at cost $O(\eta^2\log(1/\eta))$ by radial integration. Absorb the exterior linear term with fraction $\epsilon=\eta^{1/4}$ of the exterior potential, at cost $O(\eta/\epsilon)$. Extend by zero and integrate each ray for $r\ge1$, dropping the factor $r^3\ge1$ in the remaining cost. Completing the square in the radial derivative gives
$$
 \int_1^\infty\left(|g'|^2/8+(1-\epsilon)g^2/\eta\right)\,dr
                   \ge \frac{\sqrt{1-\epsilon}}{8\ell}g(1)^2 .
$$
These inequalities follow first for smooth compactly supported functions, then by approximation. Optimizing the boundary value pointwise in (3) gives an upper gain $A\ell/(8\sqrt{1-\epsilon})+o(\ell)$ over $I/2$.

For a lower bound choose a fixed smooth $0\le\chi\le1$ compactly supported in $D$ and symmetric under signed permutations. Use $g=\ell\chi$ in the ball and $\ell\chi\exp(-(r-1)/\ell)$ outside. The interior cost is $O_\chi(\ell^2\log(1/\eta))$. In the exterior put $r=1+\ell s$. The derivative of the exponential and the potential each cost $\ell\int_{\partial U}\chi^2/16+o_\chi(\ell)$ by dominated convergence. The derivatives of $\chi$ cost $o_\chi(\ell)$ including cross terms. Dropping positive bulk terms gives a gain at least
$$
              \frac\ell8\int_{\partial U}(2\chi-\chi^2)+o_\chi(\ell).
$$
After the small-floor limit take cutoffs increasing to one inside the cube. The eight tangency points have surface measure zero. This proves (1) since $4(A\ell/8)/(2I)=3\ell$. The order of limits avoids assigning an uncontrolled estimate to the corners.

## 3. A rational witness without a limiting floor

Take $\ell=1/64$, $\eta=8\ell^2=1/512$, $b=1/88$ and
$$
 \chi(x)=(1-\sum_{j=1}^4 x_j^4)_+,\qquad
 f(r)=(1-(r-1)_+/(2\ell))_+^2,\qquad v=v_0+b\chi f .
$$
This vanishes on the faces and meets the piecewise regularity requirements. For a uniform $n$ on the unit sphere, set $d(n)=1-\sum_j n_j^4$. Then $\mathbb E d=1/2$ and $\mathbb E d^2=11/40=:c_2$. Indeed the fourth, eighth and mixed fourth-fourth moments are $3/24,105/1920,9/1920$ by separating the length of a standard Gaussian. Thus the boundary linear gain in (3) is $A b/8$.

The quadratic cost of $\chi f$, divided by $A$, is bounded above by
$$
 H=\frac12+1+\frac{11}{10}
       +(1+2\ell)^3\left(\frac{c_2}{12\ell}+\frac14+
                               \frac{4\ell}5+\frac{2c_2\ell}{5\eta}\right)
     =\frac{71584969}{13107200}.                                   \tag{4}
$$
To check this, $|\nabla\chi|\le4$ almost everywhere, using $\sum x_j^6\le1$ on the positive set. The interior derivative thus costs at most $1/2$. For $r<1$, $\chi(rn)^2\le d(n)^2+4p$ by subtraction. The potential costs at most $1+(c_2/2)\log(1+1/\eta)\le1+11/10$ since $\log 513<8$. Outside, $\chi(rn)\le d(n)$ and $r^3\le(1+2\ell)^3$ on the support. The three one-dimensional integrals of $|f'|^2, |f'|f, f^2$ from 1 to infinity are $2/(3\ell),1/2,2\ell/5$. Inserting these in the derivative square, cross term, cutoff derivative and potential gives the four terms in parentheses.

Discard both nonnegative bulk terms in (3). Since $A/I=12$,
$$
  \frac{4\Phi_C(v)}{2I}-1
      \ge24(b/8-Hb^2)=\frac{217782693}{12687769600}>0.01716,\qquad
  \frac{M(v)}I\le\frac18+b+3(1+2\ell)^4 b^2<0.14.
$$
Thus $(4\Phi_C(v)-K)/(4M(v))>1/2000$ for (2), as required. The [Lean file](UnifiedTheory/Audit/WilsonShellResamplingBounds.lean) checks the scalar deductions, including the rational margin. It does not formalize the integrals, functional analysis or physical assumptions.
