# Wilson observable error bounds and limits of curvature reconstruction

The search for a stronger result produced an observable certificate **14.7 times
narrower** than the preceding certificate, without changing the simulation. It
also identified two obstructions: curvature does not determine contractible-loop
holonomy, even when its entire homogeneous heat history is available; and the
coefficient 5 in the previous pointwise SU(2) squared-error inequality is sharp.

A further analytic deduction below gives a certificate for a linear correction
with a quadratic nonlinear remainder. Its correction equation has not yet been
implemented or numerically certified. These results identify a focused research
direction; originality and breakthrough significance are not established.

## A sharper certified trace interval

Let P and Q be SU(2) holonomies, and suppose
\(\|Q-P\|_{\rm op}\leq\eta\). Write
\(w=\tfrac12\operatorname{tr}P\). Then

\[
 \boxed{\left|\tfrac12\operatorname{tr}Q-w\right|
 \leq \sqrt{1-w^2}\,\eta+\frac{|w|}{2}\eta^2.} \tag{1}
\]

The ordinary bound eta can be used whenever it is smaller. At P equal to the
identity, the exact identity is
\(1-\tfrac12\operatorname{tr}Q=\|Q-I\|_{\rm op}^2/2\).
Thus the observable error is quadratic there. Near the identity its linear
sensitivity is small, rather than the constant 1 used in the earlier certificate.

To prove (1), identify P,Q with unit quaternions p,q in the unit sphere in R4,
write d=q-p, and let h be the real-coordinate unit vector. Then

\[
 \langle p,d\rangle=-|d|^2/2,\qquad
 d_0=\langle h-wp,d\rangle-w|d|^2/2,\qquad
 |h-wp|^2=1-w^2.
\]

Cauchy–Schwarz and \(|d|=\|Q-P\|_{\rm op}\) prove the bound.
The Hilbert-space identities and inequality are checked in Lean. The same
sphere argument applies to the **real part** of the normalized trace of U(m)
matrices using the real normalized Hilbert–Schmidt inner product. There the
Hilbert–Schmidt chord is bounded by the operator norm. No corresponding claim
for the full complex trace follows from that argument.

For the earlier numerical example, P is the exact product of the midpoint
exponentials, enclosed by interval arithmetic. The continuum flow Q differs
from it by at most

\[
 \eta=4\rho+\varepsilon_{\rm path}.
\]

Here rho is the previously certified field radius and the path allowance is
the previous **operator-norm** midpoint quadrature bound. The original unitary
variation-of-constants argument bounds this stronger quantity, so it can be
used before taking the trace. For an interval [l,h] enclosing w, compute a
rational upper bound on \(\sqrt{1-\min_{w\in[l,h]}|w|^2}\) and on |w|.
Square roots are rounded outward using integer square roots, and all subsequent
arithmetic is rational.

| Cutoff | Time segments | Refined continuum Wilson trace interval | Width reduction at least |
|---|---:|---|---:|
| 1 | 8 | [0.997670765759, 0.997720508345] | 14.699213 |
| 1 | 32 | [0.997683473835, 0.997707800269] | 14.719348 |
| 2 | 8 | [0.997676351289, 0.997714724316] | 14.707892 |
| 2 | 32 | [0.997689138252, 0.997701937353] | 14.728201 |

All intervals concern the same classical continuum initial-value problem and
the same unit rectangular loop at time 1/10 as
`NONABELIAN_WILSON_CERTIFICATE.md`. This is a refinement of a mathematical
error allowance, not a measurement that the numerical solution became more
accurate. The original artifacts remain unchanged and are hash-checked before
the refinement runs.

## Why curvature alone cannot replace connection information

Use the basis \([E_i,E_j]=2\epsilon_{ijk}E_k\). For the constant connection
\(A_1=aE_1,A_2=bE_2\),

\[
 F_A=2abE_3,\qquad
 W_A([0,L_1]\times[0,L_2])
 =1-2\sin^2(aL_1)\sin^2(bL_2). \tag{2}
\]

The trace formula follows by multiplying the four unit-quaternion
exponentials around the rectangle. The two connections

\[
 A=(\tfrac12E_1,\tfrac12E_2),\qquad
 V=(E_1,\tfrac14E_2)
\]

have identical curvature \(F_A=F_V=E_3/2\), but their unit-rectangle Wilson
traces differ by more than 0.018980451136. The script certifies this positive
gap with outward interval exponentials, rather than rounded floating values.
Consequently no estimate of the form

\[
 |W_A(\gamma)-W_V(\gamma)|\leq\omega(\|F_A-F_V\|),\quad\omega(0)=0,
\]

can hold for arbitrary smooth connections, even on a contractible rectangle
and even when the matrix-valued curvatures agree in the same trivialization.
This is an instance of the established Wu–Yang ambiguity, not a new resolution
of the reconstruction problem. See [Deser and Wilczek, Non-uniqueness of gauge-field potentials](https://www.sciencedirect.com/science/article/abs/pii/0370269376902501)
and [Freedman and Khuri, The Wu–Yang Ambiguity Revisited](https://arxiv.org/abs/hep-th/9403031).

The obstruction survives adding the entire curvature heat history. The
homogeneous Yang–Mills heat equations are

\[
 a'=-4ab^2,\qquad b'=-4a^2b.
\]

Their solutions with initial amplitudes (1/4,1/2) and (1/2,1/4) are exchanged
by swapping a and b, and therefore have identical matrix-valued curvatures
\(2a(t)b(t)E_3\) for all nonnegative times. On the rectangle with side lengths
(2,1), their initial traces are exactly the two traces just certified; the
inequality also persists for sufficiently small positive time by continuity.
Thus full curvature histories still fail to specify these loop observables.
This statement follows from the explicit ODE symmetry, rather than a numerical
test of infinitely many times. Connection alignment or holonomy information
must remain part of any proposed general certificate.

## The pointwise nonlinear coefficient is attained

For comparison with the zero computed connection V=0, take periodic initial
data on the angular two-torus

\[
 A_{0,1}=a(\cos x_2 E_1+\sin x_2 E_3),\qquad
 A_{0,2}=a(\cos x_1 E_2-\sin x_1 E_3),\qquad a=1/3.
\]

Their divergence is zero and their squared pair norm
\(u=|A_{0,1}|^2+|A_{0,2}|^2=2/9\) is spatially constant.
At the origin the two off-diagonal derivative jets are
\(d_{12}=-aE_3\), \(d_{21}=aE_3\), and the diagonal jets vanish.
The background curvature and residual are both zero. Substitution into the
exact relative-error identity gives

\[
 (\partial_t-\Delta)u=-4a^2+24a^3-16a^4=20/81=5u^2. \tag{3}
\]

Since the initial u is spatially constant, its Laplacian is zero. The squared
norm actually increases at the origin at the initial instant. The relative
gauge and temporal gauge have the same initial velocity because the initial
divergence is zero.

More generally, frequency k and amplitude a give

\[
 -4a^2k^2+24a^3k-16a^4=20a^4-4a^2(k-3a)^2.
\]

Thus 5 is the smallest possible coefficient in the pointwise inequality
\((\partial_t-\Delta)u\leq c u^2\) for this comparison with V=0,
when no additional information about the exact connection is used. The
polynomial identities, saturation, and failure for every c<5 are checked in
Lean. The periodic realization and its derivatives are established by the
displayed analytic calculation. This does not rule out a different gauge,
an integral estimate, additional curvature information, or a smaller coefficient
under additional hypotheses. It rules out simply deleting or shrinking this
term in the existing pointwise argument.

## A linear correction with a quadratic observable remainder

This is a further analytic result to test computationally. Use the preceding
SU(2) tube theorem on the angular two-torus, with Psi=0, and let e=A-V be the
relative-gauge error with \(\|e\|_\infty\leq\rho\). Write its equation as

\[
 e_t=L_Ve+Q_V(e,D_Ve)+C(e)-r,
\]

where

\[
 (L_Vz)_i=\sum_jD_j^VD_j^Vz_i+2\sum_j[z_j,F^V_{ji}],
\]

\[
 Q_i=\sum_j(2[e_j,D_j^Ve_i]-[e_j,D_i^Ve_j]),\qquad
 C_i=\sum_j[e_j,[e_j,e_i]].
\]

Let z be a specified smooth, or continuous piecewise smooth, computed linear
correction with \(z(0)=A_0-V(0)\). Certify its full residual and terminal norm:

\[
 s=z_t-L_Vz+r,\qquad \|s\|_\infty\leq S,\qquad
 \|z(T)\|_\infty\leq\zeta.
\]

Neither z nor its linear solve is assumed exact. Let J be the normalized
Wilson trace around the unit rectangle. Put

\[
 H=(2\pi)^2\left[\delta^2+T(14\rho^4+8M\rho^2+2R\rho)\right],
 \qquad \sigma=\sqrt{1-J(V(T))^2},
\]

\[
 P_1=4\sigma T e^{4MT},\qquad
 P_2=\sigma e^{4MT}
 \sqrt{16\left(\frac{T}{2\pi}+\sqrt{\frac{T}{2\pi}}\right)}.
\]

Then the corrected observable satisfies

\[
 \boxed{|J(A(T))-J(V(T)+z(T))|
 \leq 8(\rho^2+\zeta^2)+6\rho P_2\sqrt H
       +4\rho^3P_1+SP_1.} \tag{4}
\]

All constants on the right depend on the computed data, the original tube,
and the correction residual. Certified upper bounds can replace sigma and
the displayed constants. Numerical evaluation of the corrected Wilson loop
needs its own path and rounding allowances. The current scripts do not
construct z or evaluate (4); the numerical intervals above use (1) only.

To prove (4), retain a gradient term in the Bochner square completion. This
gives

\[
 (\partial_t-\Delta)|e|^2
 \leq-|D_Ve|^2+14|e|^4+8M|e|^2+2R|e|,
\]

and hence \(\int_0^T\int|D_Ve|^2\leq H\). The exact square completion
and the SU(2) reaction estimate are checked in Lean. The inequalities
\(|Q|\leq6\rho|D_Ve|\) and \(|C|\leq4\rho^3\) follow from the
bracket bound and Cauchy–Schwarz over the two component indices.

Let p solve the backward adjoint equation
\(-p_t=L_V^*p\) with terminal distribution \(DJ_{V(T)}\). Variation of
unitary transport shows that this terminal current is supported on the loop,
with total-variation density at most sigma per unit arclength. Indeed,
parallel transport conjugates the imaginary part of the final unit quaternion,
whose length is sigma. The zero-order part of L has pointwise operator norm
at most 4M. Covariant heat-kernel domination therefore gives

\[
 |p(t,x)|\leq \sigma e^{4M(T-t)}
      (e^{(T-t)\Delta}\mu_\gamma)(x),
\]

where \(\mu_\gamma\) is arclength measure on the rectangle. This follows by
the scalar Kato inequality for the metric covariant Laplacian and the bounded
potential; smoothing the terminal measure and passing to the limit defines p.
Consequently \(\|p\|_{L^1_{t,x}}\leq P_1\).

For a unit horizontal edge, separation of the two circle heat kernels and
L2 contraction give squared L2 norm at most \(K_{2\tau}^{\rm circle}(0)\).
The same holds for each of the four edges. Cauchy–Schwarz for their sum yields

\[
 \|e^{\tau\Delta}\mu_\gamma\|_2^2
 \leq16K_{2\tau}^{\rm circle}(0),\qquad
 K_s^{\rm circle}(0)\leq\frac1{2\pi}+\frac1{2\sqrt{\pi s}}.
\]

Integrating in tau proves \(\|p\|_{L^2_{t,x}}\leq P_2\).
This integrability uses a curve in two spatial dimensions; this unweighted
argument does not extend unchanged to a curve in three dimensions.

Since e-z starts at zero, adjoint duality gives

\[
 DJ_{V(T)}(e(T)-z(T))
   =\int_0^T\int\langle p,Q+C-s\rangle.
\]

The right side is at most
\(6\rho P_2\sqrt H+4\rho^3P_1+SP_1\) in absolute value. Duality with
the curve current follows by mollification and the integrable bounds just
proved. Finally, along the line of connections V+theta h, the second derivative
of J is bounded by \((\int_\gamma|h|)^2\), by the twice-differentiated
unitary transport formula. Taylor's theorem gives remainder at most
\(8\|h\|_\infty^2\) for the length-4 rectangle. Apply this with h=e(T)
and h=z(T) to obtain (4).

With exact initial matching, \(\rho=O(R)\), \(\zeta=O(R)\), and a
certified linear residual \(S=O(R^2)\), the entire right side is \(O(R^2)\),
for fixed T and uniformly bounded M. This permits second-order observable
certification away from the identity as well. It requires a successful
correction-residual check, rather than assuming a small nonlinear remainder.
Under a common exact gauge change the differences, residuals and adjoint
current transform by the adjoint action; the time component must be transformed
as in the preceding certificate. The intrinsic statement is preserved.

## Prior work and the remaining novelty test

The curvature ambiguity has been known for decades. The trace refinement is
elementary sphere geometry and should not be presented as a foundational
discovery. General goal-oriented error estimation, linearized adjoints, and
computable output bounds for parabolic PDEs also have substantial prior art:

- [van der Zee, Oden, Prudhomme and Hawkins-Daarud, Goal-Oriented Error Estimation for Cahn–Hilliard Models](https://jtoden.oden.utexas.edu/wp-content/uploads/2013/06/2010-001.goal-oriented-error-estimates.pdf)
  studies nonlinear parabolic output errors with backward dual problems and residuals.
- [Bounds of functional outputs for parabolic problems, Part II](https://www.sciencedirect.com/science/article/abs/pii/S0045782507003441)
  gives bounds for linear outputs of exact parabolic solutions.
- [Goal-oriented error estimation based on equilibrated flux and potential reconstruction](https://www.sciencedirect.com/science/article/abs/pii/S0898122123003000)
  separates a computable estimator from a bounded remainder for elliptic and parabolic problems.
- [Lessard and Takayasu, Rigorous integration of semilinear parabolic PDEs](https://arxiv.org/abs/2610.29871)
  provides validated trajectories with explicit finite-mode and infinite-tail control.

The scoped search on 9 November 2026 included combinations of Yang–Mills,
Wilson loops, a posteriori bounds, defect correction, goal-oriented errors,
and curvature ambiguity. It establishes these overlaps; it does not establish
absence of a prior equivalent theorem.

The strongest remaining research test is to implement (4), certify S and zeta,
and compare the resulting bounds and computational cost against established
validated integration and output-error methods on fully two-dimensional data.
Independent review must check the relative-gauge continuation argument and
the curve-current adjoint estimate. A substantial demonstrated advantage or
a new theorem beyond those frameworks would support a stronger originality
claim. The current 14.7-fold tightening alone does not.

## Reproduction and formal scope

```sh
python3 scripts/wilson_observable_refinement.py
lake build UnifiedTheory.LayerA.NonabelianWilsonObservable
lake env lean scripts/CheckNonabelianWilsonObservable.lean
```

The script checks all original certificate hashes, tests the sphere bound on
exact rational unit quaternions, encloses the curvature counterexample, and
checks the sharp jet. Twelve Lean theorems cover the Hilbert-space inequality,
the sharp reaction algebra, and the retained-gradient square completion.
They do not formalize the transport ODE, periodic trigonometric realization,
heat-kernel domination, adjoint duality, or Python interval arithmetic.
The numerical audit and source hashes are recorded in the companion JSON files.
