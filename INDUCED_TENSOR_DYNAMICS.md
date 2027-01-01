# Scalar-induced tensor dynamics: linear shear poles and a failed Einstein cone

Date: 2026-09-10

Scalar fluctuations do induce positive temporal and spatial derivative
terms for transverse tensor strain in a local extension of the spin-field
model. If that strain is promoted to a collective field and its quadratic
mass is tuned away, the resulting Gaussian effective model has linear
poles below the two-scalar threshold. This is a concrete dynamical
mechanism beyond the earlier purely static induced interaction.

It fails the Einstein matching test as constructed. The two shear
polarizations have unequal speeds, both strictly below the scalar acoustic
speed. The complete temporal strain response has rank six and supplies
no gravitational constraints. The mass tuning and the interacting spin
phase are not proved. These are exact Gaussian source-response results
and a conditional collective model, not a derived graviton or TOE.

## 1. Why a new clock alone cannot fix the previous spectrum

The [nonlinear initial-data benchmark](NONLINEAR_TENSOR_BACKREACTION.md)
identified a volume--mean-curvature clock pair. A regular common clock
change has a finite, nonzero Jacobian dT/dt on the reference background.
It rescales all local characteristic frequencies by the same factor.
Consequently it preserves the momentum power in a dispersion relation
and preserves ratios of tensor and matter speeds. On a slowly varying
background this statement concerns local characteristics, not a global
Fourier frequency.

Nor is replacing an energy by a singular function of energy automatically
a common clock change. Near a stationary reference state with
H=E_0+H_2+O(amplitude^3), a regular F gives
F(H)=F(E_0)+F'(E_0)H_2+O(amplitude^3), so the quadratic frequencies
again receive a common factor. A singular F requires a separate
physical interpretation and does not supply a regular repair. The
calculation below instead changes the effective tensor dynamics through
its coupling to scalar fluctuations.

## 2. A specified local regulator for the existing spin stiffness

Retain the spin tensor of [the clock-bracket model](SPIN_CLOCK_BRACKET.md),
setting kappa=1:

```
C_s^ij=delta^ij I+gamma sum_alpha E_alpha^ij X_s,alpha,
u_i C_s^ij u_j >= (1-|gamma|)|u|^2 I,       |gamma|<1.    (1)
```

The six E_alpha form the symmetric Frobenius basis and the X_alpha are
the existing singlet-to-excited-state transitions in a four-spin cell.
Use centered differences D_i=(T_i-T_i^(-1))/2 and additionally the
positive local term with B_i=I-(T_i+T_i^(-1))/2. The scalar energy is

```
H_phi=(1/2) sum_s [P_s^2+m^2 Q_s^2
                   +(D_i Q)_s C_s^ij (D_j Q)_s
                   +sum_i (B_i Q)_s^2].                 (2)
```

The last term is a new, explicitly chosen ultraviolet regulator. It is
independent of C and removes the extra zeros of the centered difference.
All terms have fixed finite spatial support. The old positivity bound
and the nonnegative B terms make this spin-field Hamiltonian bounded
below at finite volume. For m>0 the field coordinates are confined.
This gives neither a many-body gap nor a critical-phase theorem, and
the canonical scalar operators remain unbounded. A bounded microscopic
operator-norm locality theorem is not inferred from this form bound.

At C=I, in lattice units,

```
omega_q^2=m^2+sum_i [sin^2 q_i+(1-cos q_i)^2]
         =m^2+2 sum_i (1-cos q_i).                       (3)
```

There is one zero at q=0 when m=0, and the scalar acoustic speed is
one. The massless response coefficients below can be obtained as
m decreases to zero. The free constant-coordinate partition factor
is source independent for these derivative couplings; no arbitrary
local-lapse invariant reduction is claimed.

## 3. Integrating the scalar for a commuting strain history

For this response calculation replace C by the commuting source
C=I+gamma h T, near h=0. Take propagation along z and either

```
T_+=diag(1,-1,0),
(T_cross)_xy=(T_cross)_yx=1,       other entries zero.
```

Both have Frobenius norm squared two and are transverse-traceless
relative to the supplied z direction. For |gamma h|<1 the scalar
quadratic form is positive. These source histories are not a proof
that noncommuting spin histories can be replaced by classical h.
The reference C=I is chosen; it has not been proved to be the
self-consistent ground-state stiffness of the coupled spin model.

The scalar is Gaussian, so its normalized influence is
Gamma[h]=(1/2)Tr log(M[h] M[0]^(-1)), with
M[0]=-partial_tau^2+omega^2. The exact second variation follows from

```
Gamma^(2)=-(gamma^2/4) Tr(G h V G h V),       G=M[0]^(-1).
```

The kernels below are zero-temperature response densities. The trace
log can first be defined at finite spatial volume and Euclidean duration
before taking those density limits.

For external momentum along z, h commutes with the transverse
derivatives, and the vertices are independent of q_z:

```
v_+(q)=sin^2 q_y-sin^2 q_x,
v_cross(q)=-2 sin q_x sin q_y.                            (4)
```

The overall vertex signs do not affect the diagonal response. Write
Gamma^(2)=(1/2) integral h(-p) Pi(p) h(p), and use the normalized
Brillouin-zone integral integral_BZ d^3q/(2pi)^3. The frequency integral
can be done exactly:

```
integral dnu/(2pi) 1/[(nu^2+a^2)((nu+Omega)^2+b^2)]
             =(a+b)/[2ab((a+b)^2+Omega^2)] = J_E.        (5)
```

Here a=omega_(q-p e_z/2), b=omega_(q+p e_z/2), and

```
Pi(Omega,p)=-(gamma^2/2) integral_BZ v(q)^2 J_E.          (6)
```

The mixed +/cross kernel vanishes by transverse reflection and exchange
symmetry. The action in (2) is linear in the source C, so there is no
second-order source contact vertex in this convention. A nonlinear
metric parameterization can add such vertices; it must be specified
and cannot be silently substituted for (2).

## 4. Positive induced derivatives and a strict speed inequality

Expansion of (6) gives

```
Pi(Omega,p)=r_ind+Z_tau Omega^2+Z_z p^2+o(Omega^2+p^2),
r_ind=-(gamma^2/8) integral_BZ v^2/omega^3,
Z_tau=(gamma^2/32) integral_BZ v^2/omega^5,
Z_z=(5 gamma^2/32) integral_BZ v^2 sin^2 q_z/omega^7.    (7)
```

The temporal formula follows immediately from (5). For the spatial
coefficient, differentiate the bubble at p=0 and integrate by parts
in periodic q_z. Since v is independent of q_z, the second derivative
of the bubble is minus the integral of v^2 (partial_qz G)^2. This
gives the positive expression for Z_z after integrating frequency.
Both derivative coefficients are strictly positive.

A second periodic integration by parts yields the decisive relation:

```
partial_qz [sin q_z/omega^5]
           =cos q_z/omega^5-5 sin^2 q_z/omega^7,
Z_z=(gamma^2/32) integral_BZ v^2 cos q_z/omega^5,
Z_tau-Z_z=(gamma^2/32) integral_BZ v^2(1-cos q_z)/omega^5>0.
```

Therefore

```
0 < c_ind^2=Z_z/Z_tau < 1.                              (8)
```

This is an analytical inequality for this regulator, not just a
numerical speed fit. The massless limits of the integrals are finite:
v=O(|q|^2), and their possible infrared singularities are integrable
in three dimensions. The integration-by-parts boundary around q=0
also vanishes. A regular common clock rescaling cannot remove (8)
relative to the scalar acoustic speed.

## 5. An independent infinite-volume evaluation

The three-dimensional integrals reduce to one-dimensional integrals.
Let I_n be modified Bessel functions and define

```
A_0(t)=exp(-2t) I_0(2t),
A_c(t)=exp(-2t) I_1(2t),
A_2(t)=exp(-2t) I_1(2t)/(2t),
A_4(t)=3 exp(-2t) I_2(2t)/(4t^2).
```

These are respectively the weighted angular averages of 1, cos q,
sin^2 q, and sin^4 q, with weight exp[-2t(1-cos q)]. The continuous
values at zero are 1,0,1/2,3/8. Define

```
W_+(t)=2[A_4 A_0-A_2^2],          W_cross(t)=4 A_2^2.
```

For either polarization,

```
integral_BZ v^2/omega^r
 =1/Gamma(r/2) integral_0^infinity dt
       t^(r/2-1) exp(-m^2 t) W(t) A_0(t).               (9)
```

For the cosine-weighted integral in Z_z replace A_0 by A_c. This
supplies an independent adaptive quadrature rather than a finite-grid
extrapolation. The audit checks it against three-dimensional midpoint
quadrature through 96^3 points. At m=0, gamma^2=1, one real scalar,
the resulting coefficients are:

| Shear | r_ind | Z_tau | Z_z | c_ind / c_scalar |
| --- | ---: | ---: | ---: | ---: |
| + | -0.0036945320 | 0.00047040549 | 0.00034219674 | 0.85290712 |
| cross | -0.0117819259 | 0.00097685472 | 0.00060093666 | 0.78433096 |

The unit coupling here specifies coefficient normalization; it is not
a claim that the strict positivity assumption |gamma|<1 has been
replaced by equality. At smaller nonzero gamma, multiply r and Z by
gamma^2; the loop-only speeds are unchanged. Additional identical
scalar species likewise multiply the coefficients, leaving those
speeds unchanged. Quadrature error estimates are not interval proofs.

## 6. What the linear poles actually establish

Promote one source h to a collective field and explicitly choose its
bare local quadratic coefficient r_0=-r_ind, with no added derivative
terms for the moment. This defines a mass-tuned Gaussian effective
model with inverse propagator K=Pi-Pi(0,0). It is an additional model
choice, not a conclusion about the original spin ground state.
At leading derivative order, after analytic continuation,

```
K_R(omega,p)=Z_z p^2-Z_tau omega^2+o(p^2+omega^2),
omega=c_ind |p|+o(|p|).                                  (10)
```

For the massless scalar, the exact two-particle threshold at momentum
p e_z is 2|sin(p/2)|. This follows from the triangle inequality for
the chord-distance form of (3); either scalar can carry zero momentum
at the infimum. By (8), the small-p root of (10) lies strictly below
that threshold.

This also follows from the unexpanded kernel. Below threshold,
replace +Omega^2 in (5) by -omega^2. K_R is strictly decreasing in
omega^2. At omega=0 its spatial difference is positive by the
autocorrelation inequality for G. The small-p expansion changes sign
at some fixed speed between c_ind and one. Consequently there is
a unique root in that interval, with -partial_(omega^2)K_R>0. The
infrared expansion is justified inside any cone omega/|p|<=1-eta:
the region |q| of order |p| contributes at order p^4, and away from
it the convergent second-derivative integrals give (7).

Eight root calculations with the unexpanded response verify the poles
and their positive kinetic residues. There is no scalar-pair damping
below threshold in this Gaussian construction. That statement does
not include interactions or decay channels of a dynamical tensor
sector that has not been constructed.

The scalar response itself has a two-particle continuum; the new poles
belong to the deliberately promoted and mass-tuned h propagator.
Thus there is no contradiction with the earlier
[two-phonon interaction calculation](INDUCED_GEOMETRY_INTERACTION.md),
which did not construct this critical collective denominator. Higher
terms in the effective potential, and fluctuations of the spin sector,
can change or preempt the proposed critical point. A continuous critical
phase and its poles in the complete microscopic model remain unproved.

For comparison, normalize h as an isolated spin transition expectation,
absorbing its polarization normalization into gamma. Its exact
uncoupled susceptibility is chi_0(Omega)=2mu/(Omega^2+mu^2) for gap mu.
A Gaussian susceptibility matching approximation would give

```
K(Omega,p)=(Omega^2+mu^2)/(2mu)+Pi(Omega,p),
mu/2+r_ind=0,
c_reference^2=Z_z/[1/(2mu)+Z_tau].                       (11)
```

This further reduces the speed. It is a reference approximation, not
a controlled proof at the critical spin coupling. Since the two
r_ind values in the table differ, one common bare spin gap cannot
make both shear channels critical in this approximation. Tuning the
smaller shift after the larger one has crossed zero would already
give a negative quadratic mass in the other channel.

## 7. Why this is not yet induced Einstein gravity

The two transverse shear projections are useful tests of a tensor
response. They are not proof that only two physical modes propagate.
For a general symmetric strain T, the complete temporal coefficient is
the Gram form

```
Z_tau(T,T)=(gamma^2/32) integral_BZ
                          [(sin q)^T T (sin q)]^2/omega^5. (12)
```

It is strictly positive for every nonzero T: a nonzero quadratic
polynomial cannot vanish for all sin q in an open cube. The six-dimensional
form has rank six, as independently checked in the audit. No first-class
constraints, lapse/shift equations, or gauge null directions have been
derived by integrating out this scalar. Additional constraint fields
could alter the physical reduction, but they would need to be supplied
and verified.

The unequal masses and speeds also matter. The regulator has cubic
spatial symmetry; it does not require the two inequivalent shear
representations to have identical response. The bare scalar recovers
speed one at long wavelength, while the induced derivative coefficients
integrate over the whole Brillouin zone. Their infrared contribution
below an internal cutoff q_* scales as q_*^2; ultraviolet structure
therefore affects the leading p^2 coefficients even as external p
tends to zero. An irrelevant correction to the free scalar dispersion
need not be irrelevant to the induced tensor kinetic coefficients.

Sakharov-style induction is an established possible mechanism; see
[Visser](https://arxiv.org/abs/gr-qc/0204062) and the explicit scalar/fermion
calculation of [Chaichian, Oksanen, and Tureanu](https://arxiv.org/abs/1805.03148).
Covariant heat-kernel calculations organize matter determinants into
geometric terms, as described by [Vassilevich](https://arxiv.org/abs/hep-th/0306138).
Applying that conclusion here would require a covariant metric coupling,
measure, and regulator that have not been established. The positive
local action (2) and the existence of an acoustic cone do not establish
those assumptions.

One could add independent gradient and mass counterterms to match the
two speeds to the scalar speed. That would be an additional tuning,
and it would still not derive gravitational constraints or universal
coupling. The exact strict inequality (8) rules out automatic common-cone
matching by this scalar-only induction prescription with no such terms.

## 8. Consequence for the TOE construction

This provides a concrete source of temporal and spatial tensor response,
and a sharply specified collective-wave candidate after mass tuning.
It is a different, unconstrained strain model from the fixed compact
tensor code, so it does not evade the earlier cubic-wave theorem while
keeping that theorem's hypotheses intact. Imposing the old checks on
these new interactions would require another calculation.

The next induced-gravity candidate must demonstrate the missing
covariance and constraint structure at the microscopic level or in a
controlled limit. It must explain the mass protection, the common
matter/tensor cone, the removal of extra strain modes, and the nonlinear
volume/trace balance identified in the preceding benchmark. The current
calculation establishes none of those by assumption or by relabeling
shear waves as gravitons. Einstein emergence, quantum state selection,
spacetime emergence, and the full TOE remain open.

## 9. Reproduction and scope

```sh
OPENBLAS_NUM_THREADS=1 python3 -W error::RuntimeWarning scripts/induced_tensor_dynamics_audit.py
```

The [script](scripts/induced_tensor_dynamics_audit.py) writes
[the source-hashed report](data/induced_tensor_dynamics_audit.json).
Checks include exact stencil and integration-by-parts identities,
six-component Gram nondegeneracy, sixteen independent frequency
integrals, two independent methods for the loop coefficients, static
vacuum-energy and temporal-response differences, and eight tuned
Gaussian pole calculations. No new Lean theorem, thermodynamic spin
phase proof, or microscopic graviton pole is claimed.

## 10. Scalar stress improvements in the covariant mass-splitting model

Consider the [covariant matter multiplet and its shear/trace cuts](FOUR_SPIN_CROSSED_EXCHANGE_KINETIC.md). Here \(x\) denotes mass squared, \(X>d>0\) are the center and splitting, and \(s\) is timelike four-momentum squared. An endpoint multiplet contains four scalars and a Dirac field. The observable is the response at \(X-d\) plus that at \(X+d\) minus twice that at \(X\), denoted by \(\Delta^2\). The two configurations are independently stable on flat space. We first keep the same four nonminimal curvature couplings \(\xi_i R\phi_i^2/2\) throughout this comparison. The fixed reference Proca/Dirac sectors cancel in the difference. The scalar stress variation uses the usual conserved improvement. [Callan, Coleman and Jackiw](https://collaborate.princeton.edu/en/publications/a-new-improved-energy-momentum-tensor/)

Write \(a_i=1-6\xi_i, \eta_i=a_i+1/2, C=\overline{\eta^2}, D=1/4-\bar\eta\), with a bar denoting the arithmetic mean over the four scalars. For \(s>4x\), the scalar pair matrix element of the improved trace is proportional to \(a_i+2x/s\). This follows from the flat-space trace identity \(T=- (\partial\phi)^2-2x\phi^2+3\xi_i\Box\phi^2\) in signature \((-+++)\). The spatial trace at timelike rest momentum equals the spacetime trace by conservation. The positive Dirac contribution in the same normalization is \(y(1-4y)\), \(y=x/s\), obtained by subtracting the minimal scalar square from the minimal multiplet weight \(1+5y\). Both vanish below threshold after including phase space. Thus

\[
 \rho_0(s;x)=\frac{s^2}{96\pi^2}
 \left[C(1-4x/s)_+^{1/2}+D(1-4x/s)_+^{3/2}\right].
\]

The identity follows by expanding \(\overline{(a_i+2y)^2}+y(1-4y)\). The linear improvement \((\eta_{\mu\nu}\Box-\partial_\mu\partial_\nu)\phi^2\) has zero TT projection. The heat trace gives Ricci weights \(4\bar a+2=4\bar\eta\) at each endpoint, compared with six for minimal scalars. For the **relative** Einstein coefficient this gives

\[
 b_\xi=\tfrac23\bar\eta\, b_{\min},\qquad
 b_{\min}=\frac{\Delta^2[x\log(x/X)]}{32\pi^2}>0.
\]

**Exact cut criterion.** The trace difference is nonnegative at every timelike momentum precisely when

\[
 C\le \frac{\sqrt2 d}{X+d}\,D. \tag{9}
\]

For the proof write \(u=s-4X, h=4d\) and \((a,b,c)=(\sqrt{(u+h)_+},\sqrt{u_+},\sqrt{(u-h)_+})\). The second difference of \(u_+^{3/2}\) is positive above the first threshold by convexity. The sign test at \(u=h\) gives (9) directly and entails \(D>0\). Wherever \(\Delta^2\sqrt{u_+}<0\), divide by \(\Delta^2u_+^{3/2}\). For \(u\ge h\) the ratio \(-s\Delta^2\sqrt{u}/\Delta^2 u^{3/2}\) is \(s/[ac+b(a+c)]\), by rationalization. It decreases since \(s/u\) decreases while \(ac/u+\sqrt{1+h/u}+\sqrt{1-h/u}\) increases. In the middle interval where the numerator is positive, \(\sqrt2\le r=a/b<2\) and the ratio is

\[
 \bigl[1+(X/d)(r^2-1)\bigr](2-r)/(r^3-2).
\]

Both \((2-r)/(r^3-2)\) and \((r^2-1)(2-r)/(r^3-2)\) decrease. For the second, the derivative has the sign of \(-[r^4+r^3-6r^2+4r+1]\). The polynomial is positive and increasing from \(r=\sqrt2\), as follows by differentiating twice. The maximum in both intervals is therefore at the last threshold, where the ratio is \((X+d)/(\sqrt2 d)\). Below the first threshold both cuts vanish. This proves (9).

**Dispersion and the spacelike spin-two pole.** Set \(S_i(z)=\int_{4(X-d)}^\infty \Delta^2\rho_i(s;x)\,ds/[2s(s+z)]\) at Euclidean momentum squared \(z\). The minimal shear sum rule gives \(S_2(0)=b_{\min}/4\). Integration of the improved trace gives

\[
 S_0(0)=b_{\min}(C/3+D).
\]

For the first basis function use \(\int_{4x}^{L}\sqrt{1-4x/s}\,ds=\sqrt{L(L-4x)}-4x\operatorname{artanh}\sqrt{1-4x/L}\) and take the mass second difference before sending \(L\to\infty\). The second basis function is four times the shear density. With the finite relative covariant determinant and no added curvature counterterms, the physical form factors are \(F_i=c_i+S_i\). The constants follow from the covariant two-derivative response,

\[
 c_2=(b_\xi-b_{\min})/4,\qquad
 c_0=-b_\xi/2-S_0(0).
\]

In particular the TT contact changes even though the one-graviton improved vertex has zero transverse-traceless projection. The quadratic metric variation of the curvature coupling contributes to that contact. A finite positive \(b_\xi\) is compatible with (9), but then \(0<\bar\eta<1/4\), hence \(0<b_\xi<b_{\min}/6\). Since \(S_2(z)\) strictly decreases to zero, \(F_2\) has exactly one positive Euclidean zero. Thus the inverse \(1/[zF_2(z)]\) has a spacelike pole. For \(X=4,d=1,\eta=(.04,.07,.13,.16)\), all trace and shear cuts are positive above the first threshold, \(b_\xi/b_{\min}=1/15\), and the zero occurs at \(z=1.702801206\). A further absolute constraint holds with the original two fixed middle multiplets. The leading Ricci divergence cancels only at \(\bar a=1\), which would give \(D=-5/4\). In the original heavy limit \(d=\sigma\sqrt X\), (9) and \(C\ge\bar\eta^2\) force a positive \(b_\xi/b_{\min}=O(\sqrt{d/X})\).

**Limits of the obstruction.** An extra Einstein coefficient \(b_{\rm extra}\ge b_{\min}-b_\xi\) makes the TT contact nonnegative. For a positive trace cut write \(B=(b_\xi+b_{\rm extra})/2>0, d\mu_0=\Delta^2\rho_0\,ds/(2s)\) and \(U(z)=\int d\mu_0/[s(s+z)]\). The Ward normalization gives \(F_0(z)=-B-zU(z)\). After removing the Einstein massless trace contribution, the remaining exchange is

\[
 \frac1{zF_0(z)}+\frac1{Bz}=\frac1{B[z+B/U(z)]}.
\]

This is a Stieltjes function. For any positive finite quadrature, \(F_0\) is strictly decreasing between successive negative-real poles and \(F_0(0)<0\). There is one negative zero between the first pole and zero and one between each pair of poles. The residues of the inverse at these zeros \(z_*\) equal \(1/[z_*F_0'(z_*)]>0\). Positive quadratures converge locally off the negative-real cut and preserve this representation. Equivalently \(1/U\) is a complete Bernstein function. This argument also covers a positive measure with distinct thresholds and a matched Einstein massless residue. It tests quadratic exchange on conserved sources.

A simple implementation of the extra contact is a massive scalar with Euclidean action \(\int\sqrt g [((\partial\chi)^2+M^2(\chi-v)^2)/2+\alpha R\chi]\). A constant change \(v_0\to v_1\) adds exactly \(\alpha(v_1-v_0)\int\sqrt g R\) to the relative effective action on smooth closed metrics, by translating the Gaussian field. The curvature-squared nonlocal response and the determinant cancel in the difference. Its freedom to tune the curvature contact is an additional input.

Another way to leave the common-improvement family is to control different curvature couplings in the two configurations. At a fixed positive mass a common group of four scalars and a Dirac field can implement any desired changes \(H,C'\) in the first and second moments of \(\eta\). Assign the four values \(t+h,t+h,t-h,t-h\) in each setting, with \(t_{\rm on}=H/2, t_{\rm off}=-H/2, h_{\rm on}^2=\max(C',0), h_{\rm off}^2=\max(-C',0)\). Every flat frequency is independent of these improvements. The two absolute ultraviolet Ricci moments can also be canceled whenever their difference vanishes. At two distinct positive masses introduce common zero-flat-energy multiplets with adjustable Ricci weights \(6-24\xi\) and solve for their zeroth and mass-weighted sums. A third common multiplet permits separate calibration of the finite Einstein coefficient. Common positive species retain absolute curvature-squared divergences. Comparing the two settings measures a difference of responses; the Kubo spectral function of one fixed vacuum is obtained from its own stress operator. Autonomous gravitational dynamics would require an independent microscopic prescription for that operator and for the metric response.

The regression computes the two physical threshold vertices separately, checks the exact threshold and subtraction constants, finds the spacelike pole and resolves the positive massive trace poles of a finite quadrature. Run `python3 scripts/tensor_mass_split_trace_improvement.py`. [Threshold and pole tests](scripts/tensor_mass_split_trace_improvement.py)

### A finite mass table with positive spectral cuts and a positive shear contact

The preceding obstruction assumed that the endpoint scalars had the same curvature couplings as their unsplit partners. Six thresholds suffice when those couplings vary across the comparison. An elementary convexity argument controls the complete timelike axis.

Use the three base squared masses \(1,2,3\) with signed multiplicities \(w=(1,-2,1)\). Denote a signed point measure's evaluation on a function \(u\) by \(w[u]\). Put \(h=1/16,\ C=10w\), and let \(J_x\) denote the difference quotient at \(x\) following the sign of \(w_x\),
\[
 J_x[u]=\frac{u(x+\operatorname{sgn}(w_x)h)-u(x)}
                   {\operatorname{sgn}(w_x)h}.
\]
Define the signed coefficient measures for the trace by
\[
 D=\tfrac14 w-C+\tfrac23\sum_x C_x x J_x,\qquad H=w/4-D .
\]
Both \(C\) and \(D\) annihilate the functions \(1\) and \(x\). The six masses are \(1,17/16,31/16,2,3,49/16\). At each mass \(H\) is the signed mean of \(\eta\) and \(C\) is its signed mean square. After accounting for the base multiplets, any outstanding pair of moments can be realized by the four-scalar/Dirac spectator described above. The raw spin-two cut and \(b_{\min}\) continue to be those of the original three-mass difference. Uniform flat background spectra are unchanged by the auxiliary curvature couplings.

At any timelike momentum \(s\), take \(f(x)=(s-4x)_+^{3/2}\). This function is continuously differentiable and convex at every \(x\), including \(x=s/4\). The full trace cut divided by the positive prefactor \(\sqrt{s}/(96\pi^2)\) is
\[
 \sum_x [D_x f(x)+C_x s(s-4x)_+^{1/2}]
 =\tfrac14 w[f]+\tfrac23\sum_x C_x x\,[J_x[f]-f'(x)].
\]
Every second term is nonnegative because the sign of the difference-quotient error agrees with the sign of \(C_x\). The first term is strictly positive for all \(s>4\). Together with the spin-two convexity this proves spectral positivity everywhere in both massive channels.

To check the physical subtraction coefficient put \(g(x)=x\log x\) and \(G=w[g]=\log(27/16)>1/2\). The last inequality follows from \(\log t\ge 2(t-1)/(t+1)\) for \(t\ge1\). Let \(E=(2/3)\sum_x w_x x(J_x[g]-g'(x))\). The derivative \(g''(x)=1/x\) gives \(0\le E\le(4/3)h/(1-h)=4/45\) by the integral Taylor remainder. Also \(w[xg']=G\). Consequently
\[
 \frac{b}{b_{\min}}=\frac{2H[g]}{3G}
 =\frac{20}{3}\left(\frac13-\frac{E}{G}\right)
 >\frac{28}{27}>1 .
\]
Direct evaluation gives \(1.16204795703345\). The physical tensor contact \(c_2=(b-b_{\min})/4\) is strictly positive. No extra Einstein term has been added. The trace exchange after removing its Einstein pole is the positive Stieltjes function proved above. This supplies a stable linear spectral realization for all conserved-source projectors in this *relative* matter response. Varying the curvature couplings moves genuine measurable stress vertices and local contacts; the procedure requires selecting those couplings.

The same finite construction has a fixed-Newton heavy-mass limit. Use base masses squared \(X-\sigma\sqrt{X},X,X+\sigma\sqrt{X}\), the same three \(w\)'s, and \(h=\sigma^2/16\). As \(X\to\infty\), \(G\to\sigma^2\). For each of the three base masses the curvature of \(g\) in its difference interval obeys \(xg''(x+t)\to1\) uniformly for \(|t|\le h\). Hence \(E\to4h/3=\sigma^2/12\) and
\[
 b/b_{\min}\longrightarrow 5/3,\qquad
 S_0(0)/b_{\min}
 =\frac{C[g]/3+D[g]}{G}
 =\frac14+\frac{10 E}{G}
 \longrightarrow 13/12 .
\]
For a positive spectral measure in either projector, \(0\le S_i(0)-S_i(z)\le S_i(0)z/[4(X-\sigma\sqrt X)+z]\) at \(z\ge0\); thus the full quadratic inverse tends to the Einstein inverse on each fixed Euclidean momentum window, with the matching spin-two and spin-zero massless residues. In the displayed scalar implementation some nonminimal couplings grow as \(X/h\). The comparison establishes the flat-space linear response. Higher curvature vertices, nonlinear constraint closure and the dynamical identification of a metric field require independent checks. The [regression](scripts/tensor_mass_split_trace_improvement.py) constructs all signed moments with rational arithmetic and checks the heavy asymptotics from the individual mass terms.

For the particular symmetric spectator assignment given above, the first nonlinear curvature coefficient already distinguishes this heavy limit from a full Einstein effective action. Start with minimal scalars (\(\eta=3/2\)) in the base \(A\)'s. At a base mass \(x\), define \(L=(20/3)|w_x|x/h\). Its spectator must supply signed first and second moments \(H'=L+17w_x/2,\ C'=31 w_x/4\); at its satellite the corresponding moments are \((-L,0)\). In the symmetric construction its signed third moment is \(H'^3/4+3H'|C'|/2\). With averages normalized per four scalars, expansion of this exact expression at each pair gives
\[
 \sum_y\frac{\Delta\overline{\eta^3}(y)}{y}
 =\frac{(20/3)^2}{4h^2}
 \left(\frac{20}{3}+\frac{51}{2}\right)
 \sum_x w_x^3 x + O(1),\qquad
 \sum_x w_x^3 x=-6X .
\]
The leading terms arise from \(L^3(1/x-1/(x+\operatorname{sgn}(w_x)h))/4\) and \(3(17/2)w_xL^2/(4x)\). Weighted first and second signed moments divided by \(y\) are bounded. Consequently the term proportional to \(\sum\Delta\overline{\xi^3}(y)R^3/y\) in the scalar heat expansion grows linearly in \(X\); lower powers of \(\xi\) in the same coefficient cannot cancel it. This is a nonlinear obstruction for the stated realization. One can change that coefficient independently: at each mass add four equally massive scalars with \(\eta=(r,r,-2r,0)\) in one setting and its negative in the other (with a common Dirac partner). Their signed moments through order two vanish, and the signed third mean is \(-3r^3\). Adjusting \(r\) changes the cubic coefficient without affecting any of the preceding Ward or quadratic checks. Controlling all higher vertices would require an additional principle.

### A bounded-coupling heavy limit on a prescribed geometry

The same convexity certificate permits a different heavy family whose nonlinear source action has a controlled limit. Keep the original three physical splitting masses \(X-\sigma\sqrt X,X,X+\sigma\sqrt X\) and choose \(\eta=0\) for all their scalars. In this convention \(\xi=1/4\). Their Einstein coefficient vanishes, while their spin-two cut is unchanged and their trace numerator is \(w[f]/4\). The shear sum rule still requires \(b_{\min}(X)\to \sigma^2/(32\pi^2)\) for a nonnegative net shear contact.

Now take **only spectators** at \(x=Xy\), with the six dimensionless \(y\)'s from the previous rational example. If \(C_y,H_y\) are that example's moment table, prescribe the signed means and squares of the spectators to be respectively \(2\sigma^2 H_y/X,\ 2\sigma^2 C_y/X\). There is zero signed field count at every spectator mass. Its \(D\) table is therefore \(-2\sigma^2 H_y/X\). Dilation preserves the sign of all directed-secant remainders and removes the \(w[f]/4\) term which belonged to the previous example's base multiplets. This entire trace-only response has nonnegative spectral weight at every timelike momentum; its TT cut is zero. The original split primary fields supply the strict trace and TT cuts above the common first threshold.

All varying \(\eta\)'s in the four-field spectator realization are \(O(X^{-1/2})\) or smaller. Since \(H\) annihilates the affine functions of \(y\), its logarithmic mass moment obeys the exact scale identity \(\sum_y(H_y/X)g(Xy)=H[g]\). The induced coefficient at every \(X\) is therefore
\[
 \frac{32\pi^2 b}{\sigma^2}=\frac43 H[g]
 =2\log(27/16)\,(1.16204795703345\ldots)
 =1.216078872966\ldots >28/27 .
\]
The strict inequality follows from the rational bound in the preceding proof and \(\log(27/16)>1/2\). In particular the TT contact is strictly positive for all sufficiently large \(X\); all massive spin-zero residues have the positive representation above.

For a fixed smooth closed four-dimensional Euclidean spin geometry, the **whole relative one-loop action on that prescribed background** converges to \(-b\int\sqrt g\,R\). Here is the control on nonlinear terms. Split the proper-time integral at any fixed small \(t_0>0\). Because the number of operators is fixed, their curvature couplings remain bounded, and their mass-squared shifts are at least \(X-\sigma\sqrt X\), the long-time part is exponentially small. For the short-time integral write the heat trace of each massless operator as \((4\pi t)^{-2}(a_0+t a_1+t^2 a_2+O_g(t^3))\); the remainder is uniform in this bounded family of couplings on the fixed smooth geometry. Its integrated contribution is \(O_g(1/X)\). Each primary or spectator zero-point multiplet cancels its relative volume term. The \(a_1\) contribution is the displayed Einstein coefficient. The signed primary \(a_2\) term is proportional to \(\log(1-\sigma^2/X)=O(1/X)\). At every spectator mass the spin and multiplicities are fixed, and the integrated change in \(a_2\) is linear in the signed means and squares, hence \(O_g(1/X)\). Their total mass-independent logarithmic divergence cancels by the exact zero sums. The remaining factors \(\log(x/X)=\log y\) are bounded. This proves the assertion, with an error \(O_g(1/X)\) in the action. Compactness, smoothness, prescribed metric and matched boundary conditions are substantive restrictions. The calculation supplies neither a quantum measure over metrics nor an identification of a metric operator inside the autonomous vacuum dynamics.

## 11. Absolute metric forces in one matter setting

### A scale and shape susceptibility

Use one copy of the minimally coupled stable split vacuum specified in the [scalar, Dirac and Proca calculation](FOUR_SPIN_CROSSED_EXCHANGE_KINETIC.md). Its cosmological heat weights cancel mode by mode, its two divergent Ricci moments vanish, and its finite Ricci coefficient is \(b_{\min}>0\). At fixed squared masses \(X-\sigma\sqrt X,X,X+\sigma\sqrt X\), a covariant ultraviolet regulator leaves local terms proportional to integrated \(C^2,R^2,E_4\), where \(C\) is the Weyl tensor and \(E_4\) the Euler density. The coefficients depend on the regulator and curvature-scale matching. Their integrated values in four dimensions are invariant under constant changes of metric scale. Consequently the **absolute** source functional has the finite response
\[
 {\cal P}(g)=\left.\tfrac12\partial_\tau
      \Gamma_{\rm abs}[e^{2\tau}g]\right|_{\tau=0},\qquad
 \delta_h {\cal P}(g)=-b_{\min}\,\delta_h\int\sqrt g R
     +O_g(X^{-1}).
\]
Here the test metric is smooth, closed and Euclidean, and \(h\) is any smooth shape variation in a bounded smooth family. Taking the uniform scale derivative of a volume term would give twice that term; the stated field content cancels the volume term. An independently added finite bare Einstein term would add its coefficient to the answer. The remainder bound follows by integrating the heat expansion after its first three terms, with the same metric derivatives. Each heavy mass is bounded below by \(X-\sigma\sqrt X\), and each differentiated integrated remainder divided by proper time is \(O_g(1)\) near zero. All curvature-squared contributions drop out, including their finite mass logarithms. A covariant regulator removed before the heavy limit or a jointly controlled cutoff is required. A cutoff tied to a fixed set of coordinate momenta can break the metric Ward identity.

The susceptibility uses the integrated stress trace and its metric variation in one setting. The latter includes the explicit variation of the trace insertion. On an ultrastatic product with time circumference \(T\), sending \(T\) to infinity turns it into a ground-state measurement: \({\cal P}/T=(1+D_{\rm space})E_0/2\), with \(D_{\rm space}\) a uniform spatial scale derivative. The mixed response gives the static shape derivatives of this expression in the same vacuum. For the ordinary first variation \(\delta_h\Gamma\), the curvature-squared ambiguity also disappears on every Einstein background. The Euler variation vanishes, the Weyl-squared variation is proportional to the Bach tensor, and the \(R^2\) variation vanishes at constant \(R\) and \(\mathrm{Ric}=Rg/4\). Away from this class, an unprojected absolute force retains a curvature-squared dependence. The positive matter stress spectrum in the ultraviolet remains present.

There are two spectral checks. On \(S^2(a)\times S^2(l)\), \(\int R\,dV=32\pi^2(a^2+l^2)\). For the variation \(a\partial_a\), the coefficient of the logarithmic proper-time cutoff in the ordinary force is \(8(a^2/l^2-l^2/a^2)/3\); the scale-shape response has zero logarithmic coefficient. This follows from \(C^2=R^2/3\) on the product and the absolute curvature-squared heat coefficient in the linked calculation. The checker builds the scalar and Dirac heat sums directly from \(\ell(\ell+1)/a^2\) with multiplicity \(2\ell+1\), and \(n^2/a^2\) with multiplicity \(4n\). The one-form trace on each sphere is twice the scalar trace with its zero mode removed. At \(a=2,l=3\), the mixed force divided by its Einstein prediction is \(1.002899,1.000665,1.000104\) for \(X=20,80,320\) and \(\sigma=1\). The independently summed ultrastatic cylinder \(\mathbb R_{\rm time}\times S^2(2)\times S^1(3)\), with common periodic spatial conditions, gives \(0.999094,0.999727,0.999877\) for the spatial-circle strain. [Absolute heat and ground-energy test](scripts/tensor_absolute_vacuum_force.py)

### A holonomy selected by one passive matter vacuum

A finite internal ring gives an additional curvature coupling that is measurable even if one allows a finite, holonomy-independent Einstein contact. Take \(K\ge3\) sites and a unitary nearest-neighbor translation whose product around the ring is \(e^{i\theta}\). The bosonic mass matrix is a positive nearest-neighbor covariant Laplacian plus \(M^2>0\). Its squared masses are
\[
 x_n(\theta)=M^2+2v\big[1-\cos((2\pi n+\theta)/K)\big],
 \quad n=0,\ldots,K-1,\qquad v>0 .
\]
For a local fermion realization use a chiral mass hopping \(m_0-m_1UT\), with \(m_0-m_1=M,\ m_0m_1=v\); its squared singular values are exactly \(x_n(\theta)\). Two complex scalars provide four real scalar components per mode. A charge-conjugate duplicate can be taken to cancel any parity-odd phase of chiral rephasings; all formulas below are per original copy. The U(1) bundle here is an additional microscopic assumption. Finite induced Einstein coefficients from physically gapped towers have a related continuum Kaluza–Klein precedent. [Kehagias, Partouche and de Vaulchier](https://arxiv.org/abs/1912.09939)

At the same operating point put four minimally coupled scalars and one Dirac at twist \(\theta\), and another four scalar/Dirac multiplet at twist \(\theta+\pi\) with scalar coupling \(\xi=1/2\). Their Ricci heat weights are \(+6,-6\). Each multiplet has zero flat vacuum energy mode by mode. The two Ricci ultraviolet moments cancel because both towers have the same number of modes and same sum of squared masses. Their finite Einstein contribution is
\[
 b(\theta)=\frac1{32\pi^2}\sum_{n=0}^{K-1}
       [x_n(\theta)\log x_n(\theta)-x_n(\theta+\pi)\log x_n(\theta+\pi)].
\]
Both towers exist simultaneously. The opposite heat weights arise from scalar curvature couplings in the real determinant of physical positive-mass fields. Let \(r=2v/(M^2+2v+\sqrt{M^4+4M^2v})\). The complex Fourier coefficient of \(x\log x\) as a function of lattice momentum at \(j\ge2\) is
\[
 u_j=\frac{v r^{j-1}}{j}\left(\frac1{j-1}-\frac{r^2}{j+1}\right)>0.
\]
It follows by expanding \(\log(1-2r\cos p+r^2)\). The discrete mode sum selects multiples of \(K\), and the half twist selects odd winding,
\[
 b(\theta)=\frac{4K}{32\pi^2}
       \sum_{\ell\ge1,\ \ell\ {\rm odd}} u_{\ell K}\cos(\ell\theta).
\]
Thus \(b(0)>0\) and \(b''(0)<0\). These statements concern the induced contribution; a chosen bare Einstein contact shifts only its constant Fourier component. A gauge-invariant counterterm supported on a contractible proper subset of the internal ring is independent of a flat constant holonomy. This protection assumes the given microscopic gauge locality and excludes an independently supplied Wilson loop wrapping the ring.

The same vacuum can select the operating holonomy. Add four charged conformal scalars, \(\xi=1/6\), at twist \(\theta\), together with one neutral Dirac at twist zero and a further neutral four-scalar/Dirac multiplet with \(\xi=1/3\) at the same untwisted masses. The latter has Ricci heat weight \(-2\), canceling the neutral Dirac weight \(+2\) mode by mode. The charged scalars have zero Ricci weight. At \(\theta=0\) all selector vacuum energies cancel as well. The exact flat selector potential per four-volume is
\[
 V(\theta)=\frac{K}{4\pi^2}\sum_{\ell\ge1}(1-\cos\ell\theta)
 \int_0^\infty \frac{dt}{t^3}\,
    e^{-(M^2+2v)t}\,I_{\ell K}(2vt).
\]
It follows by summing the heat trace around the ring using the Fourier series of \(e^{2vt\cos p}\). Each coefficient is strictly positive. Absolute convergence near \(t=0\) follows from \(I_K(2vt)=O(t^K)\); the positive gap controls the large-\(t\) tail. The unique minimum modulo \(2\pi\) is \(\theta=0\), with \(V(0)=0\) and \(V''(0)>0\). The curvature dependence of the **static restoring coefficient** there is \(V''(0)-b''(0)R+O(R^2,\nabla^2R)\) at leading curvature order. In particular a finite holonomy-independent Einstein contact cannot change this mixed observable. Conversion into an oscillation frequency requires the holonomy's own kinetic normalization.

At finite spatial volume and finite matter regulator, a quantum ring holonomy with kinetic operator \(-\partial_\theta^2/(2I)\) has a controlled heavy-inertia limit whenever its regulated matter ground is smooth, uniformly gapped, and has the same isolated minimum. Positivity gives \(H\ge E_{\min}+V_{\rm box}(\theta)-V_{\rm box}(0)\). A trial ground section times a packet of width \(I^{-1/4}\) gives an upper error \(O(I^{-1/2})\) by the positive second derivative and bounded local derivatives of that section. Ground weight outside any fixed arc about zero is consequently \(O(I^{-1/2})/\min_{\rm outside}(V_{\rm box}-V_{\rm box}(0))\). For a common finite cutoff on spatial momentum the sign holds before taking any continuum limit. At each spatial momentum \(p\) the physical selector zero-point energy is \(2\sum_n[\sqrt{p^2+x_n(\theta)}-\sqrt{p^2+x_n(0)}]\). The integral representation of the square root gives positive multiples of \(1-\cos(\ell\theta)\) with weights \((2K/\sqrt\pi)\int_0^\infty t^{-3/2}e^{-(p^2+M^2+2v)t}I_{\ell K}(2vt)\,dt\). The selector ground and its gap are smooth for this finite collection of massive modes. The concentration estimate therefore applies to the full coupled rotor and matter vacuum in this order of limits. A finite rotor has an additional zero-point energy. Within the adiabatic rotor Hamiltonian with the continuum potential above and exact canonical kinetic term, positivity is even more direct: in the integer-momentum basis every off-diagonal hopping coefficient from \(V\) is negative, the nearest-neighbor coefficient is nonzero, and the ground coefficients can all be chosen positive. Hence every \(\langle\cos(\ell\theta)\rangle\) is positive. This finite-inertia argument relies on the stated rotor kinetic form.

For \(K=5,\ M=.7,\ v=1.2\) one finds \(b(0)=0.000249161772527\), \(-b''(0)=0.000249489983416\) and \(V(\pi)=0.000681261356515\). A 45-mode adiabatic rotor calculation yields \(\langle b\rangle/b(0)=0.509426,0.957346,0.995706\) at inertias \(10^3,10^5,10^7\). The model selects a nonzero, ultraviolet-finite curvature response from coexisting stable matter in one flat vacuum. It prescribes the common metric and permits independent purely geometric contacts. The ultraviolet curvature-squared metric divergence and the question of a microscopic graviton remain. [Mode sums, winding potential and rotor checks](scripts/tensor_absolute_vacuum_force.py)

The internal ring admits a heavy limit with fixed curvature couplings and fixed induced Einstein coefficient. Set \(X=M^2\), \(v=\kappa X^{1-1/K}\) with \(K\ge3,\ \kappa>0\) fixed. Then \(r\sim v/X\); all winding harmonics of \(b\) above the first vanish and
\[
 b(\theta)\longrightarrow b_*\cos\theta,\qquad
 b_*=\frac{\kappa^K}{8\pi^2(K-1)}.
\]
The first harmonic \(d_1\) of the selector potential has
\[
 \frac{d_1}{X}\longrightarrow
 \frac{K\kappa^K}{4\pi^2 K!}\int_0^\infty u^{K-3}e^{-u}\,du
 =\frac{2b_*}{K-2}.
\]
Indeed put \(u=Xt\) in the winding formula and expand the first term of \(I_K(2vu/X)\). The bound \(e^{-2y}I_n(2y)\le y^n/n!\) for \(y\ge0\) follows by the Bessel series and \(I_0(2y)\le e^{2y}\). After integration it bounds the higher \(d_\ell/X\) by \(KX(v/X)^{\ell K}/[4\pi^2(\ell K)(\ell K-1)(\ell K-2)]\), also after summation with \(\ell^2\) for the second angular derivative. Thus \(V(\theta)/X\to 2b_*(1-\cos\theta)/(K-2)\), the chosen flat branch stays energetically isolated, and the ratio of the curvature shift of its static spring to the flat spring obeys \(-b''(0)/V''(0)\sim(K-2)/(2X)\). The quantum-inertia and regulator limits still require their stated order or uniform bounds on the full rotor and matter ground.

### A single-vacuum ultraviolet test for the proposed metric propagator

At the selected flat holonomy the ring has \(4K\) physical four-scalar/Dirac multiplets, counting the conformal selector and its neutral Dirac together. Each scalar curvature improvement leaves the absorptive TT port unchanged. The absolute high-energy spectral density of a Frobenius-unit traceless shear therefore satisfies \(\rho_2(s)/s^2\to c_T=4K/(384\pi^2)>0\), with \(s\) timelike momentum squared. For one constituent multiplet of squared mass \(x\), the density is \(s^2(1-4x/s)_+^{3/2}/(384\pi^2)\). An absolute determinant needs curvature and curvature-squared local subtractions. These change the affine part of its shear form factor \(F_2(z)\). At Euclidean \(z>0\), the second derivative is convergent and independent of both subtractions,
\[
 F_2''(z)=2\int_0^\infty \frac{\rho_2(s)}{2s(s+z)^3}\,ds,\qquad
 zF_2''(z)\longrightarrow c_T/2 .
\]
For each multiplet substitute \(u=s/(s+z)\); after normalization its integrand on \((0,1)\) is \(u[1-(4x/z)(1-u)/u]_+^{3/2}\), bounded by \(u\). Hence \(F_2(z)/(z\log z)\to c_T/2\) for any finite curvature-squared subtraction constant, including after choosing a positive infrared coefficient \(F_2(0)\). If the reciprocal \(G_2=1/[zF_2(z)]\) itself described a positive-metric spin-two field with its infrared massless pole, an unsubtracted positive spectral representation of its dispersive part would require \(zG_2(z)\ge 1/F_2(0)\) for every spacelike \(z>0\). The calculated reciprocal tends to zero even after multiplication by \(z\). A finite polynomial contact of the propagator cannot produce its decaying ultraviolet form while retaining that positive pole bound. Thus the positive constituent vacuum with a positive finite Einstein coefficient still fails this all-energy metric-field test. A separate completion would have to modify the proposed inverse or its interpretation as a physical helicity-two propagator.
