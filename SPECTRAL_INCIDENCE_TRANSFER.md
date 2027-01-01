# A fixed-Hilbert-space transfer for a signed simplex valuation

The geometric input is a finite graded set of possible simplices. An
auxiliary direction and threshold specify which of them are active. Averaging
their signed indicator recovers a chosen curvature valuation when the
corresponding integral-geometric identity holds. The issue here is whether
this signed count can be a ground energy and exert a force while activation
changes. Units below set \(\hbar=1\).

## 1. Energy on each active set

Let \(\Gamma=\Gamma^*=\Gamma^{-1}\) be the diagonal simplex grading and
\(D=D^*\) a finite incidence operator with \(D\Gamma+\Gamma D=0\).
On a fixed active set, use the two number-conserving one-fermion Hamiltonians
\(h_\pm=D\pm m\Gamma\), with \(m>0\). They obey
\(h_-=-\Gamma h_+\Gamma\) and \(h_\pm^2=D^2+m^2 I\). Their summed filled-sea
energy is \(-\operatorname{Tr}\sqrt{D^2+m^2I}\). The gap along \(D\mapsto tD\)
keeps the negative-level counts fixed, so \(N_+-N_-=-\operatorname{Tr}\Gamma\).
A uniform splitting \(+\eta N_+-\eta N_-\), \(|\eta|<m\), leaves both seas
unchanged. Two real bosonic oscillators per simplex with spring matrix
\(D^2+m^2 I\) cancel the filled-sea energy before the splitting, leaving
\(-\eta\operatorname{Tr}\Gamma\) exactly. This uses only the frequencies of
the normal modes. The spring matrix is finite range when \(D\) is.

Changing the active Fock space at a threshold does not specify time evolution.
On a fixed space, a Hamiltonian commuting at all times with a fixed charge
preserves every one of its sectors. Whenever two threshold plateaus require
different values of that charge, a closed preparation cannot follow both
ground states through such an evolution.

## 2. A gapped interpolation preserving total fermion number

Preallocate three flavors for each potential simplex, with charges
\((+1,-1,0)\). The last is a neutral auxiliary orbital. For activity
\(0\le a_i\le1\) put \(A=\operatorname{diag}(a_i)\) and \(D_a=ADA\).
Before the bias, the one-particle Hamiltonian is
\[
 H_0(a)=U(a)\big[(D_a\otimes I_2 +m\Gamma\otimes\sigma_z)
                    \mathbin{\oplus} mI_{\rm neutral}\big]U(a)^*.
\]
The onsite real rotation \(U_i\) mixes only the negative mass orbital and the
neutral one through angle \(\theta_i=(1-a_i)\pi/2\). At \(a_i=0\) they swap.
At \(a_i=1\) the charged mass basis is intact. Add
\(\eta I\otimes\operatorname{diag}(1,-1,0)\) in the physical basis and retain
the two boson copies with spring \(D_a^2+m^2 I\). At every interpolation the
unbiased sea energy cancels its boson zero-point energy. After bias the
fermion gap around zero is at least \(m-|\eta|\), since the added operator has
norm \(|\eta|\). The ground state always has exactly one filled level per
possible simplex in total. It can transfer a fermion between charged and
neutral flavors. The applied splitting is a flavor bias during this transfer.

For any binary activity mask, the active block gives the calculation of
§1. Each inactive orbital has its neutral level at \(-m\), the two charged
levels at \(m\pm\eta\) and zero net energy after adding its oscillator
energy \(m\). Thus the Hamiltonian realizes
\[
 E_{\rm gs}(a)=-\eta\sum_i\Gamma_{ii}a_i,
 \qquad a_i\in\{0,1\},
\]
without a geometry-dependent scalar energy shift. Intermediate energies
are smooth for smooth switches. The uniform gap of the finite fast system
controls changes on a prescribed sufficiently slow path at fixed switch
width and finite channel count. An autonomous quantum geometry with the
ordinary kinetic operator also has derivative couplings to the fast modes,
including the diagonal Born–Huang term. A many-channel continuum limit
requires bounds on these couplings and a normalization of inertia, energy
and the detector density. [Time-dependent Born–Oppenheimer theory](https://arxiv.org/abs/0712.4369)

## 3. Ground force and real-time force at a moving threshold

One local orbital of grade \(s=\pm1\) already resolves the order-of-limits
question. In the charged-negative and neutral basis its one-particle block is
\[
 H_s(\theta)=m\begin{pmatrix}-\cos2\theta&-\sin2\theta\\
   -\sin2\theta&\cos2\theta\end{pmatrix}
       -\begin{pmatrix}s\eta&0\\0&0\end{pmatrix}.
\]
The other charged orbital stays positive throughout. Including the oscillator
energy, the ground energy in this two-state block is
\[
 E_s(\theta)=m-\tfrac12s\eta-
 \sqrt{m^2+sm\eta\cos2\theta+\eta^2/4}.
\]
Let \(u=(x-y)/\epsilon\) for geometry \(x\) and uniform detector threshold
\(y\in[0,1]\). Choose \(\theta(u)=\pi/2\) for \(u\le-1\), \(0\) for
\(u\ge1\), with a smooth interpolation. For \(\epsilon<x<1-\epsilon\),
the negative derivative of the threshold-integrated ground energy is exactly
\(s\eta\). This follows by integrating the derivative of \(E_s\) across
the switch. No distributional limit is needed for this one threshold.

Now prepare the neutral ground state before each switch and sweep
\(x(t)=vt\) with \(v>0\). The channels are independent and their evolving
states are shifted copies. Write \(\psi(u)\) for the common state solving
\(i(v/\epsilon)\psi'=H_s\psi\). The channel-averaged force at an interior
point is exactly
\[
 F_{\rm dyn}=-\int_{-1}^{1}\langle\psi,H'_s\psi\rangle\,du
 =s\eta-(2m+s\eta)P_{\rm exc}(v/\epsilon).
\]
Indeed \(d\langle H_s\rangle/du=\langle H'_s\rangle\), so the integral only
uses the initial energy and the *actual* outgoing energy. At the end the
neutral state costs \(2m+s\eta\) above the charged ground state. In the
slow limit \(v/\epsilon\to0\) the fixed positive gap implies
\(P_{\rm exc}\to0\). In the sharp limit at fixed \(v\), the unitary converges
to the identity over the switch, \(P_{\rm exc}\to1\) and the force converges
to \(-2m\) for either grade. [Gapped adiabatic estimates](https://arxiv.org/abs/quant-ph/0603175)

For \(m=2,\eta=0.3\), direct Schrödinger integration gives the two forces
\(+0.299999990,-0.300000009\) at \(v/\epsilon=0.05\). At \(v/\epsilon=100\)
both approach \(-4\), giving \(-3.998857342,-3.999016783\). Integration of
the force independently of the final occupation verifies the work identity.
The same check tests all 32 masks of a five-orbital incidence system and
the gap on thirty intermediate configurations. [Reproduction script](scripts/tensor_spectral_adiabatic_gluing.py)

For several coupled thresholds on a fixed finite complex, suppose the set
where a switch is intermediate has detector measure tending to zero.
Intermediate energies are uniformly bounded on the compact activity cube,
so integrated ground energies converge to the signed valuation and their
gradients converge as distributions in the geometry coordinates when the
energy convergence holds locally in \(L^1\). Pointwise convergence of
forces requires additional regularity of the threshold surfaces. The
single-channel exact dynamical calculation does not establish uniform
adiabaticity of interacting channels in a refinement limit.

## 4. An exact additional momentum coupling

For one geometry coordinate, let \(P(x)\) be the smooth occupied ground-line
projector of the fast system and take \(U'=[P',P]U\), \(U(x_0)=I\).
Since \([[P',P],P]=P'\), this unitary transports \(P(x_0)\) to \(P(x)\).
For the slow momentum choose the self-adjoint conjugate
\(\Pi=U(-i\partial_x)U^*=-i\partial_x+iU'U^*\). With the corresponding
unitarily transformed domain,
\[
 U^*\left(\frac{\Pi^2}{2M}+H_{\rm fast}(x)\right)U
 =-\frac{\partial_x^2}{2M}+U^*H_{\rm fast}(x)U.
\]
The constant ground line is an exact reducing sector. The induced slow
Hamiltonian on it is \(-\partial_x^2/(2M)+E_{\rm gs}(x)\) at every mass.
Independent simplex channels admit a product of onsite transports.

For coupled incidence matrices this current can be constructed with
exponentially localized quadratic coefficients. Assume bounded coordination,
uniformly bounded finite-range real incidence, fixed \(m>|\eta|\), smooth
switches of fixed width and a local geometric variation \(\partial_j\) whose
matrix derivatives have support in a finite neighbourhood \(S\). Let
\(P_F=\mathbf1_{(-\infty,0)}(h_F)\) for the full three-flavor biased matrix of
§2. Its one-particle anti-Hermitian generator is
\(K_{F,j}=[\partial_j P_F,P_F]\). Its fermion second quantization transports
the Slater sea. For each real oscillator copy put
\[
 L=(D_a^2+m^2 I)^{1/4},\quad (V_L f)(q)=(\det L)^{1/2} f(Lq),\quad
 B_j=L^{-1}\partial_j L,\quad
 K_{B,j}=(\partial_j V_L)V_L^*=(B_j q)\cdot\nabla_q+
                                     \tfrac12\operatorname{Tr}B_j.
\]
Indeed the real unit Gaussian is carried by \(V_L\) to the oscillator ground
state of precision \(L^TL\). These formulas compute the current from the
instantaneous local matrices. They also allow several slow coordinates.
For \(K_j=d\Gamma(K_{F,j})+\sum_{\rm copies}K_{B,j}\), each
\(\Pi_j=-i\partial_j+iK_j\) covariantly preserves the product ground line.
On an orientable real ground-line chart choose a smooth real normalized
vacuum \(\chi\). Then \(\partial_j\chi=K_j\chi\): both derivatives are
perpendicular to \(\chi\), and they induce the same derivative of the
rank-one projector. Consequently \(\Pi_j(\chi f)=\chi(-i\partial_j f)\).
For smooth compactly supported slow test functions this gives exact reduced
kinetic energy in every coordinate, with self-adjoint realizations taken
through the corresponding closed kinetic forms. A global sign holonomy
can persist if the real vacuum line is nonorientable.

For locality let \(W=e^{\alpha d(\cdot,S)}\) on the incidence graph. For
each underlying finite-range real symmetric matrix \(J\), the Schur row
and column sum bounds give
\(\|W^{\pm1}JW^{\mp1}-J\|\le C(e^{\alpha R}-1)\) where \(R\) is its
range. Take \(\alpha>0\) small compared with the contours' fixed distance
to the spectrum. Neumann inversion then bounds both weighted conjugates
of \((z-J)^{-1}\) uniformly along each contour. For a local derivative,
\[
 \partial_j f(J)=\frac{1}{2\pi i}\oint f(z)(z-J)^{-1}
                  (\partial_j J)(z-J)^{-1}\,dz.
\]
Inserting \(W\) at both ends gives a uniform operator norm, since
\(W(\partial_jJ)W\) is supported on \(S\). Apply this argument to the sea
projector using a contour around the negative spectrum, and to the powers
\(z^{\pm1/4}\) on the positive spring spectrum. It bounds
\(\|WK_{F,j}W\|\) and \(\|WB_jW\|\), so their \(ik\) coefficients decay at
least as \(C e^{-\alpha(d(i,S)+d(k,S))}\). For the unbounded oscillators
this statement concerns the coefficients of their quadratic forms. An
individual global coordinate moving all simplices has no fixed local \(S\).
The bounds also depend on switch derivatives as the width goes to zero.

For one simplex register the compensated system has a quantitative full
time-evolution limit. Put \(N\) thresholds \(y_k=(k-1/2)/N\) on \([0,1]\)
and choose the energy per detector, \(H_{\rm fast}=N^{-1}\sum_kH_k\), as
the potential coupled to the slow position. The associated product ground
line is exactly reducing at each \(N\). Define
\[
 V_{\epsilon,N}(x)=N^{-1}\sum_k E_s(\theta((x-y_k)/\epsilon)),\qquad
 V(x)=-s\eta\min(1,\max(0,x)).
\]
The intermediate energy is between its two plateau values. At most
\(2N\epsilon+2\) summands can differ from the sharp detector. Its midpoint
empirical distribution approximates the uniform distribution function to
\(1/N\) uniformly. Hence \(\|V_{\epsilon,N}-V\|_\infty\le
|\eta|(2\epsilon+3/N)\). Identify the physical reducing sector with the
slow wavefunctions via \(f\mapsto\chi f\) at each \(N,\epsilon\). The actual
unitary there, with the compensating current, obeys
\[
 \left\|e^{-it(p^2/(2M)+V_{\epsilon,N})}
          -e^{-it(p^2/(2M)+V)}\right\|
 \le |t\eta|(2\epsilon+3/N)
\]
by the Duhamel formula. This holds for arbitrarily fast incident packets
on that sector. The normalization reduces excitation gaps with \(N\), but
no adiabatic approximation is used. This estimate controls the unitary and
bounded readouts under the sector identifications. Derivatives of an
individual finite-detector potential can still have sharp peaks. The same
argument works for any uniform approximation to a bounded multivariable
potential on a specified slow domain, provided the exact reducing transport
and compatible boundary conditions are retained.

The compensation requires an additional microscopic momentum coupling
selected from the fast projectors and oscillator precisions. The spectral
distance and angular slicing rules alone do not supply that coupling, the
kinetic term of the geometry, or Lorentzian lapse and shift constraints.
