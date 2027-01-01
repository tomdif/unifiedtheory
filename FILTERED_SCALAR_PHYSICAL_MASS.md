# Physical scalar mass and scattering in the filtered convex model

In the positive quartic model there are two distinct outcomes. At fixed positive bare coupling the canonical scalar loses all finite-energy spectral weight at fixed physical momentum. At \(\lambda/a^2\to\kappa\ge0\) it instead has the Schwinger functions of a free field with squared mass \(m^2+\kappa C_*/2\). The constant is \(C_*=0.0100239463669\) for the specified filter. This supplies a matter excitation for the protected translation charge while also determining its limiting scattering. [Hamiltonian, filter and convexity bound](INTERACTING_VACUUM_SPATIAL_CHARGE.md)

Use continuous time and a periodic spatial cube of side \(\ell\ge\ell_0>0\), with \(n=\ell/a\) integral, \(J=n^3\) sites and physical volume \(V=\ell^3\). The momentum lattice is the first Brillouin zone. The orthonormal real coordinates \(q_x=a^{3/2}\phi_x\) have Fourier coordinates \(q_p=J^{-1/2}\sum_x e^{-ipx}q_x\), with \(q_p^\dagger=q_{-p}\). The quartic is the positive, unsubtracted \(\lambda a^3\sum_x(X\phi)_x^4/4!\). Assume a fixed \(m>0\), \(R=L=\lceil\log^2(1/(am))\rceil\), and \(0\le\lambda(a)\le\lambda_{\max}<\infty\). Constants below can depend on \(m,\ell_0,\lambda_{\max}\). Bounded bare masses converging to a strictly positive limit are covered with the same estimates when bounded uniformly away from zero.

## Exact equation for the field on the interacting vacuum

Let \(\psi\) be the true ground state, \(H_e=H-E_0\), and \(C_X=\langle(X\phi)_x^2\rangle_\psi\), independent of \(x\). Extract the exact linear component of the force by writing
\[
 \omega_p^2=E_R(p)^2+\frac{\lambda}{2} C_X X(p)^2,\qquad
 [H,[H,q_p]]=\omega_p^2 q_p+F_p .
\]
Here \(F_p\) is the Fourier transform of \((X\phi)^3-3C_X(X\phi)\), with coefficient and external \(X\) obtained by differentiating the quartic. In particular its third derivative on an ordered momentum triple \((k,l,r)\) has modulus \(\lambda|X_pX_kX_lX_r|/V\) when \(k+l+r=p\), and vanishes otherwise. Its zeroth and second derivative means vanish by field parity. Its first derivative mean vanishes by the definition of \(C_X\).

Iterating the vacuum variance bound three times gives
\[
 \|F_p\psi\|^2 \le
 \frac{\lambda^2}{8 V^2}\sum_{k,l}\frac{1}{E_R(k)E_R(l)E_R(p-k-l)}
 \le C\lambda^2 a^{-3}.
 \tag{1}
\]
For the last step, \(e_k=aE_R(k)\) satisfies \(e_k\gtrsim[(am)^2+|ak|^2]^{1/2}\). Indeed the normalized density proportional to \(\sin^{2R}(x/2)\) on \([0,\pi]\) shifts to the right as \(R\) increases by its monotone density ratio. In the defining formula for \(f_R\), this implies \(f_R\ge f_1=\sin x\) and hence \(s_R\ge s_1=2(1-\cos x)\). The normalized counting measure on the zone has \(\|1/e\|_{3/2}\le C\), by shell counting, including the zero mode when \(\ell\ge\ell_0\). Young's convolution inequality applied to three factors proves (1). All Fourier estimates can equivalently be performed on real sine and cosine coordinates.

## Ultraviolet covariance fixes the mass

Set \(y=q/\sqrt a\), with conjugate momenta \(\pi_y\); the dimensionless Hamiltonian \(aH\) has harmonic frequencies \(e_k\) and interaction \(\lambda\sum_x(Xy)_x^4/4!\). Put \(C_a=a^2 C_X=\langle(Xy)_x^2\rangle\). The trial free vacuum has \(C_a^0=J^{-1}\sum_k X_k^2/(2e_k)\le C\). Positivity of the interaction and the Gaussian energy trial give \(J^{-1}\sum_k e_k\langle n_k\rangle\le C\lambda\) for the dimensionless free oscillator occupations in the true ground state. The trial also gives \(J^{-1}\sum_k\langle \pi_{y,k}^\dagger\pi_{y,k}\rangle\le C(1+\lambda)\). Translation invariance and \(0\le X_k\le1\) yield the same upper bound for \(\langle (X\pi_y)_x^2\rangle\). Since \([(Xy)_x,(X\pi_y)_x]=iJ^{-1}\sum_k X_k^2\), and a fixed zone cube remains inside the passband, the uncertainty relation gives
\[
 c/(1+\lambda)\le C_a\le C_a^0 .
 \tag{2}
\]
The upper bound follows from interacting Gaussian covariance domination.

There is convergence of \(C_a\) to a calculable constant when \(\lambda(1+|\log(am)|)\to0\). For a real harmonic mode of variance \(v\), put \(r=2e_kv\le1\) by covariance domination. The uncertainty relation gives \(\langle n_k\rangle\ge(1-r)^2/(4r)\), hence \(1/(2e_k)-v\le\sqrt{\langle n_k\rangle}/e_k\). Summation and Cauchy–Schwarz give
\[
 0\le C_a^0-C_a\le C\sqrt{\lambda\,J^{-1}\sum_k e_k^{-3}}
 \le C\sqrt{\lambda(1+|\log(am)|)} .
\]
The binomial filter tends pointwise away from its faces to the indicator of the cube \(|\theta_i|<b=2\arcsin(1/\sqrt 8)\). Also \(e(\theta)\to|\theta|\) away from the origin on the interior of the zone. The sum converges to the integral by first deleting narrow face strips and a ball about zero; the ball contributes \(O(\epsilon^2)+O(a^2)\) uniformly in \(\ell\). Thus
\[
 C_*=\lim C_a^0=\int_{[-b,b]^3}\frac{d^3\theta}{(2\pi)^3\,2|\theta|}
 =\frac{b^2}{16\pi^3}\left[24\log\frac{1+\sqrt3}{\sqrt2}-2\pi\right].
\]
The last equality follows from the divergence theorem with vector field \(\theta/|\theta|\), followed by a two-dimensional face integral. [Constant and interacting force check](scripts/tensor_filtered_scalar_mass.py)

The same proof applies to the rotationally symmetric limiting window used for the local stress. Set \(z_R=\sum_i s_R(\theta_i)/(3\pi^2)\) and use the binomial probability \(\Pr[\operatorname{Bin}(L,z_R)\le\lfloor L/64\rfloor]\) for \(X\). Since \(0\le s_R(x)\le x^2\) on the zone, \(z_R\in[0,1]\). The stencil radius is at most \(LR\) in lattice units and \(aLR\to0\). Its limit is the indicator of the ball of radius \(b_{\rm rad}=\pi\sqrt3/8\), up to its boundary of zero volume. Spherical integration gives \(C_*^{\rm rad}=b_{\rm rad}^2/(8\pi^2)=3/512\). The finite squared-mass shift is consequently \(3\kappa/1024\). Both spectral regimes and the Wick-recursion estimate below hold with this replacement. [Local spatial stress](LOCAL_VACUUM_SPATIAL_STRESS.md)

## Two spectral regimes

For bounded \(\lambda\) with \(\lambda/a^2\to\infty\), (2) yields \(\omega_p^2\gtrsim\lambda/a^2\) at fixed \(p\). Project the exact equation \((H_e^2-\omega_p^2)q_p\psi=F_p\psi\) to any fixed excitation-energy interval \([0,E]\). For sufficiently small \(a\),
\[
 \|\mathbf1_{[0,E]}(H_e)q_p\psi\|\le C_E\sqrt a .
\]
Even the energy-weighted spectral weight in that interval vanishes. This excludes a finite-energy pole of the canonical scalar with nonvanishing canonical residue, including at fixed positive bare \(\lambda\). The estimate permits states associated with other operators.

For \(\lambda/a^2\to\kappa<\infty\), the variance comparison fixes \(\omega_p^2\to p^2+m^2+\kappa C_*/2\), and (1) gives \(\|F_p\psi\|\le C\sqrt a\). Write \(b_p=(\sqrt{\omega_p}q_p+i\pi_p/\sqrt{\omega_p})/\sqrt2\). The exact relation \((H_e+\omega_p)b_p\psi=-F_p\psi/\sqrt{2\omega_p}\) implies \(\langle b_p^\dagger b_p\rangle=O(a)\), uniformly for fixed momenta. For any fixed set of modes the probability outside their joint \(\omega\)-vacuum is at most their summed occupation. Their reduced state therefore approaches this Gaussian pure state in trace norm. Together with (1) this gives a mass-shell line with limiting coordinate weight \(1/(2\sqrt{p^2+m^2+\kappa C_*/2})\). This assertion concerns the limiting spectral measure; a single exact eigenvalue at each regulator is unnecessary. If a target mass \(m_{\rm phys}^2>\kappa C_*/2\) is desired, choosing \(m=\sqrt{m_{\rm phys}^2-\kappa C_*/2}\) retains the positive convex Hamiltonian.

## Limiting scattering of the canonical scalar

The Euclidean ground-state process has a positive stationary path measure by the ground-state transform. Write \(S_j\) for its time-ordered field moments. In the first time variable the oscillator equation gives the distributional identity
\[
 (-\partial_t^2+\omega_p^2)S_j(q_p(t),\ldots)
 =\sum_{s=2}^j \delta(t-t_s)\delta_{p,-p_s}\,S_{j-2}(\ldots\widehat{s}\ldots)
 - S_j(F_p(t),\ldots).
\]
Between insertions this is the double commutator above. The jump in the first derivative comes from \([q_{p_s},[H,q_p]]=\delta_{p,-p_s}\). Coinciding times can be obtained by continuity or time smearing. Ground-state moments of each fixed order are bounded uniformly in time. Inversion on the whole time axis therefore uses the kernel \(e^{-\omega_p|t|}/(2\omega_p)\).

For spatial wavepackets with normalized Fourier coefficients \(f_p\), translation invariance makes different \(F_p\psi\) orthogonal; hence \(\|F(f)\psi\|\le C\sqrt a\,\|f\|_2\). A smeared linear field has \(L^r(\mu)\) norm at most \(C_{r,m}\|f\|_2\) for any fixed \(r\), by the strongly log-concave Gaussian concentration bound applied to its real and imaginary parts. Hölder on the stationary path measure thus bounds the force insertion paired against \(j-1\) fields, using \(L^2\) for the force and \(L^{2(j-1)}\) for each other field. After time integration the error is at most \(C_{j,m}\sqrt a\prod_s\|f_s\|_2\), since the time kernel has multiplier norm at most \(e^{-m|t|}/(2m)\). Induction yields Wick's recursion with this order of error for every fixed moment. The free comparator uses the actual \(\omega_p\) at that cutoff.

The covariance of this comparator converges for spatial Schwartz probes and fixed or smeared Euclidean times. For a joint thermodynamic limit one can first use smooth compact momentum support, approximate the continuum integral by periodized box wavepackets, and then control their \(L^2\) tails by \(1/(2m)\). The limiting canonical field consequently has *all* Schwinger functions of the massive Gaussian scalar. Its connected functions above order two vanish and its reconstructed scattering operator on the scalar Fock space is the identity. This takes the continuum limit at fixed test functions before the scattering limit. It does not estimate cutoff scattering amplitudes uniformly at arbitrarily late times or identify other fields in the microscopic Hilbert space.
