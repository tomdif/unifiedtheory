# A local quantum detector can generate the signed trace force

A new momentum coupling makes the Einstein trace term act on the shared metric register. A gapped two-level system suffices at each site. The coupling is an addition to the microscopic model. At a fixed regulator, all local lapse generators converge on one common, approximately invariant quantum subspace. The detector's unrestricted ground still favors a different trace momentum from an empty, flat Einstein slice. Consequently producing the right generator and selecting its physical zero are distinct dynamical requirements.

## What the occupied band already determines

Let \(a>0\) be the measured spatial curvature coefficient, \(V=\sqrt{\det q}\), \(P=q_{ij}\pi^{ij}\) the dilation momentum density and \(w=P/V\). In a cell use its proper volume and integrated momentum for \(V,P\). At the calibrated tensor speed, the leading kinetic density extracted from the filled vacuum is \(a V[2\operatorname{tr}(H^2)+(\operatorname{tr}H)^2]/(8N)\), with \(H=q^{-1}\dot q\) in zero shift. Its Legendre transform is
\[
 N\left[\frac{\pi_{\rm TF}:\pi_{\rm TF}}{aV}
                   +b\,\frac{P^2}{V}\right],\qquad b=\frac{2}{15a}.
\]
Here the contractions use the measured spatial metric. The independently induced spatial term tends to \(-aNVR\) in the short-range limit after the volume subtraction. The purely local two-derivative action at general lapse also assumes a spatially covariant extension, a shift implementing spatial relabelings, and suppression of any other lapse-gradient terms. A homogeneous measurement alone does not prove those assumptions. [Native shear spectrum and calibration](BAND_VACUUM_DYNAMICAL_TESTS.md) · [Spatial measurement and limits](VOLUME_SCREEN_INDUCED_CURVATURE.md)

If those assumptions hold and one varies the local lapse, the positive kinetic form already has an important gravitational sector. Relative to the Einstein constraint its only difference is \(V F(w)\), with \(F=3w^2/(10a)\). For any smooth such correction the additional contribution to the canonical bracket of two normal generators is
\[
 2a\int V(N\nabla M-M\nabla N)\cdot\nabla F'(w).
\]
It follows from contracting the variation of \(-a\int NVR\) with \(MF'(w)q_{ij}\); terms without lapse derivatives cancel. On the constraint surface, consistency gives \(\mathrm{div}(N^2\nabla F'(w))=0\). On a complete asymptotically flat slice with \(w\to0\), \(N>0\), and vanishing boundary flux in integration by parts, this gives \(w=0\). Preserving that condition gives the Einstein maximal lapse equation \(\Delta_q N=N K_{ij}K^{ij}\) in vacuum. Both the constraint and its first derivatives then coincide with Einstein's. On such a regular foliation the nonlinear classical vacuum waves can be the same as in GR. This is the known maximal-slicing equivalence of the local \(\lambda R\) model, here at the value \(\lambda=-1/2\) measured by the band. The lapse is fixed by a second-class condition in this formulation. [Bellorín and Restuccia](https://arxiv.org/abs/1004.0055) · [Pires on the limits of the equivalence](https://arxiv.org/abs/1809.03436)

This equivalence does not cover the previously tested compact wave. With zero cosmological constant the positive constraint requires \(R\ge0\) pointwise. The helical torus has \(R=-2(k/B)^2\sinh^2 r<0\) when its amplitude \(r\) is nonzero. No real choice of its momentum solves that constraint. This gives a direct reason to seek a genuine signed trace force. [Exact compact wave geometry](INTRINSIC_TORUS_WAVE_CLOCK.md)

## An orbital transition coupled to the volume momentum

The operator \(P\) is a geometric observable: it generates a local uniform rescaling \(q_{ij}\mapsto e^s q_{ij}\). In a log-volume register \(y=\log V\), \(P=3p_y/2\). A Hermitian nearest-neighbor difference of translations provides a finite matrix realization of \(p_y\). This is a coupling to a generator of motion on the same geometry register that carries the wave.

Add the site Hamiltonian
\[
 h_i[N_i]=N_i\left(\Delta V_i\,|1\rangle\langle1|
              +\sqrt{G\Delta}\,P_i\,\sigma_y\right).
\]
The orbital phase in the off-diagonal element is arbitrary. Using \(\sigma_y\) with an imaginary momentum difference allows a real hopping matrix. \(G>0\) is the response coefficient, and \(\Delta>0\) is the excitation energy per unit proper volume. Lapse multiplying the microscopic site generator is linear. At fixed classical geometry and momentum the lower level has energy
\[
 N_i V_i\frac{\Delta}{2}\left(1-\sqrt{1+4G w_i^2/\Delta}\right).
\]
The local physical Hamiltonian thus acquires \(-NGP^2/V\) in the large-gap limit, with a positive quartic correction \(NVG^2w^4/\Delta\). The dispersion generates a force and velocity by Hamilton's equations, including when the two-level system has been traced out. The positive-inertia theorem for external configuration sources does not apply to this direct coupling to canonical momentum.

One operational choice of gain asks that a rank-one extrinsic velocity of a spatially flat slice of flat spacetime have zero local vacuum kinetic constraint. After elimination the quadratic momentum form is proportional to \(\pi:\pi-\beta P^2\), where \(\beta=1/5+aG\). Inverting gives the velocity form \(\operatorname{tr}(H^2)-[\beta/(3\beta-1)](\operatorname{tr}H)^2\). For nonzero rank-one \(H\) the requirement therefore gives \(\beta=1/2\), or \(G=3/(10a)\), on the nonsingular branch. The surviving trace coefficient is \(b-G=-1/(6a)\). This is a flat-spacetime calibration; the original filled band alone supplied neither the new hopping nor its gain.

## One quantum subspace for all local clock rates

The preceding eigenvalue computation treated \(P,V\) as classical. There is also an operator result when \([P,V]\ne0\). Fix a finite mesh and bounded local geometry registers with \(V_i\ge v_{\min}I>0\). Adopt the symmetric positive ordering \(P_i V_i^{-1}P_i\) for the original local trace energy. Include it in the local block along with the new orbital. For a single site the Schur complement at bounded spectral parameter \(E\) contains
\[
 -G\Delta\,P(\Delta V+bP V^{-1}P-E)^{-1}P
       =-G P V^{-1}P+O(\Delta^{-1}).
\]
All constants in this section can depend on the fixed regulator. The two clusters of the block remain separated. Its low subspace is the graph of a map \(X=-\sqrt{G/\Delta}\,V^{-1}P+O(\Delta^{-3/2})\), up to the phase convention for the excited orbital. This follows by solving the high block row for bounded energy, or iterating the graph invariance equation. The polar-normalized graph isometry differs from bare ground inclusion by \(O(\Delta^{-1/2})\). In that identification the low block is \((b-G)PV^{-1}P+O(\Delta^{-1})\).

A positive scalar site rate multiplies the whole block and leaves this subspace unchanged. Take the tensor product \(W\) of these site isometries. Include any fixed bounded intersite curvature and shape operators acting initially as the identity on the new orbitals. For any bounded lapse profile, their action takes \(W\) out of its range by at most \(O(\Delta^{-1/2})\); this follows directly by comparing \(W\) to the bare isometry. Their compressed values differ from their original ones by \(O(\Delta^{-1})\), since the single-excitation components are orthogonal to the bare sector. The local high-energy blocks themselves preserve the dressed subspace exactly. This gives simultaneous operator-norm convergence of every dressed lapse generator to its signed target and convergence of its outgoing norm to zero. The compressed commutator converges in matrix elements too, by writing it as the difference of products of the two maps \(H[N]W,H[M]W\). It tests common dynamics beyond separate eigenvalue fits. The ADM continuum algebra would additionally require convergence of the original spatial regulators. The argument is not uniform as the number of sites, the momentum cutoff, or \(1/v_{\min}\) grows.

A two-site check uses noncommuting volume and momentum matrices, two independent positive lapse profiles, and a noncommuting intersite restoring force. Raising the gap from 200 to 200,000 reduced the discrepancy in the compressed generator from 1.27 to 0.00149 and that in the commutator from 0.812 to 0.00103 in the test's units. The outgoing norm fell from 0.385 to 0.0143. [Independent finite matrices and wave evolution](scripts/tensor_local_momentum_clock.py)

## An actual wave on the zero branch and a lower-energy state

Keep the leading spatial curvature and shape inertia and retain the detector's finite-gap dispersion. Write its total trace energy per volume as \(E(w)=b w^2+\Delta[1-\sqrt{1+4G w^2/\Delta}]/2\). If the other constraint terms cost \(VU\) with \(U>0\), there is a real zero-energy branch for \(U<25\Delta/144\) at the calibrated gains. Indeed the minimum is
\[
 E_{\min}=-\Delta\frac{(G-b)^2}{4Gb}=-\frac{25}{144}\Delta,
 \qquad w_*^2=\frac{\Delta}{4G}\left[(G/b)^2-1\right].
\]
The branch continuously connected to Einstein gravity has \(w^2\to 6aU\). At flat zero load \(w=0\) solves the constraint but lies above the minimum of the unrestricted classical dispersion. This minimum is a statement about the commuting momentum symbol at fixed volume. Reaching it in the quantum check would require a growing momentum cutoff. The improved orbital ground at each fixed momentum is real physical energy; its selection by cooling does not impose zero total gravitational energy.

For a compact helical wave use \(\ell=\log V\), \(x=\log A-2\ell/3\), \(q_{zz}=B^2=e^{2\ell/3-2x}\), and shape amplitude \(r\). The transverse axes rotate through spatial angle \(kz\). In proper time, the measured Hamiltonian on a unit coordinate cell is
\[
 \frac{p_x^2/6+p_r^2/2}{a e^\ell}+e^\ell E\left(\frac{3p_\ell}{2e^\ell}\right)
 +2a e^\ell k^2 B^{-2}\sinh^2r .
\]
We initialized its smaller zero-energy root with expanding volume and evolved Hamilton's equations. Einstein evolution equations were not used to advance the wave. An independent curvature check used the three principal expansion rates \(K_i\) from the resulting metric: its time-time Ricci component is \(-\sum(\dot K_i+K_i^2)\), and its spatial principal components are \({}^{(3)}R^i{}_i+\dot K_i+\dot\ell K_i\). The other components vanish by the form of this metric. At gaps 30, 300 and 3,000 the peak Ricci component over one proper-time unit was 0.02093, 0.002111 and 0.0002113 respectively. The infinite-gap response gave \(2.0\times10^{-14}\), with the tensor amplitude evolving from 0.320 to −0.01245. The sign of \(r\) follows a continuous marked polarization through zero. This calculation takes the short spatial range limit first and probes one exact symmetry sector. [Executable evolution and curvature check](scripts/tensor_local_momentum_clock.py)

At finite gap the excess over the Einstein trace energy is \(V F_\Delta(w)\) with \(F_\Delta=\Delta[\sqrt{1+4G w^2/\Delta}-1]^2/4\). The lapse-bracket formula above shows that the finite-gap theory with the local curvature term selects constant \(w\) under the same elliptic assumptions, since \(F'_\Delta\) is strictly increasing. The effective foliation restriction can survive at each finite gap even as the discrepancy in the normalized generators goes to zero. Linearizing about \(w=0\) misses this restriction because \(F''_\Delta(0)=0\).

One less local variant uses a single real displacement shared by all sites. Minimizing its cost \(\sum_i N_i[\Delta V_i s^2-2\sqrt{G\Delta}P_i s]\) adds \(-G(\sum_i N_iP_i)^2/\sum_i N_iV_i\). Relative to the fully local correction the exact difference is the nonnegative weighted variance \(G\sum_i N_iV_i(w_i-\bar w_N)^2\). On any constant-mean-curvature Einstein history, where \(w\) is spatially constant, the difference and all its first variations vanish. This suffices for those classical histories on the chosen zero branch, though it gives different generators off that branch. Neither realization yet selects the joint zero branch of all local clocks as the microscopic physical vacuum.

In the helical sector a separate local transition along the area register can select exact zero-energy wave histories with the measured limiting dispersion. Its construction exhibits precisely which clock rule must still be supplied. [Stationary area-clock ground](HELICAL_AREA_CLOCK_GROUND.md)
