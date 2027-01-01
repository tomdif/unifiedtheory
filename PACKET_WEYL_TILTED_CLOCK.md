# Measuring a time-slice normal with a Weyl lattice

Spin-resolved fermion addition and removal on a tilted slice determine its future normal. Two local advances along that measured normal produce a tangential displacement depending on the induced spatial metric. A separate calculation with the hopping Hamiltonian measures the same inverse spatial metric in the principal part of a matter commutator, including on an inhomogeneous frame. Both measurements refer to specified clock operations. Whether a quantum coframe undergoes the same displacement is an additional dynamical question.

## The measurement

Use a two-component, number-conserving lattice fermion with Bloch Hamiltonian \(D_a(p)=\sigma\cdot E\sin(p)/a\), \(p\in[-\pi,\pi]^3\), with constant nonsingular real \(E\). Write \(A^i=\sigma\cdot E_{\cdot i}\) and \(q^{ij}=(E^tE)_{ij}\). The dispersion and the conserved hopping currents determine these coefficients independently. Fill the negative band. For a test spinor \(f\) and times \(t=T(x)\) at the lattice sites, coherently sum the fields \(\psi_x(T(x))\) with the envelope \(f(x)\). Measure the sum of the squared amplitudes for adding and removing the packet. By the canonical anticommutation relations (CAR), the resulting quadratic form is the anticommutator of this smeared field and its adjoint. The sum is state independent. Separating its two contributions retains information about the occupied states.

The detector uses coherence between different sites. At a single site its anticommutator is always the identity in lattice normalization, since both fields are evaluated at precisely the same time. The order of measurements is to hold the physical packet fixed, refine the lattice, then localize the packet around the desired point.

## Affine slices

Let \(T(x)=b\cdot x\) on the infinite lattice and fix nonzero physical graph momentum \(k\) in the central valley. Put \(\omega(p)=|E\sin p|\). The two Bloch phases on the tilted graph select
\[
 p_\tau=ak+\tau b\,\omega(p_\tau),\qquad
 C_a(k)=\sum_{\tau=\pm1}
 \frac{P_\tau(p_\tau)}{1-\tau b\cdot\nabla\omega(p_\tau)} .
\]
Here \(P_\tau=(I+\tau\,\sigma\cdot E\sin(p)/\omega)/2\). The bound \(\|E\||b|<1\) makes each branch a contraction on the covering space and gives a positive denominator. Translates by reciprocal periods give the same root on the torus of momenta. Each summand has rank one. The sum has a limit independent of the direction of \(k\).

Indeed set \(B=I-A^ib_i\). In the continuum limit the spinors \(u_\tau\), normalized in the laboratory norm, solve \((A^ik_i)u_\tau=\epsilon_\tau B u_\tau\) with signed laboratory energies \(\epsilon_\tau\). The Jacobian is \(u_\tau^\dagger B u_\tau\) because the energy gradient is the current of that spinor. The two vectors \(B^{1/2}u_\tau/\sqrt{u_\tau^\dagger B u_\tau}\) are orthonormal eigenvectors of a Hermitian matrix. Their completeness gives
\[
                  C(k)=B^{-1}.
\]
At fixed \(k\ne0\) the sine dispersion and the projectors have errors of order \(a^2|k|^2\) under a fixed strict speed margin. This derives the normalizing matrix from the spectral weights without prescribing a Lorentz boost of the state.

## Smooth slices and the role of high-energy modes

For a smooth, globally spacelike Cauchy graph and a smooth compactly supported detector, first impose \(\sup_x\|E\||\nabla T(x)|\le1-\epsilon\). After Poisson summation the spatial amplitudes have phases \(((p+2\pi m)\cdot x-\tau\omega(p)T(x))/a\). Since \(\omega(p)\le\|E\||p+2\pi m|\), each phase gradient before division by \(a\) is bounded below by \(\epsilon|p+2\pi m|\). Repeated integration by parts gives \(C_j(1+|p+2\pi m|/a)^{-j}\) per reciprocal image. All higher derivatives of the oscillatory part are controlled by a constant times \(|p+2\pi m|\) on the detector support. The sum of the bounds, with \(p=ak\) in the first zone and \(j\) chosen sufficiently large, provides an integrable majorant for the squared amplitude. Dominated convergence gives the continuum graph CAR.

Weyl current conservation supplies the graph flux norm \(\int\psi^\dagger B(x)\psi\,d^3x\), \(B(x)=I-A^i\partial_iT(x)\). Completeness of Cauchy evolution from the laboratory slice onto graph data gives the kernel \(B(x)^{-1}\delta(x-y)\) in unweighted graph coordinates. The same result follows for constant invertible \(E\) by a linear spatial change of variables from the free Weyl equation. Current conservation alone gives the isometry; completeness supplies the inverse. [Dirac Cauchy-surface evolution](https://arxiv.org/abs/1404.1401)

A skew triad illustrates why a lattice speed margin matters. With columns \(8e_x,\,4(-e_x+0.1e_y),\,e_z\) choose \(p_*=(\pi/3,2\pi/3,0)\) and \(b=p_*/\omega(p_*)\). Then \(|Eb|=0.24064\), but \(p_*-b\omega(p_*)=0\) at a nonzero lattice energy. Its nonzero Jacobian gives positive spectral weight near zero graph momentum.

A physical detector of short temporal duration can handle every uniformly continuum-spacelike smooth graph in this model. Coherently average each field over earlier times, with a positive normalized pulse given by the sum of four independent uniform delays in \([0,d/4]\). The modulus of the Fourier response is \(|\operatorname{sinc}(d\nu/8)|^4\), where \(\operatorname{sinc}(u)=\sin(u)/u\). Use \(d=\sqrt{a\ell_0}\) in fixed velocity-one units with reference length \(\ell_0>0\). The physical duration vanishes. On \(\omega\ge c>0\) the total CAR weight from the whole zone is at most \(O(a^{-3}(a/d)^8)=O(a)\). On small-energy neighborhoods of the other valleys the spatial phase is nonstationary because \(|p|\) is bounded away from zero. At the central valley the genuine spacelikeness margin \(|E\nabla T|<1\) gives the required gradient bound using \(\omega(p)=|Ep|+O(|p|^3)\) and invertibility of \(E\). The resulting continuum weight at every fixed physical frequency tends to one. This argument concerns linear readout of fields. Fluctuations of an energy-density generator need their own estimate. [Skew-frame example and two detector windows](scripts/tensor_tilted_clock_alias.py)

## Two clock advances and a measurable displacement

In laboratory coordinates spin-resolved scalar and current channels give the future normal
\[
 n^\mu=\frac{(\operatorname{tr} C,\operatorname{tr}(A^i C))}
                    {2\sqrt{\det C}}
      =\frac{(1,q^{ij}\partial_jT)}
                    {\sqrt{1-q^{ij}\partial_iT\,\partial_jT}} .
\]
An overall positive factor from a change in packet-density normalization drops out. Use the laboratory cone with line element \(-dt^2+q_{ij}dx^i dx^j\) reconstructed from the dispersion. Let \(X^\mu(\xi)\) describe a labeled spacelike embedding, \(e_i=\partial_iX\), \(h_{ij}=e_i\cdot e_j\). Define a control operation \(\delta_N X=Nn\), holding the lapse as a function of the material label. Differentiating \(n\cdot n=-1\) and \(e_i\cdot n=0\) gives \(\delta_N n=h^{ij}\partial_iN\, e_j\). Therefore
\[
  (\delta_N\delta_M-\delta_M\delta_N)X
       =h^{ij}(M\partial_iN-N\partial_iM)e_j .
\]
An observer can detect this shift by following the material labels or a wavepacket. As an unlabeled subset of spacetime the surface is unchanged by the tangential displacement. For example, pulling back solutions as half-densities using \(\sqrt{|\det\partial_\xi X^\mathrm{space}|}\,B^{1/2}\psi(T,x)\) in the laboratory spin frame gives \(v^i\partial_i+\partial_iv^i/2\) under an infinitesimal label change \(v\). The assignment of a normal advance is a prescribed operation on a background. [Numerical tilted-slice, cross-site CAR and commutator tests](scripts/tensor_weyl_tilted_clock.py)

For an isotropic frame and positive axial physical momentum \(k\) parallel to the tilt, the approach to a null slice is nonuniform in lattice spacing. Put \(x=ak\), \(b=1-\lambda x^{2/3}\) for fixed \(\lambda\ge0\). The right-moving root satisfies \(p-b\sin p=x\), hence \(p/x^{1/3}\to u\) with \(\lambda u+u^3/6=1\). Its measured weight obeys \(x^{2/3} C_+\to(\lambda+u^2/2)^{-1}\). The other weight tends to \(1/2\). At \(b=1\) the time component inferred by the same finite-spacing current readout grows as \((6ak)^{-1/3}\). Resolving the continuum weight \(1/(1-b)\) with small relative error requires \(1-b\gg(ak)^{2/3}\) near the characteristic. This is an axial single-packet diagnostic. The null gravitational focusing observable in the linked project involves different fields and an integrated exponential. [Axial crossover test](scripts/tensor_weyl_tilted_clock.py) · [Focusing model and its operator domain](NULL_CLOCK_COHERENT_DOMAIN.md)

## Independent operator test in an inhomogeneous frame

Let \(e^i(x)\) be three smooth real columns, \(A^i=\sigma\cdot e^i\), \(q^{ij}=e^i\cdot e^j\), and \(H=-i(A^i\partial_i+\partial_iA^i/2)\). This symmetric hopping is the continuum limit of the Hermitian average of a centered difference and its multiplication coefficient. Lapse differentiation of the measured finite-lattice polar transport at a flat clock profile gives \(H_N=\{N,H\}/2\). Use the same flat coordinates and fixed spin basis throughout the following equal-slice commutator. Let \(\alpha_j=N\partial_jM-M\partial_jN\) and \(v^i=q^{ij}\alpha_j\). Then on smooth spinors
\[
 [H_N,H_M]=-\left(v^i\partial_i+\tfrac12\partial_i v^i\right)I
 -\tfrac i2\sigma\cdot\left[
 (e^i\partial_i N)\times(e^j\partial_j M)
 +\alpha_j\,e^i\times\partial_i e^j\right].
\]
To verify this, use \([H,N]=-iA^i\partial_iN\), which is multiplication, and expand the commutator as
\[
 \tfrac12(N[H^2,M]-M[H^2,N])+\tfrac14[[H,N],[H,M]].
\]
The coefficient of \(-\partial_j\) in \(H^2\) is \(\partial_i q^{ij} I+i\sigma\cdot(e^i\times\partial_i e^j)\). Its principal part is \(-q^{ij}\partial_i\partial_j I\), and its multiplication part drops out. This proves the formula and identifies a local spin rotation seen by polarized probes. For any scalar position marker \(f\), the second commutator \([[H_N,H_M],f]=-v^i\partial_i f\,I\) removes the rotation exactly. With \(N=1\), \([H,H_M]=[H^2,M]/2\) holds even on the original finite lattice.

The numerical test applies actual finite differences twice on a nonuniform skew frame and compares the resulting spinor with this independently differentiated expression. In this test there are no time-slice normal operations. It therefore measures the metric coefficient independently of the embedding argument. The result extends sector by sector to commuting, time-independent frame registers; the multiplication operator for such a register commutes with every matter lapse. An autonomous gravitational constraint must also move the frame. [Variable-frame hopping test](scripts/tensor_weyl_frame_bracket.py)

## Vacuum and gravitational dynamics

The finite one-particle detector has an exact polar normalization \(U_T=(W_TW_T^\dagger)^{-1/2}W_T\) wherever the graph sampling matrix \(W_T\) is invertible. The nonconstant lapse \(H_N\) measured this way creates particle–hole pairs on the fixed filled vacuum. In one central Weyl cone its squared norm per nonzero lapse Fourier coefficient grows as \(V|N_k|^2|k|^4\Lambda/(240\pi^2)\) with a physical momentum cutoff \(\Lambda\), \(a\Lambda\to0\). Thus a shift measured on individual particles is compatible with a divergent filled-vacuum derivative. A full microscopic argument would need a dynamical rule for the geometric states and clock, the corresponding continuum vacuum, and a measurement showing the same local advances displace the geometry with the coupling measured by matter. [Finite polar transport and occupied-band calculation](PACKET_TEMPORAL_ENERGY_GAUSS.md) · [Rest-energy and shear exchange](PHYSICAL_MATTER_EXCHANGE.md)

There is an exact continuum occupied-band prescription on any of the spacelike graphs above when the laboratory Hamiltonian is stationary. For smooth time-independent \(A^i(x)\) and Hermitian potential, assume self-adjoint laboratory evolution and a well-posed, surjective flux-preserving Cauchy map onto the graph. The spinor in flat graph measure is \(\chi=B^{1/2}\psi(T(x),x)\). Uniformly translating every clock in laboratory time gives the generator
\[
                       L_T=B^{-1/2} H B^{-1/2}.
\]
Indeed \(H\) acting on the field evaluated at \(t=T(x)\) adds \(-iA^i\partial_iT\,\partial_t\psi\) to its fixed-time action \(i\partial_t\psi\). Thus \(H\psi(T(x),x)=B\,i\partial_t\psi(T(x),x)\), proving the intertwining on smooth data and then on the transported generator domain. The occupied graph covariance in canonical graph measure is \(\mathbf1_{(-\infty,0)}(L_T)\) when laboratory negative energies were filled and zero modes left empty. This identifies the transported polarization from an actual clock operation. It uses a stationary laboratory time and says nothing about the state chosen by a changing quantum geometry.

On the spin parent the scalar constraint row produces exactly the tensor \(k_i k_j-\delta_{ij}|k|^2\) needed for the flat gravitational lapse Hessian. Its coupling to nonuniform time can be varied continuously while preserving positivity of each assigned local energy and the entire uniform Hamiltonian. A signed coframe insertion distinguishes these Hamiltonian densities even on the 784-state carrier. This supplies an independently checkable obstacle to fixing gravitational normal evolution from the uniform vacuum alone. [Construction and finite-spin measurements](PACKET_LAPSE_IMPROVEMENT.md)

Stationarity is also experimentally distinguishable within the matter model. Apply a prescribed spatially uniform frame pulse \(E(t)=I+\epsilon f(t)S\) with real symmetric \(S\) and smooth compactly supported \(f\), then return the geometry to its initial flat value. With \(\hbar=c=1\), at second order the final added particle density per Weyl cone is \(\epsilon^2\operatorname{tr}(S_{\mathrm{TF}}^2)\int |f''(t)|^2dt/(320\pi)\) in the fixed-pulse continuum limit. A flat final energy operator by itself cannot distinguish this history from an unperturbed one. The native coframe stencil also has a finite-spacing trace response which vanishes in the continuum at this order. [Pulse calculation and native-stencil test](WEYL_RETARDED_METRIC_RESPONSE.md)
