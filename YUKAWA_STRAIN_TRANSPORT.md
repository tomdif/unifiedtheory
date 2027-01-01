# Local velocity couplings with a finite graviton-polarization inertia

The divergent inertia of a transverse, traceless metric source can be removed in the actual free scalar, Proca, and filled-band matter model by adding microscopic velocity couplings. The static vacuum energy and its Einstein stiffness stay intact. The physical spatial range required for one construction tends to zero as the carrier masses grow. A second construction with a pinned massive auxiliary field leaves an explicitly computable finite inertia. The result also exhibits an independent kinetic parameter which all the stationary experiments leave undetermined.

## A velocity interaction and its measurable response

Consider one prescribed real amplitude \(\sigma\) of the plus-polarized physical spatial wave with profile \(\sqrt2\cos(kz)\). Write \(H_0=H(0)\), \(V=\partial_\sigma H(0)\). A Hermitian interaction \(+\dot\sigma G\) changes the effective vacuum transition force to \(V-i[H_0,G]\). Indeed the change of state frame by \(e^{-i\sigma G}\) removes the velocity term and conjugates the static family. The static eigenvalues agree exactly, and the positive spectral expression for adiabatic inertia then uses the new force. For a dynamical coordinate the same coupling is obtained by the positive kinetic square \((P_\sigma+G)^2/(2I_b)\) with \(I_b>0\), using the conventional Lagrangian transform. This statement concerns linear response around the reference geometry. An arbitrary bare \(I_b\), interactions of several metric modes, and the quantum state of the geometry are separate inputs. [Stationary TT response and normalization](STATIONARY_TT_WAVE_TEST.md) · [Transitionless driving](https://doi.org/10.1088/1751-8113/42/36/365303)

## A finite spatial stencil for all stationary carriers

For the negative-frequency proxies use the static first-neighbor chiral hopping with \(\pm\omega\) and auxiliary zero levels. Replace its positive high-frequency spectator penalties by a uniform chemical potential term \(\mu_c(\hat{\mathcal N}-r_0)\), where \(r_0\) is the number of negative active orbitals and \(\hat{\mathcal N}\) is the conserved fermion number. Take \(0<\mu_c<m\inf N\) on the compact static background family, for example \(\mu_c=m/2\) near flat space. The inactive levels have energy \(+\mu_c\). The filled energy including the specified constant is still exactly \(-\sum\omega\). The charge gap at the reference is at least \(m/2\), and the occupied-to-empty excitation always costs the energy of at least one physical hole. On a stationary neighborhood with shift use a chemical potential below the active gap on that neighborhood. [Physical frequencies and finite-range factors](STATIC_PROCA_CLOCK_PORTS.md)

At the flat reference all neutral energy differences coupled by a quadratic force have magnitude \(\le W=C(m+a^{-1})\) for sufficiently large fixed \(C\). For the real bosons the differences are sums and differences of oscillator frequencies. For the scalar and Proca proxies this bound follows directly from their first-order hopping (the second-derivative block vanishes by \(d_1d_0=0\)). This bound applies to the action of \({\rm ad}_{H_0}\) on quadratic operators even when the full boson many-body Hamiltonian has unbounded spectrum.

Choose an odd integer \(n\ge W/\Lambda_0\) within two of \(W/\Lambda_0\), a fixed integer \(b\ge2\), and the even polynomial
\[
 w(z)=\left[\frac{\sin(n\arcsin(z/W))}{n z/W}\right]^{2b},\qquad
 G=-i\,\frac{1-w({\rm ad}_{H_0})}{{\rm ad}_{H_0}}\,V .
\]
Use \(w(0)=1\). The displayed quotient is an odd polynomial since \(\sin(n\arcsin x)/x\) is even polynomial for odd \(n\). Thus \(G\) is a sum of at most \(2b(n-1)-1\) nested local commutators in its highest term, and is Hermitian. Applying it to each component of a smeared force gives a local port per site. For quadratic free fields a commutator of two quadratic forms preserves quadratic degree, up to constants. Its range grows by at most the hopping range per commutator. The residual physical force is **exactly** \(w({\rm ad}_{H_0})V\), with
\[
 |w(z)|\le\min(1,(\Lambda_0/|z|)^{2b}),\qquad |z|\le W.
\]

Here is a uniform ultraviolet estimate for these actual carriers. Fix \(k\) and take \(m\) larger than \(2|k|\). Write \(E=(m^2+|\widehat p|^2)^{1/2}\), where \(|\widehat p|^2=4\sum_j\sin^2(ap_j/2)/a^2\). Momenta before and after transfer have comparable energies. At flat space every pair or particle–hole transition from the vacuum has gap \(\ge cE\). The matrix element of the unmodified proxy force is \(\le C E\), since differentiating each of its first difference and mass blocks gives that bound, with a fixed number of components per mode. For a real Proca carrier a sufficient bound is \(C E^3/m^2\). Its flat momentum stiffness is \(K=I+ss^\dagger/m^2\), where \(s\) is the forward-difference covector. Its coordinate field has vacuum matrix elements \(O(\sqrt{E}/m)\) and its momentum field has \(O(\sqrt{E})\). Along a traceless volume-preserving shear the derivative of \(K\) is bounded (the \(d_0 NG_0^{-1}d_0^\dagger\) term is unchanged) and that of its coordinate stiffness is \(O(E^2)\). Combining the two quadratic vertices proves the bound. The ordinary scalar is covered by the same estimate. Constants are uniform in \(a\) for a fixed smooth Fourier profile and \(ma\le1\).

Therefore the sum of corrected inertias per unit volume at one mass is bounded by
\[
 \frac{C\Lambda_0^{4b}}{m^4}
 \int_{\rm BZ} \big(m^2+|\widehat p|^2\big)^{(3-4b)/2}\,d^3p
 \ \le\ C' m^2(\Lambda_0/m)^{4b}.
\]
The second inequality follows from \(|\widehat p|\ge2|p|/\pi\) in the centered zone. The same shell estimate applies on a fixed torus as \(m\) grows. It includes active-to-inactive transitions, all polarizations, and all ordinary bosons in the finite fixed multiplicities. With \(\Lambda_0=\sqrt{m\mu_0}\) for a fixed positive energy \(\mu_0\), the matter inertia tends to zero as \(O(\mu_0^{2b}m^{2-2b})\). The required physical support is \(O(1/\sqrt{m\mu_0})\) for \(ma\le1\), although the number of sites grows when the mesh is refined at fixed mass. There is no uniform bound here on the norms of individual control couplings. Realizing the velocity term is an added microscopic operation.

## A tunable finite inertia with one local dynamical auxiliary

For any ordinary real scalar instead use \(K=m^2-\Delta\) at the reference, coordinate-stiffness derivative \(V_K\), and the generator given by the Hermitian ordering of \(\Pi^T A\phi\),
\[
 A=-\tfrac14 V_K(K+r)^{-1},\qquad r\ge0 .
\]
For a mass-normalized oscillator system a force in the coordinate stiffness has an inertia summand \(|(V_K)_{ij}|^2/[4\omega_i\omega_j(\omega_i+\omega_j)^3]\) summed over all ordered modes. With the velocity interaction its pair numerator becomes
\[
 (V_K)_{ij}+(\omega_i+\omega_j)(\omega_i A_{ij}+\omega_j A_{ji}).
\]
This can be checked by commuting the quadratic Hamiltonians or by creating two normalized oscillator quanta. In particular the real multiplier of the original force on an allowed transition is
\[
 R(u,v)=1-\tfrac14(u+v)\left(\frac{u}{v^2+r}+\frac{v}{u^2+r}\right),\qquad
 u=\omega_{p+k/2},\quad v=\omega_{p-k/2}.
\]
For \(r=0\) this cancels the homogeneous force at every momentum. More generally
\[
 R=\frac{-(u-v)^2(u^2+3uv+v^2)+r[4uv+3(u-v)^2]+4r^2}
          {4(u^2+r)(v^2+r)}.
\]
For \(r\le m^2,\ m\ge2|k|\) this is bounded by \(C(r+k^2)/(m^2+|\widehat p|^2)\). The cancellation of the first power of \(k\) is essential. It holds even though \(A\) has the inverse only on one side. The bound uses the uniform Lipschitz property of the lattice dispersion and proves integrable ultraviolet decay for the corrected scalar response.

For the homogeneous limit normalized by \(\operatorname{tr}S^2=2\), angular integration gives
\[
 I_{\rm scalar}(0)=\frac1{60\pi^2}\int_0^\infty
 \frac{p^6\,dp}{(m^2+p^2)^{5/2}}\left[\frac r{m^2+p^2+r}\right]^2.
\]
If \(r/m\to\lambda\) as \(m\to\infty\), this tends to \(\lambda^2/(420\pi^2)\), since \(\int_0^\infty u^6(1+u^2)^{-9/2}du=1/7\). Exactly the same limiting value holds at each fixed nonzero \(k\). Rescale \(p=m z\) in the two-quantum integral: the change from nonzero transfer in \(R\) is \(O(k^2/(m^2+p^2))\), and the preceding bound dominates the rescaled integrand. At \(r=0\) the residual response is \(O(k^4/m^2)\).

The inverse in the formula for \(A\) has a local implementation with positive quadratic energy. Introduce an auxiliary coordinate \(X\) per site with
\[
 H_{\rm aux}=\frac{\|P_X\|^2}{2\varepsilon}
       +\frac{L^2}{2}\|(K+r)X-\phi\|^2 .
\]
Use the local velocity coupling \(-\dot\sigma\,{\rm sym}(\Pi^T V_K X)/4\). The pin employs the fixed flat reference \(K\) throughout the infinitesimal response experiment. At each fixed mesh take \(L\to\infty\), then \(\varepsilon\to0\), before refining the spatial regulator. For one mode with \(\kappa=\omega^2+r\), the mass-normalized \((\phi,\sqrt\varepsilon X)\) stiffness is
\[
 \begin{pmatrix}\omega^2&0\\0&0\end{pmatrix}
     +L^2\binom{-1}{\kappa/\sqrt\varepsilon}
            \begin{pmatrix}-1&\kappa/\sqrt\varepsilon\end{pmatrix}.
\]
At large \(L\) its low eigenvector tends to the unit normalization of \((1,\sqrt\varepsilon/\kappa)\), with frequency \(\omega/\sqrt{1+\varepsilon/\kappa^2}\), and the heavy frequency grows linearly with \(L\). Thus on low coordinate and momentum matrices \(X\) supplies \((K+r)^{-1}\phi\) with errors tending to zero as \(\varepsilon\to0\). To check the heavy contribution, first hold \(\varepsilon\) fixed. Heavy–heavy matrix elements of the velocity generator are \(O_\varepsilon(1)\) and their gap diverges, so their inertia vanishes. In a heavy–low pair the potentially nonvanishing term is the heavy physical momentum times the low \(X\); its squared matrix element divided by the pair gap is \(O(\varepsilon)\) because the physical momentum fraction of the heavy eigenvector is \(O(\sqrt\varepsilon/\kappa)\). Terms containing the heavy coordinate instead vanish as \(L\to\infty\). The ordinary stiffness force has no surviving heavy transition correction. These are finite sums in the specified order. Changes to heavy zero-point energies from a bounded physical stiffness perturbation at fixed mesh are \(O_\varepsilon(1/L)\), by the heavy spectral gap; the leading heavy vacuum energy is independent of strain. This supplies actual fast dynamics for the auxiliary, with no instantaneous inverse at the microscopic level. No uniform-in-mesh auxiliary pin scale or finite-amplitude nonlinear completion is proved.

One can apply the polynomial port to all species except a chosen positive scalar, and the auxiliary port to that scalar. The resulting total induced inertia can have any prescribed nonnegative limit through \(\lambda\), with the same stationary stiffness for all these choices. A match obtained by fixing \(\lambda\) from the stiffness is a calibration. Deriving that value requires another physical relation, such as equality of a source dragged by the true translation operator and its stationary description in a moving coordinate system. The calculations here address a TT tangent, not the constraint algebra or propagating nonlinear Einstein gravity.

## A moving-source measurement of the missing relation

In a translation-invariant continuum window, let \(P_z\) generate actual translations of the fields, commute with \(H_0\), and annihilate the vacuum. Translate a weak TT profile at fixed speed \(v\). In its comoving frame the constant Hamiltonian contains \(-vP_z\) and the drive \(-\varepsilon v G[f']\), where \(\varepsilon\) is the profile amplitude. Assume a gapped vacuum of \(H_0-vP_z\) identical to the rest vacuum, and a translationally covariant port linear in the profile velocity at the order measured. The following statement applies to the average of the Hessians at \(v\) and \(-v\), so a frequency-independent contact odd in \(v\) drops out. A separate contact quadratic in velocity would enter the test.

A transition carrying momentum \(q=\pm k\) has shifted gap \(\Delta-u\) and changed force \(V_{n0}-iuG_{n0}\), where \(u=vq\). Directly averaging its static level-repulsion term at opposite velocities gives
\[
 \tfrac12\left[\frac{|V_{n0}-iuG_{n0}|^2}{\Delta-u}
             +\frac{|V_{n0}+iuG_{n0}|^2}{\Delta+u}\right]
 -\frac{|V_{n0}|^2}{\Delta}
 =\frac{u^2|V_{n0}-i\Delta G_{n0}|^2}{\Delta(\Delta^2-u^2)}.
\]
Thus the dragged vacuum stiffness is exactly \(K_{\rm drag}(v)=K(0)-(vk)^2 I((vk)^2)\) below the coupled gap. If unoccupied proxy modes are flat in momentum, \(H_0-vP_z\) can acquire a different true ground at large momentum even at fixed fermion number. In that case this identity describes the prepared rest-vacuum branch in its sector of perturbative transitions of transfer \(\pm k\); a claim about an unrestricted boosted ground needs a separate spectral-stability test. A lattice version must also control momentum wraparound. These qualifications matter when using a stationary preparation to compare experimental clocks.

For the stationary metric with \(\beta=v e_z\) the independently computed limiting Einstein term gives \(K_{\rm shift}(v)=(1-v^2)K(0)\). This compares two physically specified ways of moving a profile. Equality with the dragged result would fix \(I(0)=K(0)/k^2\) without a measurement of a dynamical wave pole. As all neutral thresholds grow, \(I((vk)^2)/I(0)\to1\) for fixed \(k,v\) and finite nonzero \(I(0)\). The present Hamiltonians allow different choices of \(\lambda\); equality of these two implementations has not been derived.

The executable constructs a local seven-commutator port directly in the native scalar and Proca fermion matrices, checks the auxiliary including heavy transitions, and integrates the finite-transfer response. For \(\lambda=0.7,\ k=1,\ m=2000\), the scalar gives \(0.0001181662\) against the limit \(0.0001182080\). The \(r=0\) response at the same parameters is \(2.856\times10^{-12}\). [Reproducible checks](scripts/tensor_yukawa_strain_transport.py)
