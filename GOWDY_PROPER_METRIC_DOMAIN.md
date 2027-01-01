# A domain test for an inverse metric measured on a polarized wave

Consider the smooth dipole \(C_T=\langle(c-\bar c)\cos z\rangle_z\) of the reconstructed longitudinal log metric on a circle of length \(2\pi\). Set \(\hbar=1\), hold the homogeneous metric and matter modes fixed, and use the normalized spatial average. There are two different measurements. To compute the mean of the positive operator \(e^{-2C_T}\) in a vector \(\psi\) requires \(e^{-C_T}\psi\) to be square integrable. To apply the inverse-metric operator itself requires \(e^{-2C_T}\psi\) to be square integrable. These conditions have different outcomes for the wave vacuum produced by the harmonic extension. [Microscopic model](GOWDY_HARMONIC_EXTENSION_VACUUM.md) · [Charge and conventions](GOWDY_DIPOLE_EXPONENTIAL_DOMAIN.md).

## The critical exponent for every neutral state

Let \(h=1/(2T)\) and \(W_h=\exp[i h\langle:\xi^2:\rangle_z/2]\). This shear sends \(\Pi\) to \(\Pi-h\xi\), commutes with rigid translations, and conjugates the geometric dipole at \(h=0\) to \(C_T\). On the two-chirality nonzero-mode Fock space, with translation generator \(P_z\) and reference oscillator vacuum \(\Omega_0\), the exact endpoint statement is
\[
 \ker P_z\ \cap\ \mathrm{Dom}(e^{-sC_T})
 =\mathbb C W_h\Omega_0,\qquad |s|\ge\pi/2 .
\]

Here are the operator details of the proof. On one chiral one-particle space use the basis \(n\ge1\), \(L_0|n\rangle=n|n\rangle\), \(L_+|n\rangle=\sqrt{n(n+1)}|n+1\rangle\), \(L_-=L_+^\dagger\), \(K=(L_+-L_-)/(2i)\), and \(K_x=(L_++L_-)/2\). The dipole mixes only adjacent positive modes in each chirality. Via the real basis and the identification of two-chirality vectors with Hilbert–Schmidt matrices \(X\) between two copies of chiral Fock space, its real group acts by \(X(t)=U(t)XU(t)^\dagger\), \(U(t)=\exp(it\,d\Gamma K)\). Rigid translation acts by conjugation with \(\exp(i\theta\,d\Gamma L_0)\). Undo the shear for the following argument.

Neutrality gives strong commutation of \(X\) with \(d\Gamma L_0\). Translation by \(\pi\) reverses the charge, so the two real exponential norms of a neutral vector coincide. If either exists at the endpoint, \(X(t)\) is holomorphic in Hilbert–Schmidt norm on \(|\operatorname{Im}t|<\pi/2\) with continuous boundary values by spectral calculus. For real \(t\) it commutes with the conjugate compact generator
\[
 B(t)=\cosh(t)d\Gamma L_0\ \pm\ \sinh(t)d\Gamma K_x .
\]
The sign depends on the orientation chosen for the real boost and has no effect on the endpoint. Test the commutator on finite-particle, finite-mode vectors, using \(B(\bar t)\) on the bra. The holomorphic identity continues to \(t=i\pi/2\), where it gives weak commutation of the limiting compact operator \(X_*\) with \(d\Gamma K_x\). These test vectors are a core, by the Jacobi analytic-vector bound on each finite-particle sector. The weak identity and boundedness of \(X_*\) extend to the operator domain and then to the resolvent.

The chiral boost has no normalizable eigenvector except its Fock vacuum. In the one-particle space \(|1\rangle\) is cyclic for the tridiagonal \(K_x\). Its unitary return amplitude is \(\operatorname{sech}^2(t/2)\), as follows by substituting the amplitudes \(\sqrt n[i\tanh(t/2)]^{n-1}\operatorname{sech}^2(t/2)\) in its nearest-neighbor equation. Integrability of the return amplitude implies absolute continuity of its spectral measure. In each positive particle sector, the generator is a sum acting in tensor factors, hence again absolutely continuous by the spectral theorem and Fubini; restriction to the symmetric subspace preserves this property.

Now \(X_*^\dagger X_*\) is positive compact and strongly commutes with that boost. Each nonzero eigenspace is finite dimensional and invariant, so it lies in the vacuum line. Strong commutation also maps the vacuum back into that line. Thus \(X_*\) is a scalar vacuum projector. The continued spectral exponential is injective and fixes this projector, which gives the stated classification including the endpoint. An exponent beyond the endpoint implies the endpoint domain by spectral interpolation and the rotation symmetry. At any finite \(T\) the only surviving vacuum has occupation \(h^2/(4n^2)\) per chirality and mode. Its expected massless canonical excitation energy is \((h^2/2)\sum_{n\ge1}1/n=\infty\).

## A finite form throughout an interval of time

Take the single evolving outgoing Hankel vacuum from the half-space model. After undoing \(W_h\), its pair matrix is \(X=F_T(L_0)\), where
\[
 F_T(z)=\frac{H_0^{(1)}(Tz)-iH_1^{(1)}(Tz)}
               {H_0^{(1)}(Tz)+iH_1^{(1)}(Tz)} .
\]
Indeed its geometric Gaussian width is \(-i\partial_T\log H_0^{(1)}(nT)\). The normalization and Wronskian give \(|F_T(n)|<1\); the large-argument expansion gives \(F_T(n)=O(n^{-1})\). For the boost orientation with positive off-diagonal sign put \(B_s=\cos(s)L_0+i\sin(s)K_x\). Its closed sectorial form for \(|s|<\pi/2\) has real part at least \(\cos s\) on unit vectors. Factoring its inverse as
\[
 B_s^{-1}=L_0^{-1/2}\big(\cos s+i\sin s\,L_0^{-1/2}K_x L_0^{-1/2}\big)^{-1}L_0^{-1/2}
\]
gives \(\|B_s^{-1}\|_{\rm HS}\le\pi/(\sqrt6\cos s)\) by Schatten Hölder, since the inner Jacobi matrix has both off-diagonals equal to \(1/2\).

For an explicit symbol bound take \(w=Tz\), \(\operatorname{Re}w>0\), \(|w|\ge2\), and write \(H_0^{(1)}(w)=C e^{iw}w^{-1/2}v(w)\), with \(v\to1\) along the horizontal ray to infinity. Variation of constants in \(v''+2iv'+v/(4w^2)=0\) gives a Volterra equation on that ray. The free backward kernel \((e^{2it}-1)/(2i)\) and its first derivative have modulus at most one, for real \(t\ge0\). Consequently
\[
 I=\int_0^\infty\frac{dt}{4|w+t|^2}\le\frac{\pi}{8|w|},\qquad
 |v-1|\le e^I-1,\qquad |v'|\le I e^I .
\]
Using \(-i\partial_w\log H_0^{(1)}=1+i/(2w)-iv'/v\) gives a distance less than \(1.12/|w|\) from one. The corresponding Cayley ratio satisfies \(|F_T(z)|\le1/(T|z|)\) throughout this region. This estimate also excludes poles there.

If \(T\cos s>2\), apply the half-plane contraction functional calculus on \(\operatorname{Re}z>d\) for \(2/T<d<\cos s\). It follows from the Cayley transform of the maximal accretive \(B_s-d\) and the contraction von Neumann inequality. Applying it to \(F_T(z)\) and \(z F_T(z)\), then sending \(d\) to \(\cos s\), gives
\[
 \|F_T(B_s)\|\le (T\cos s)^{-1}<1/2,\qquad
 \|B_s F_T(B_s)\|\le 1/T .
\]
In particular the boosted pair kernel is Hilbert–Schmidt and strictly contractive. To identify it with imaginary-time evolution, continue real boost conjugation on each fixed pair sector. On strictly smaller strips a sectorial contour outside the numerical range gives the holomorphic continuation of \(F_T(B)\). For the Hilbert–Schmidt bound factor off \(B^{-1}\); real boosts act unitarily. The continuation on a sector of \(k\) pairs is the symmetric tensor product of \(k\) continued kernels. Testing first on bounded spectral cutoffs identifies it with the spectral exponential. Summing the sector norms using the singular values of the pair kernel yields the Fredholm determinant formula
\[
 \|e^{-s C_T}\Omega_H(T)\|^2=
 \frac{\det(I-X^\dagger X)}{\det(I-F_T(B_s)^\dagger F_T(B_s))}.
\]

Thus the physically normalized dipole has finite mean inverse metric on this one evolving state for every \(T>2/\cos(1)\), about 3.702 in these circle units. This is a sufficient time bound. The operator-domain result above excludes applying the full inverse-metric exponential to the same vector at every finite time. It holds for the exponential of one spatially averaged logarithm. Multiple sharp spatial readings and exponentiating before spatial averaging require separate estimates.

At \(T=8,s=1\), tridiagonal resolvent contour quadratures give pair operator norm 0.0455060 for sections of size 24 and 48, and positive form values 1.0015762 and 1.0015924 respectively. The test cross-checks an independent matrix-function computation, a directly differentiated Gaussian width and the chiral return amplitude. The infinite-dimensional finiteness follows from the bound above. [Reproduce the checks](scripts/tensor_hankel_proper_metric.py).
