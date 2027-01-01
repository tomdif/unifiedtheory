# The quantum force from the profile locks

An extra, filled local fermion register cancels the first quantum force on the six metric coordinates from the three-dimensional screen locks. The coupling uses their actual first derivatives. It compensates the signed trace kinetic energy by measuring the direction in which a volume dilation changes the profile. Simply taking the absolute values of the kinetic signs gives a different measurable force. The result concerns the normal ground at a fixed regulator. [Screen locks and signed kinetic metric](VOLUME_SCREEN_INDUCED_CURVATURE.md)

## The measured dilation

Write \(F\) for all real rows of the onsite potential \(\Delta^2\|F\|^2/2\). They are the oscillator sample current \(L(f\otimes f)\), the scalar \((2\pi)^{3/2}\int f^4-(\int f^2)^3\), and the clock row \(z^2-3\int f^2\). For \(V=r^2>0\) the common zero profiles are \(f=r\psi_q,\ z=\sqrt3r,\ \sqrt{\det q}=r^2\) on the positive branch. The kinetic metric is \(G=2\|df\|^2-2dz^2\). Let \(J\) be the derivative of the rows with respect to the actual displacement and clock coordinates at a site.

The amplitude and coordinate dilation
\[
 f_s(y)=e^{2s} f(e^{2s/3}y),\qquad z_s=e^s z
\]
sends \(r\) to \(e^sr\) and \(q\) to \(e^{4s/3}q\). The quartic-density and clock rows scale by \(e^{6s}\) and \(e^{2s}\). The sample-current rows scale and rotate amongst themselves because simultaneous linear reparametrization of both samples commutes with \(L\). Its tangent \(T=(2 f+(2/3)y\cdot\nabla f,z)\) therefore obeys \(JT=0\) on every locked profile.

In internal coordinates in which \(\psi_q\) is the unit isotropic Gaussian, the profile component of \(T\) is \(r(|0\rangle-\sqrt{2}\sum_{i=1}^3|2_i\rangle/3)\). Thus \(G(T,T)=-8r^2/3\). The following positive inverse metric and its ordinary real matrix factor are smooth locally wherever \(T\) is timelike:
\[
 H=G^{-1}+\frac{2TT^t}{-G(T,T)},\qquad EE^t=H .
\]
This reverses the one negative kinetic sign along \(T\). On the zero set \(JHJ^t=JG^{-1}J^t\) exactly, including the density row's higher even Hermite components. The definition requires only local quantities. A positive matrix square root or a Cholesky factor in a smooth local frame fixes the fermion hopping. Extending it to an arbitrarily large neighborhood where \(T\) changes causal character would require another prescription.

## A unique occupied fermion ground

At each spatial site introduce ordinary fermion orbitals on its row space and on its regulated displacement coordinate space. Choose the one-body Hamiltonian
\[
 h_F=\frac{\hbar\Delta}{2}
 \begin{pmatrix}0&JE\\E^tJ^t&0\end{pmatrix}.
\]
Both factors may vary with the site coordinates. The prescription uses the individual rows; it requires neither diagonalization of the physical normal Hessian at each volume nor a fitted function of volume. Choose a fixed filling \(s=\mathrm{rank}\,J\) on a regular patch. The negative levels are \(-\hbar\Delta\sigma_i(JE)/2\), \(i=1,\ldots,s\). Occupying them all gives a unique Slater state even when the row list is redundant and the hopping has many zero eigenvalues. Its filling-sector gap is at least \(\hbar\Delta\min_i\sigma_i/2\).

Independently, let \(\mathcal N=(\ker J)^{\perp_G}\) be the actual positive normal space of the signed model. The squared frequencies on \(\mathcal N\) are the positive eigenvalues of \(\Delta^2JG^{-1}J^t\): \(G^{-1}J^t\) maps the row space onto \(\mathcal N\) and intertwines this row Gram with the linearized oscillator matrix \(\Delta^2G^{-1}J^tJ\) (with the common factor \(\Delta^2\) on both sides). The sum of bosonic zero-point energies and the exact filled fermion energy is consequently
\[
 \frac{\hbar\Delta}{2}\operatorname{tr}\sqrt{JG^{-1}J^t}
 -\frac{\hbar\Delta}{2}\operatorname{tr}\sqrt{JHJ^t}=0 .
\]
Every derivative of this leading coefficient along the six-dimensional zero set vanishes. In particular, the odd Hermite modes of degree \(n\), each of frequency \(\Delta r\sqrt n\), are paired along with the two scalar locks and the other modes. Both ordinary positive-norm species have physical energy ground states in the frozen normal problem. The added fermion interaction and its relative gain are new microscopic inputs. A relative gain error \(\delta\) leaves \(-\delta\hbar\Delta\sum_i\sigma_i/2\) as an observable potential. Pairing oscillator and fermion levels has a standard antecedent in supersymmetric quantum mechanics. [Witten, *Supersymmetry and Morse theory*](https://doi.org/10.4310/jdg/1214437492)

The Euclidean replacement \(G^{-1}\mapsto |G|^{-1}\) has a direct diagnostic. In an orthonormal displacement frame its row Gram differs from the correct one by \(J_zJ_z^t\), a positive rank-one increment. The clock row has \(J_z=2z\ne0\), so the paired fermions overcancel the energy. Matrix monotonicity of the square root and the strict increase of at least one eigenvalue give a strict increase in the trace. The sign correction above matters even though all *physical normal* frequencies are positive.

## A finite regulator and the order of the result

One finite regulator that preserves the entire zero branch uses a frame moving with the precision \(q\). Write \(U_q h(y)=(\det q)^{1/4}h(q^{1/2}y)\) and allow
\[
 f=U_q\left(r|0\rangle+\sum_{1\le |n|\le D,\ |n|\ne2}c_n |n\rangle\right)
\]
with independent \(r\), six components of \(q\), and \(z\) before imposing the locks. This is an immersed coordinate chart near the locked profiles. Independent precision variations supply all six degree-two Hermite directions there. Integrals defining the row norms and the induced inertia are evaluated on these actual profiles. The current has a finite output expansion in the co-moving two-sample basis with degree at most \(D+1\) per factor. A choice of real output frame specifies the off-branch derivative \(J\); changing that frame acts orthogonally on the on-branch Jacobian. This is an internal, field-adapted regulator. A fixed laboratory Hermite cutoff represents strained Gaussians only to truncation accuracy.

To interpret the cancellation as a physical leading force, freeze the six slow coordinates in a compact part of this chart, choose smooth spacelike normal coordinates, and take a fixed small Dirichlet tube containing only the chosen normal zero. Quantize the positive normal kinetic form with its Laplace–Beltrami ordering and include the full nonlinear pins and the above fermion Hamiltonian on its fixed filling sector. The normal potential grows at least quadratically away from its zero in this tube. On setting the normal displacement equal to \(\sqrt{\hbar}\,u\), the Hamiltonian divided by \(\hbar\) converges locally to the oscillator Hessian plus the constant hopping divided by \(\hbar\). The ground of this limit is simple and gapped, uniformly on compact regular patches. Oscillator trial states and the uniform quadratic confinement give convergence of the lowest rescaled eigenvalue and its ground vector. Thus the frozen ground energy is \(o(\hbar)\) at fixed \(\Delta\) and regulator.

The force has the same cancellation. In normal coordinates centered along the zero set, \(F\) and its slow derivative both vanish at \(u=0\). Hence the rescaled differentiated potential is bounded by a constant times \(1+|u|^2\) in the shrinking physical neighborhood. The rescaled quadratic confinement gives Gaussian tail bounds for the low state: multiplying its eigen-equation by the state with a small weight \(\exp(b|u|^2)\) controls the weighted gradient and squared displacement by the quadratic potential. Coefficients are smooth, uniformly elliptic on the normal tube, and the finite-dimensional fermion term divided by \(\hbar\) is bounded. These bounds, local ground-vector convergence and the energy form identity allow the differentiated kinetic and potential matrix elements to pass to the harmonic limit. By Hellmann–Feynman the limit of the force divided by \(\hbar\) is the derivative of the canceled oscillator-plus-Slater energy. It is zero. On a contractible patch both leading factor states can be chosen real, hence the local Berry one-form vanishes.

This argument fixes the leading scalar force in the frozen normal problem. Anharmonic normal corrections, the quantum metric from moving transverse states, interactions between sites and the signed slow constraint sector require separate analysis. The proof takes small \(\hbar\) at fixed cutoff and fixed locking strength. A change of order involving infinitely many fermions or \(\Delta\to\infty\) needs uniform estimates. No passive positive Hamiltonian for the signed slow trace follows from the normal cancellation.

## A nonlinear check on one physical normal coordinate

Freeze the metric and retain just \(f=U_q(r|0\rangle+s|100\rangle)\), with \(z=\sqrt3r\). Apply the same Jacobian pairing within this one-coordinate normal model of mass two. Its nonlinear rows in orthonormal current directions and the two scalar directions are exactly
\[
 F(s)=\big(\sqrt2 r s,\ 2s^2,\ -3s^2,\ -\tfrac94r^2s^4-s^6\big).
\]
For the first two entries act with \(L\) on the one- and two-excitation contributions to \(f\otimes f\). For the fourth, the normalized weight \(\psi_I^4\) gives \(\sqrt2 y_1\) variance \(1/2\) and fourth moment \(3/4\). The resulting quadratic moment terms cancel and the quartic and sextic terms remain. The physical Hamiltonian has kinetic \(-\hbar^2\partial_s^2/4\), potential \(\|F(s)\|^2/2\), and the five-orbital hopping determined by \(F'(s)/\sqrt2\) with one filled orbital, using \(\Delta=1\).

Put \(y=s/\sqrt{\hbar}\). In \(H/\hbar\) the unperturbed oscillator and occupied fermion have total ground energy zero. The first correction from the potential is \((13/2)\hbar\langle y^4\rangle=39\hbar/(32r^2)\). The hopping to the dark combination of the second and third row orbitals has squared ground-to-excited matrix element \(13\hbar/(16r)\), with excitation gap \(3r/2\) in these units. It contributes \(-13\hbar/(24r^2)\). All other rows enter later. Therefore
\[
 E_0(r)=\frac{65}{96r^2}\hbar^2+o(\hbar^2).
\]
This gives a physical residual volume potential after the leading cancellation. The coefficient is for the specified one-normal model; other normal coordinates can change it. At \(r=1.3\), directly diagonalizing the full polynomial Hamiltonian gives \(E_0/\hbar^2=0.399806\) at \(\hbar=0.001\). Extrapolating with \(\hbar=0.002\) gives \(0.400632\), against the analytic coefficient \(0.400641\).

There is an exact alternative for this one physical normal. The leading current component fixes the orientation, allowing the smooth signed length of all four measured rows
\[
 b(s)=\operatorname{sgn}(s)\|F(s)\|
     =s\sqrt{2r^2+13s^2+s^6(9r^2/4+s^2)^2}.
\]
Set \(B=(\hbar/2)\partial_s+\Delta b/\sqrt2\). The positive Hamiltonian \(B^\dagger B\) has the same kinetic and full nonlinear pin potential, with the local additional energy \(-\hbar\Delta b'(s)/(2\sqrt2)\). A two-state spin can supply the two partner signs in \(\mathrm{diag}(B^\dagger B,BB^\dagger)\). The unique normalizable ground has amplitude proportional to \(\exp[-(\sqrt2\Delta/\hbar)\int_0^s b(v)dv]\) in the first component. Its static energy and force vanish at every \(r>0\), including at fixed nonzero \(\hbar\). This prescription differentiates the signed length; the five-orbital hopping differentiates the original rows. The two experiments have the same unpaired potential and different quantum forces. Several normal coordinates require a compatible multidimensional first-order system. The scalar formula alone provides no such system.

The executable also forms the full finite Hermite current derivatives, the Gaussian fourth-moment row and the spin clock row through degree four. It evaluates the generalized oscillator spectrum on the spacelike normal plane separately from the Hermitian fermion hopping. In units \(\hbar\Delta=1\), the bare ground shift at \(r=1.32\) was \(39.75315193\), the filled contribution was \(-39.75315193\), and the Euclidean prescription left \(-1.19643815\). Over three different volumes the magnitude of the finite-difference residual force was below \(4\times10^{-10}\). [Reproduce both experiments](scripts/tensor_profile_lock_fermions.py)
