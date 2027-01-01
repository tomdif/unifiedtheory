# What the common-cone vacuum selects on spatial links

A local positive boson and filled-fermion Hamiltonian can suppress the difference between two separately quantized spatial coframes on all states of bounded energy density, uniformly in time. With literal spinless oscillator partners it also suppresses an independent observable, the commutators of the three frame derivatives. Even a position-dependent rotation of an exactly flat common metric then costs energy. [Numerical and spectral checks](scripts/tensor_chiral_link_vacuum.py)

## A finite inequality for the two kinds of strain

Use a periodic cubic lattice of spacing \(a\) and at least three sites in each direction. At each oriented positive link store a real frame vector \(e_{s,j}(x)\in\mathbb R^3\) for each sector \(s=A,B\). Write \(e^i_{s,j}\) for its component. The Hermitian frame momenta are
\[
 (P_{s,i}f)(x)=\frac{1}{2ia}\sum_j
 [e^i_{s,j}(x) f(x+a\hat j)-e^i_{s,j}(x-a\hat j) f(x-a\hat j)].
\]
They are purely imaginary, and \(Q_s=m^2+\sum_iP_{s,i}^2\) is positive and real symmetric. Two real canonical oscillator copies of \(Q_s\) on each side have ground energy \(\operatorname{Tr}\sqrt{Q_s}\) per side. Set \(D_s=\sum_i\sigma_i\otimes P_{s,i}\) and use fermion Hamiltonian
\[
 h=\begin{pmatrix}D_A&mI\\mI&-D_B\end{pmatrix},\qquad m>0 .
\]
Its filled minimum is \(-\operatorname{Tr}|h|/2\), including any degeneracies at zero, since \(\operatorname{Tr}h=0\). A common gap is unnecessary for the inequality below.

Pinch \(h^2\) on its two diagonal blocks and average each block over the identity and three Pauli conjugations. The resulting trace-preserving conditional expectation \(\mathcal E\) gives blocks \(I_2\otimes Q_s\). Write \(L=\|h\|^2\). Applying concavity in each eigenvector of \(\mathcal E h^2\) to the scalar function \(\sqrt{t}+t^2/(8L^{3/2})\), and using the unitary-average representation of \(\mathcal E\), gives
\[
 E_{\rm vac}=\tfrac12\operatorname{Tr}\big[\sqrt{\mathcal E h^2}-\sqrt{h^2}\big]
 \ \ge\ \frac{\|h^2-\mathcal E h^2\|_{\rm HS}^2}{16L^{3/2}}
 =\frac{m^2\|D_A-D_B\|_{\rm HS}^2+
       \sum_{s,i<j}\|[P_{s,i},P_{s,j}]\|_{\rm HS}^2}{8 L^{3/2}} .
\]
Indeed \(D_s^2=I\otimes\sum P_{s,i}^2+i\sum_{i<j,k}\varepsilon_{ijk}\sigma_k\otimes[P_{s,i},P_{s,j}]\); the three Pauli components are Hilbert–Schmidt orthogonal. The exact zero condition is both \(D_A=D_B\) and commuting frame derivatives. For the homogeneous symbol the commutators vanish, recovering the relative-frame condition. In the smooth differential limit the frame momenta act by half-density Lie derivatives. Their commutator has principal part the Lie bracket of the vector fields. An invertible commuting frame gives local Euclidean coordinates, which is stronger than coincident propagation metrics.

## Uniform physical-time control of independent link variables

With uniformly bounded link vectors there is a fixed dimensionless \(C\) with \(\|h\|\le m+C/a\). Orthogonality of the directed nearest-neighbor matrix entries gives the exact identity
\[
 \|D_A-D_B\|_{\rm HS}^2=a^{-2}\sum_{x,j}|e_{A,j}(x)-e_{B,j}(x)|^2 .
\]
If site frames are stored and averaged onto links, rows alternating in sign along the link direction can be invisible. This bound measures the link coefficients actually used by the fermions.

Quantize both frames independently, with kinetic energy \(-\epsilon^2\Delta/2\) per real link component on bounded boxes containing the constant unit frame in their interior. Dirichlet boundary conditions suffice. These boxes bound the microscopic velocities but need not make the two frames equal. Let \(n\) be the number of sites, \(V=na^3\), and \(E_0\) the joint ground energy. As an upper trial state take the true constant-frame fast ground times independent symmetric, width-\(w\) slow packets about those link values. The fermionic perturbation is linear in the link changes and averages to zero. In each bosonic pair the mean potential excess is bounded by \((2m)^{-1}\sum_i\mathbb E\operatorname{Tr}(\delta P_i)^2\), because the covariance of a single reference oscillator is bounded by \((2m)^{-1}I\). Link orthogonality gives \(E_0/n\le C_1(\epsilon^2/w^2+w^2/(ma^2))\), with constants independent of volume. Choose \(w^2\) proportional to \(\epsilon a\sqrt m\) within the boxes. Compact slow variables, harmonic confinement and finite fermion occupation ensure existence of a joint ground at finite size.

The exact frozen-ground inequality is also a form lower bound on the full Hamiltonian since the geometric kinetic energy is nonnegative. If an initial state has mean energy at most \(E_0+V\mathfrak e\), energy conservation gives, at every real time,
\[
 \frac1n\sum_{x,j}\langle|e_{A,j}(x)-e_{B,j}(x)|^2\rangle_t
 \le C_2(C+ma)^3\left[\frac{\epsilon}{m^{5/2}a^2}
              +\frac{a^2\mathfrak e}{m^2}\right].
\]
This controls the mean discrepancy in the physical coefficients at fixed \(m>0\) when \(\epsilon=o(a^2)\), including for finite physical excess-energy density. The bound permits defects on a small portion of the links. A finite common propagation speed also requires a nondegenerate common frame. Neither a specific common metric nor an equation for its dynamics follows. The mass couples the two fermionic sectors and remains positive in the theorem. Centered differences have eight continuum cones for constant coefficients, and the finite statements count the full lattice Hilbert space.

## A curved matched pair and a rotating flat frame

In a matched frame take \(P_1=-i\partial_{a,x}\), \(P_2=-ib(x)\partial_{a,y}\), \(P_3=-i\partial_{a,z}\) with centered differences and smooth positive periodic \(b\). The only commutator has squared Hilbert–Schmidt norm per volume \(\langle(b(x+a)-b(x))^2\rangle/(4a^7)\). The bound implies
\[
 E_{\rm vac}/V\ \ge\ 
 \frac{a^{-2}\langle[(b(x+a)-b(x))/a]^2\rangle}
 {16[(ma)^2+(2+\|b\|_\infty)^2]^{3/2}} .
\]
Thus a fixed smooth nonconstant common speed profile costs at least order \(a^{-2}\). Its continuum metric is \(dx^2+b^{-2}dy^2+dz^2\), and its integrated scalar curvature is proportional to \(-\int (1/b)''dx=0\).

For a frame effect with **identically flat metric**, keep the \(x\) direction fixed and rotate the \(y,z\) directions by \(\theta(x)=\kappa x\), using the same frame in both sectors. The scalar frequency operator stays exactly flat. For \(\kappa L_x\in4\pi\mathbb Z\), conjugating the raw Weyl hopping by \(\exp(i\kappa x\sigma_x/2)\) gives the two eigenvalues \(d\pm r\) at each momentum, with
\[
 d=\frac{\sin(\kappa a/2)}a\cos(ap_x),\qquad
 r^2=\cos^2(\kappa a/2)\widehat p_x^2+\widehat p_y^2+\widehat p_z^2,\qquad
 \widehat p_i=\sin(ap_i)/a.
\]
The exact modal energy is \(2\omega-\sqrt{m^2+(r+d)^2}-\sqrt{m^2+(r-d)^2}\), where \(\omega^2=m^2+\widehat p^2\). In thermodynamic volume one can take any sufficiently small twist rate through compatible periods. Expanding at fixed \(a,m>0\) and integrating a periodic momentum derivative gives
\[
 \frac{E_{\rm vac}}V=\frac{\kappa^2}{4}\int_{\rm BZ}
 \frac{\cos^2(ap_x)(\widehat p_y^2+\widehat p_z^2)}
 {(m^2+\widehat p^2)^{3/2}}\,\frac{d^3p}{(2\pi)^3}+O_{m,a}(\kappa^4).
\]
Specifically the unintegrated quadratic coefficient times four is \(a^2\widehat p_x^2/\omega-m^2\cos^2(ap_x)/\omega^3\). Integrating \(\partial_{p_x}[\widehat p_x\cos(ap_x)/\omega]\) converts it to the expression above. Scaling the Brillouin zone shows that the positive quadratic coefficient diverges as a nonzero constant times \(a^{-2}\) at fixed \(m\). This is an ordered small-twist and refinement result. At \(a=1,m=0.8\) the finite-difference coefficient is \(0.0450713983\), compared with \(0.0450713986\) from direct integration. If the spin connection of the rotated chart is supplied so that \(D=U D_{\rm flat}U^\dagger\), its spectrum stays exactly flat and this cost disappears. The computation tests the raw symmetrized coframe hopping.

## A covariant variant that admits matched curved frames

One different positive microscopic Hamiltonian doubles the fermion sectors and puts real canonical oscillators on the full realification of \(m^2+D_s^2\) on each side. Their energy is \(\operatorname{Tr}_{\mathbb C}\sqrt{m^2+D_s^2}\) per side. The squared hopping has range at most two links. Put a sitewise unitary spin isometry \(U\) in the intersector mass term. Chirality pinching alone then gives
\[
 E_{\rm variant}\ \ge\ \frac{m^2}{4\|h\|^3}
   \|D_AU-UD_B\|_{\rm HS}^2 .
\]
The coefficients follow either by doubling the chirality part of the previous bound, or by applying the same trace inequality before the spin average. The exact zero condition is unitary intertwining. Simultaneous independent spin-frame changes with the corresponding transformation of \(U\) preserve this condition. It allows arbitrary common curved operators, and equality implies identical principal propagation metrics, together with agreement of lower-order connection data under the isometry. A fixed ordinary mass term selects the common spin frame \(U=I\). This variant uses spin-sensitive oscillator partners and supplies their local couplings; it does not follow from a pair of raw spinless oscillators.

## A microscopic staggered mismatch that survives as a low-energy gap

An even periodic lattice supplies a test of whether small mean squared link mismatch suffices for the low-energy dispersion. Keep frame \(A\) constant. In frame \(B\) change only the \(x\)-link speed to \(1+a\delta(-1)^{x/a}\). The mean squared link discrepancy is \(a^2\delta^2\), and the three frame derivatives still commute on each side. Nevertheless the two modes with momenta \(p_x\) and \(p_x+\pi/a\) mix. In that two-component space the \(x\) momentum changes from \(\widehat p_x\tau_z\) to \(\widehat p_x\tau_z\pm d\tau_y\), where \(d=\delta\cos(ap_x)\). Thus the uncoupled second Weyl operator has an additional gap \(|\delta|\) at its folded origin even as \(a\to0\).

The complete ground energy detects that difference. The perturbation \(D_B-D_A\) anticommutes with \(D_A\) and has square \(d^2 I\). With \(r^2=m^2+\widehat p^2\) the two eigenvalues of \(h^2\) are
\[
 \lambda_\pm=r^2+d^2/2\pm\sqrt{d^4/4+m^2d^2}.
\]
Counting spin and converting the folded sum back to one term per original momentum, the excess is
\[
 e(p)=r+\sqrt{r^2+d^2}-\sqrt{\lambda_+}-\sqrt{\lambda_-}
     =\frac{m^2d^2}{4r^3}+O_{m,\delta}(r^{-5}).
\]
The remainder is uniform in angle at large \(r\). Each of the eight cones has one copy of the radial logarithm. In a small fixed dimensionless neighborhood of a zero of \(\sin(ap)\), set \(w_i=\sin(ap_i)/a\). The Jacobian differs from one by \(O(a^2|w|^2)\) and \(d^2=\delta^2[1+O(a^2|w|^2)]\). These changes contribute bounded terms to the logarithmic radial integral. The rest of the Brillouin zone also gives a bounded contribution. Thus in thermodynamic volume, at fixed \(m>0,\delta\),
\[
 E_{\rm vac}/V = \frac{m^2\delta^2}{\pi^2}\log(1/(am))+O_{m,\delta}(1).
\]
The full microscopic energy excludes this fixed staggered gap at bounded absolute energy density on refinement, a conclusion stronger than the mean link mismatch bound on this family. This test includes the additional modes of the centered-difference regulator. The argument does not establish uniform convergence of the matter propagator for arbitrary fluctuating frames.
