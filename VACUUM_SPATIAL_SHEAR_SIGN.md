# The sign of the fixed-scale vacuum stiffness

The connected four-flavor model gives the same nonzero shear to its light particle and hole and has finite homogeneous temporal inertia at fixed heavy scale. Its filled sea lowers its energy under a static transverse shear gradient, even after subtracting the uniform response. This sign extends to every nonzero onsite density with finite uncorrected homogeneous temporal inertia for a uniformly elliptic three-dimensional linear free-fermion Hamiltonian.

## The static sign for general orbital structure

Let \(H(p)=A(p)+B\), with \(A\) a Hermitian matrix linear in three-momentum, \(A(n)\) uniformly invertible on unit directions, \(B\) fixed and bounded, and the negative energies filled. The strain enters as a real onsite Hermitian vertex \(T\). A local onsite second derivative in the strain cancels when subtracting the uniform energy response. Let \(P(p)\) be the positive sign projector of the *principal* matrix \(A(p)\). Write \(\lambda_a(n)>0>\lambda_b(n)\) for its two spectral clusters.

If \([P(n),T]\ne0\) on any direction, the homogeneous positive temporal spectral weight has a strictly positive logarithmic ultraviolet divergence: a nonzero interband matrix element on an open cone is divided by a gap cubed, and \(d^3p\propto |p|^2d|p|\). If \([P(n),T]=0\) everywhere, the fixed rest matrix induces only \(O(1/|p|)\) unlike-sign matrix elements in the ultraviolet and the time inertia converges there. In this latter case the coefficient multiplying \(|h_q|^2\) in the static filled energy relative to zero transfer has the form
\[
 -C(q)\log(\Lambda/\kappa)+O(1),\qquad
 C(q)=\int_{S^2}\frac{d\Omega}{(2\pi)^3}
 \sum_{a+,b-}
 \frac{|(P(n)\,T\,(\partial_q P)(n)\,(I-P(n)))_{ab}|^2}
      {\lambda_a(n)-\lambda_b(n)}.
\]
Here \(q\) is the physical wave vector, \(\partial_q\) differentiates the degree-zero projector as a function of momentum, and \(\kappa>0\) is a fixed energy scale. This uses a translation-invariant regularization with a resolved linear ultraviolet range. At large \(r=|p|\), expand the principal form factor \(P(p+q/2)T(I-P(p-q/2))\). Its constant term vanishes. Its first derivative equals \(P T (\partial_qP)(I-P)\), since \(T\) commutes with both \(P\) and its derivative and \(P(\partial P)P=0\). The square and the energy denominator then give the stated coefficient. The perturbation from fixed \(B\) in the symmetrized, zero-transfer-subtracted gradient integrand is \(O(\|B\|/r^4+|q|^2/r^5)\) after division by \(|q|^2\). A two-resolvent argument justifying this estimate at band degeneracies and direct numerical values are given in the [fixed-mass calculation](DIRAC_DENSITY_GRADIENT.md).

**Strictness in every direction.** If \(C(q)=0\) for some \(q\ne0\), continuity forces the unlike-sign block above to vanish everywhere. The Hermitian matrix \(T\partial_qP\) is entirely off diagonal, so \((\partial_qP)(p)T=0\) for all nonzero \(p\). Along a line \(p+s q\) missing the origin, \(P(p+sq)T\) would be constant. Its limits at opposite infinities are \(P(q)T\) and \((I-P(q))T\). Equality implies \(\operatorname{sgn}(A(q))T=0\), hence \(T=0\). In particular, a nonzero real density that gives a finite positive homogeneous clock response cannot by itself supply positive static shear stiffness. In the connected example the measured log slope along \(z\) at \(|p|=128M\) is \(-0.0499391\), compared with the prediction \(-0.0499449\). [Exact four-flavor coefficient and numerical evaluation](DIRAC_DENSITY_GRADIENT.md)

For an example where the density fails to commute with the velocities, take two cones of speeds \(v_1,v_2>0\), with \(T=tX\) exchanging them. Their principal sign projectors coincide. The two ordered flavor transitions give \(C(q)=t^2|q|^2/[3\pi^2(v_1+v_2)]\). This also follows by integrating the displaced-spinor overlap with denominators \(v_1|p+q/2|+v_2|p-q/2|\) and its reverse. [Noncommuting density check](scripts/tensor_mass_orientation_shear.py)

## A local mass orientation can compensate the static energy

For each anisotropic principal species with velocity matrix \(v\) add an independent filled four-component Dirac sea. Use Hermitian Clifford matrices \(\alpha_i,\beta,\eta\), all mutually anticommuting. Take constant hopping \(K=\alpha\cdot vp\) and onsite mass
\[
 H_s(h)=K+\mu[\beta\cos(gh)+\eta\sin(gh)],\qquad G=ig\eta\beta/2 .
\]
For a constant \(h\) this mass rotation is \(U\beta U^\dagger\) with \(U=e^{-ihG}\). Coupling \(\dot h\) to \(G\) transports the homogeneous occupied sea exactly and contributes zero homogeneous temporal inertia. A spatially varying mass orientation at *fixed* hopping has a measurable ground energy. All fermions have ordinary positive Hilbert-space norm.

For transfer \(q\), write \(d_\pm=(v(p\pm q/2),\mu)\), \(E_\pm=|d_\pm|\). The mass vertex \(\mu g\eta\) gives spin factor \(1+(d_+\cdot d_-)/(E_+ E_-)\). Dividing by the gap \(E_++E_-\) rewrites this factor as
\[
 \frac12(E_+^{-1}+E_-^{-1})
 -\frac{|d_+-d_-|^2}{2E_+E_-(E_++E_-)}.
\]
The first term integrates to its homogeneous value on a periodic lattice and cancels the onsite second-derivative mass contact. Thus the *exact* static quadratic cost is the integral of the nonnegative second term multiplied by \(\mu^2g^2\), with the plus sign. On a sine lattice replace the linear kinetic entries of \(d\) by the native sines throughout. This is also a translation-preserving regulator for the subtraction; the continuum expressions below are per light cone.

The leading coefficient along direction \(e\) is \(+\mu^2g^2|ve|^2\log\Lambda/(8\pi^2|\det v|)\). The real-density coefficient from one principal species of charge \(\pm t\) is \(-t^2|ve|^2\log\Lambda/(12\pi^2|\det v|)\). Choosing \(\mu^2g^2=2t^2/3\) therefore cancels the static logarithm in every direction when these species and their velocity matrices are matched. The finite static coefficient can also be varied: replacing \(\mu_2\) by \(\mu_1\) while holding \(\mu g\) fixed adds
\[
 \frac{t^2|ve|^2}{12\pi^2|\det v|}\log(\mu_2/\mu_1).
\]
It follows by subtracting the two convergent radial integrands \(|k|^2/(|k|^2+\mu_i^2)^{3/2}\) in momentum \(k=vp\). Both the spectator content and the matching of its angle gain to the original density are additional model choices. Changing the basis of the original vacuum would leave its static spectrum invariant.

## A wave exposes the price of that compensation

For a nonuniform drive the clock-rotated frame has a residual transition vertex
\[
 \mu g\eta-i[H(p+q/2)G-GH(p-q/2)]=-i(\alpha\cdot vq)G .
\]
Consequently the same spectator adds a *positive* logarithm to the coefficient of \(\nu^2|h_q|^2\) at any fixed nonzero wave vector:
\[
 \frac{g^2|vq|^2}{48\pi^2|\det v|}\log(\Lambda/\mu)+O(1).
\]
Indeed \(2G/g\) is unitary Hermitian and commutes with the kinetic matrices. The high-energy squared spin form factor is \((g^2/2)(|vq|^2-(\hat k\cdot vq)^2)\); divide by \((2|k|)^3\) and integrate. The stated convention is the coefficient in the action, i.e. half the symmetric Hessian. The leading spatial and homogeneous temporal coefficients can be made finite in the strict derivative expansion. At fixed wave number the \(\nu^2 q^2\log\Lambda\) term still diverges. This example distinguishes a calibrated two-derivative coefficient from continuum wave propagation.

A finite periodic energy measurement gives 0.039908596 against the exact 0.039908599. An independently integrated finite stiffness contrast is 0.004369993, and the large-momentum mixed time-space coefficient is 0.000280684. [Finite ring and finite-transfer check](scripts/tensor_mass_orientation_shear.py)
