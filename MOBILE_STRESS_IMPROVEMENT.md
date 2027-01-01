# Which local energy can a propagating clock distinguish?

A massive lattice scalar supplies two independent measurements of a change in local energy density. Its propagation across a spatially modulated clock resolves the change at finite momentum. Requiring the raw oscillator Hamiltonian to be bounded below for arbitrary independent positive clock rates forces the usual scalar stress improvement to vanish in the continuum. This condition selects a matter coupling within a specified class. The geometric improvement on the spin register has a different observable signature, including a fixed relation between two force measurements.

## A positivity bound from an actual propagating matter Hamiltonian

Use a real nearest-neighbor Klein–Gordon oscillator field with fixed physical mass \(m\), spacing \(a\), \(\hbar=c=1\), and divide each bond energy equally between its ends. In canonical site units the raw site Hamiltonian and a family with the same exact uniform sum are
\[
 h_x(\xi)=\tfrac12\pi_x^2+\tfrac12 m^2\phi_x^2
   +\frac1{4a^2}\sum_{y\sim x}(\phi_y-\phi_x)^2
   -\frac{\xi}{a^2}\sum_{y\sim x}(\phi_y^2-\phi_x^2).
\]
The last term is the spatial energy component of the relativistic improvement \(\xi(\eta_{\mu\nu}\Box-\partial_\mu\partial_\nu)\phi^2\). Put \(u=\phi_x\), \(v_y=\phi_y-u\). At any site with six distinct neighbors the potential becomes
\[
 m^2u^2/2+(1/4-\xi)\sum_y v_y^2/a^2
       -2\xi u\sum_y v_y/a^2.
\]
Minimizing over the six independent coordinates proves that this form is nonnegative exactly when
\[
 \xi<1/4,\qquad 12\xi^2\le (ma)^2(1/4-\xi).
\]
If the form is nonnegative the raw quantum density is a sum of nonnegative terms. If it has a negative direction, coherent coordinate displacements with fixed width and growing amplitude make its expectation unbounded below. Any state-independent finite vacuum offset drops out of that test. The same criterion characterizes a lower bound for *every* independent positive lapse \(H[N]=\sum N_x h_x\), since the clock can concentrate on a single site. In particular both signs of small \(\xi\) can occur at finite spacing. At fixed physical mass the allowed interval shrinks as \(\xi_\pm=\pm ma/(4\sqrt3)+O(m^2a^2)\). A massless scalar already requires \(\xi=0\). More generally, a continuum raw density with this classical symbol has the same obstruction at any nonzero \(\xi\): smooth initial data can keep the local field nonzero and its gradient and momentum zero while varying its Laplacian independently.

These statements assume an unbounded oscillator reference and linear weighting by independently positive lapse functions. Unitary evolution at uniform time, positivity of a renormalized local stress, or stability only for small prescribed rate variations are distinct requirements. A regulated spin density with positive square offsets can retain a free geometric improvement. The continuum failure of pointwise energy positivity for the nonminimally coupled classical field is known. [Callan, Coleman and Jackiw](https://doi.org/10.1016/0003-4916%2870%2990394-5) · [Fewster and Osterbrink](https://doi.org/10.1103/PhysRevD.74.044021) · [Positive geometric improvement on the native spin](PACKET_LAPSE_IMPROVEMENT.md)

## An elastic Bragg splitting fixes the matter coefficient at finite spacing

Apply a weak static clock modulation \(N=1+s\cos(Qz)\) on a periodic lattice. The two massive states at \(p_z=\pm Q/2\) are degenerate before the modulation. Fix zero transverse momentum, choose a nonexceptional allowed \(Q\), and let \(\hat p=2\sin(aQ/4)/a\), \(\hat Q=2\sin(aQ/2)/a\), \(E^2=m^2+\hat p^2\). The two-mode level splitting is \(|s\rho_\xi|+O(s^2)\), where
\[
 \rho_\xi=\frac{E^2+m^2-\hat p^2\cos(aQ/2)}{2E}
          +\frac{\xi\hat Q^2}{E}.
\]
The potential is weighted on each bond by the arithmetic mean of its endpoint lapses. This gives the cosine multiplying the gradient term. The improvement moves exactly onto the source as \(-\xi\sum(\Delta_aN)\phi^2\), and \(\phi^2\) has Fourier matrix element \(1/E\) between these unit-normalized one-particle states. Equivalently, the exact oscillator frequencies are the square roots of the eigenvalues of \(N^{1/2}K_\phi[N]N^{1/2}\), including the kinetic response. At \(ma=.5\) the exact positive interval is \([-1/12,1/16]\). For \(\xi=-.05,0,.05\) inside it, diagonalizing those frequency matrices gives slopes 0.635478002, 0.760285599 and 0.885093197. On this branch \(E(\rho_\xi-\rho_0)/\hat Q^2\) recovers the signed \(\xi\). Fixed flat clocks, uniform dispersions and ground states are identical across these runs. [Executable lattice experiment](scripts/tensor_mobile_stress_improvement.py)

## Which gravitational amplitudes carry that information?

With metric \((-+++)\), the improvement contributes \(\alpha(q^\mu q^\nu-\eta^{\mu\nu}q^2)\) to an on-shell matter stress matrix element. Here \(\alpha=\xi\langle\phi^2\rangle\) includes the external-state normalization. Its Ward contraction vanishes identically before imposing any matter equations, as does its contraction with a physical transverse-traceless graviton. Let \(t_i=\operatorname{tr}_\eta T_i\) be the traces of two unimproved conserved external transitions. In attraction convention, for spacelike transfer the difference of the Einstein kernels is exactly
\[
 \delta\frac{T_A:T_B-t_A t_B/2}{q^2}
 =\tfrac12(\alpha_A t_B+\alpha_B t_A)
   -\tfrac32 q^2\alpha_A\alpha_B .
\]
The numerator supplies the inverse propagator, so no long-range residue survives. For free scalars the right side consists of contact vertices after ordinary external-leg normalization. Independent short-range matter interactions must therefore be controlled if this finite-angle scattering is used to infer the improvement. Conservation, soft emission through this external graviton vertex, and the normalized Einstein pole by themselves leave the family indistinguishable.

There is also a gain-free finite-momentum stress test using the continuum massive-beam preparations. At purely longitudinal transfer \(Q\) and arbitrary shared transverse beam momentum the stress trace is
\[
 t_\xi=\frac{-m^2+(1/2-3\xi)Q^2}{E}.
\]
Thus the rank of the six independent conserved-source measurements drops to five at \(Q/m=1/\sqrt{1/2-3\xi}\) if \(\xi<1/6\). The rank stays six at other nonzero transfers. To see this, the opposite transverse beams isolate two currents, the diagonal differences and one oblique beam isolate two transverse shear components. The zero-transverse and direction-averaged moving beams span the remaining density and pressure precisely when their trace is nonzero. Adding the improvement shifts both diagonal combinations by the displayed fixed trace term. Direct matrix ranks recover \(6,5,6\) across the three predicted transfer ratios 1.24034735, 1.41421356, and 1.69030851 for the finite-regulator example values above. This continuum diagnostic also applies to theories that admit a nonzero \(\xi\) by dropping independent local positivity. [Minimal-stress beam construction](PACKET_COFRAME_POLE_EXCHANGE.md)

## Using mobile stress to calibrate the geometric clock on a normal spin mode

The scalar positivity selection concerns the *matter* stress. To test the distinct geometric improvement, allow the matter density to drive the signed normal spin row with strength \(gR^2\rho\), and couple its spatial stress separately to the coframe with calibrated strength \(\eta T\). Both interactions are port choices. Write \(P_\perp=I-\hat k\hat k^T\) in the physical staggered basis and \(\ell=4\sum_i\sin^2(k_i/2)\). The canonical original spin parent has scalar row \(b=-\ell P_\perp\), squared row norm \(2\ell^2\), slow position stiffness \(A=r+B\ell>0\), and total stiffness \(K=A+2R^2\ell^2\) in this normal direction. Normalize the source channels as unit density \(D\), unit *total* transverse pressure \(P=P_\perp/2\), and a unit Frobenius-norm TT stress. Adopt a common sign convention for their linear forces. The independent propagating scalar beam matrix elements span these choices at generic spacelike transfer. Inverting the quadratic position Hamiltonian gives the static responses of the specified force vertices,
\[
 \chi_{DD}=2g^2R^4\ell^2/K,\qquad
 \chi_{DP}=-g\eta R^2\ell/K,\qquad \chi_{TT}=\eta^2/A.
\]
The curvature slot's part linear in the normal coordinate has \(g\) proportional to its signed improvement. Any even density in the original parity-symmetric ground has zero mixed response with an odd linear coordinate. Contributions independent of the improvement are omitted in the first two formulas. In particular, a separate density-coupled degree of freedom could contribute to the full \(\chi_{DD}\).

At nonzero gains the **finite-mode calibration** has no dependence on either gain,
\[
 \frac{-(\chi_{DD}-g^2R^2)\chi_{TT}}{2\chi_{DP}^2}
 =1+\frac{A}{2R^2\ell^2}.
\]
The removed constant is a site contact and contributes zero between disjoint density supports. The dimensionless quantity tends to one when the normal constraint is hard at the probed momentum. If also \(r/\ell\to0\), the resulting attractive pole residues (coefficient of \(1/\ell\)) are \(\delta R_{DD}=-g^2 B/2\), \(\delta R_{DP}=-g\eta/2\), and \(R_{TT}=\eta^2/B\). Matching the signed mixed measurement to its Einstein value \(+R_{TT}/2\) forces the change from this geometric channel to be \(-R_{TT}/2\) in the density channel. The Einstein density target is \(+R_{TT}/2\). The opposite sign cannot be adjusted independently using this improvement. A bare scalar residue from another mechanism would need to be included and measured separately.

The checker uses the actual six-component lattice constraint stencil and inverts its full stiffness at a finite transfer. For \(R=4,16,64\) it gives calibration values 1.078559703, 1.004909981, 1.000306874 with negative contact-subtracted density response throughout. This is an exact canonical tree calculation at static transfer. Relating the physical pole to a fixed-coupling, finite-capacity ground over increasing volumes remains an additional problem. [Native scalar row and signed meter](PACKET_LAPSE_IMPROVEMENT.md) · [Normal lifting energy and its sign](TENSOR_WAVE_INTERACTIONS.md#a-quadratic-source-inside-the-spin-constraint) · [Finite-momentum checks](scripts/tensor_mobile_stress_improvement.py)

## Several coupled normal channels and the effect of a local self cost

Work at a nonzero mode with complex Fourier components paired at opposite momenta. Consider a static quadratic energy
\[
 H=\tfrac12 u^\dagger A u+\tfrac12(Cu-g\rho)^\dagger K(Cu-g\rho)
                +\operatorname{Re}(u^\dagger J), \qquad A,K>0 .
\]
These are positive coordinate stiffnesses. The source-free quantum zero-point energy cancels when comparing oscillator grounds displaced by commuting prescribed loads. No restriction on the number or independence of the rows of \(C\) is needed. Shift by the bare optimum \(-A^{-1}J\) and complete the remaining square. With \(D=(K^{-1}+CA^{-1}C^\dagger)^{-1}\) the minimum is
\[
 -\tfrac12J^\dagger A^{-1}J+
 \tfrac12(g\rho+CA^{-1}J)^\dagger D(g\rho+CA^{-1}J).
\]
The density cost \(c=g^\dagger Dg\), mixed coefficient \(m=J^\dagger A^{-1}C^\dagger Dg\), and lost pressure compliance \(L=J^\dagger[A^{-1}-(A+C^\dagger KC)^{-1}]J\) consequently obey \(|m|^2\le cL\). The last coefficient is \(\|D^{1/2}CA^{-1}J\|^2\). The bound is sharp precisely when the two Gram vectors are linearly dependent, including their zero-vector cases. It applies to the full cost. Subtracting a density contact from \(c\) can invalidate that inequality.

**The sign survives local counterterms in the homogeneous curvature class.** Along a fixed ray put \(x=|k|^2\), \(A=x A_0\), \(C=x C_0\), with \(K,g\) independent of \(x\). This matches the derivative orders of a gradient energy and a curvature constraint. Along a cubic lattice axis one can use the exact variable \(x=4\sin^2(k/2)\). Direction dependence in the matrices is allowed. Define \(Z=K^{1/2}C_0A_0^{-1}C_0^\dagger K^{1/2}\) and \(\widetilde g=K^{1/2}g\). Resolving the nonnegative matrix \(Z\) spectrally gives
\[
 c(x)=\|P_0\widetilde g\|^2+
       \sum_{z>0}\frac{\|P_z\widetilde g\|^2/z}{x+1/z}.
\]
Each residue is nonnegative. In the isotropic case this is a contact plus a positive sum of Yukawa energies, so identical disjoint positive loads have nonnegative cross cost already at finite stiffness. The cubic-lattice massive Laplacian also has a nonnegative inverse kernel, by its heat-kernel representation. If a regular angular coefficient \(F(\hat k)\ge0\) survives at order \(1/|k|^2\), its leading real-space coefficient along \(n\) is the mean of \(F\) on the great circle perpendicular to \(n\), divided by \(4\pi r\). This follows by radially inverting the even real symbol with a decaying exponential regulator. Anisotropy in that pole cannot reverse the monopole sign for the same source.

A stronger sign statement permits regulator-dependent or divergent local counterterms. For every integer \(n\ge1\), the signed forward difference \((-1)^n\Delta_s^n c(x)\) is nonnegative at every \(x,s>0\), since each denominator contributes \(n!s^n/\prod_{j=0}^n(x+1/z+js)\). Let the regulator vary arbitrarily within this homogeneous family, even changing the number of modes, gains, matrix ranks or relative stiffnesses. Subtract any polynomial contact of degree bounded by \(b\), with unconstrained regulator-dependent coefficients. Differences of order \(n>b\) eliminate it exactly. Reflection-even spatial contacts of bounded lattice range restricted to an axis are polynomials of bounded degree in \(4\sin^2(k/2)\). If the remaining kernels have a pointwise limit on nonzero modes, it retains these signed-difference inequalities. A putative attractive cost \(-A_*/x+o(1/x)\) with \(A_*>0\) gives \((-1)^n\Delta_s^n c_{\rm ren}(s)=-A_*/[(n+1)s]+o(1/s)\), a contradiction. The same test transfers along simultaneous limits if the limiting values hold with \(o(1/s)\) errors at the finitely many required scales. Extra stencil terms amplified in singular limits, a density port changing its derivative order, or counterterms of unbounded spatial range require separate analysis. A numerical six-port example, including two redundant directions and complex mixing, verifies the full Gram inequality and the signed fourth difference after subtracting a divergent quadratic contact.

**A passive loophole outside the homogeneous class.** On a cubic lattice with canonical site oscillators, unit lattice spacing and grounded boundaries, take
\[
 H_\kappa[\rho]=\tfrac12\sum_x\bigl[
        \kappa^2\pi_x^2+B|\nabla u|_x^2+
        \kappa(u_x/\kappa-\rho_x)^2\bigr], \qquad B>0 .
\]
All terms are positive and finite range. The source port is algebraic in \(u\), with coefficient \(1/\kappa\). Oscillator displacement gives the *exact* ground-energy difference from zero source,
\[
 E_\kappa[\rho]-E_\kappa[0]
 =\tfrac{\kappa}{2}\|\rho\|^2-
 \tfrac12\langle\rho,[B(-\Delta)+\kappa^{-1}]^{-1}\rho\rangle .
\]
For disjoint \(\rho_A,\rho_B\), the energy of both minus their isolated energies has no contact at any cutoff. It is a genuine attractive Yukawa cross term, converging to a negative massless Coulomb cross term as \(\kappa\to\infty\) at fixed separation before the large-distance limit. The free mode energies are \(\kappa\sqrt{B\ell+\kappa^{-1}}\ge\sqrt\kappa\): no added finite-energy propagating pole survives this limit. The cost is a divergent local self energy and a propagation speed growing with \(\kappa\). Thus apparent absence of additional low-energy particles alone cannot rule out the construction. A two-oscillator diagonalization gives cross energies \(-0.054000000\) and \(-0.073369565\) at \(\kappa=3,15\). At twelve links the bulk three-dimensional binding reaches 0.9948 of its massless value at \(\kappa=5\times10^6\) for \(B=1\). This model uses external static sources. Interpreting them as bodies of finite independently measured rest mass requires a new mass calibration.

**Why bounded isolated costs matter in any passive network.** Suppose a compact positive density and its translates each have unsubtracted diagonal cost kernel value \(s_0\), uniformly bounded through the regulator limit. If identical disjoint copies have cross kernels asymptotic to \(-A_*/r\) with \(A_*>0\) uniformly in direction, choose a separation \(d\) large enough that every pair at distance \(r\ge d\) has kernel at most \(-A_*/(2r)\). Put \(n^3\) copies on a cubic array of spacing \(d\). Nonnegativity of the cost for their sum, and the maximum separation \(\sqrt3 n d\), imply
\[
 s_0\ge \frac{(n^3-1)A_*}{2\sqrt3 n d}.
\]
Taking the regulator limit for each finite array suffices. This excludes a uniformly attractive unscreened far field for a positive quadratic cost with finite isolated costs, independent of its symbol, channel count or graph realization. The diverging contact in the explicit counterexample is physical in the isolated cost. The argument concerns a positive quadratic energy in prescribed densities. Nonlinear many-body terms, renormalized masses, or source-dependent physical sectors need an independent demonstration.
