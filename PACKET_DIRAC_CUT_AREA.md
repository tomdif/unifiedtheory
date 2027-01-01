# Measuring area and the lapse Hessian with a massive lattice vacuum

A filled Dirac band gives a spectroscopic measurement of proper area. Count the transverse momenta at which a current across a plane can create a particle–hole pair below a fixed physical energy. For a nonsingular homogeneous frame the continuum count per coordinate area is proportional to the proper area density. Measuring the thresholds on the three coordinate faces also recovers all six spatial metric components. These results specify how matter can read the geometry that occurs in a local clock constraint. They leave its coefficient in the gravitational Hamiltonian undetermined.

## A calibrated interface current

Use \(\hbar=1\) and a laboratory with one fixed time unit, spacing \(a\), and four-component, number-conserving Dirac Hamiltonian
\[
 H(p)=m\beta+a^{-1}\alpha\cdot E\sin p,\qquad m>0 .
\]
The Hermitian Clifford matrices square to one and anticommute. The real frame \(E\) is invertible. Its columns \(e^i\) set the hopping on each coordinate axis. Write \(q^{ij}=e^i\cdot e^j\), with inverse \(q_{ij}\). The common rest frequency \(m\) allows comparisons at the same physical energy across different frames. These are prescribed homogeneous coefficients of the microscopic Hamiltonian.

At a coordinate plane normal to \(x\) let a coherent, momentum-resolved detector read the number current on crossing bonds. Fourier transform within that plane. The spectral measure of each transverse channel \(p_\parallel=(p_y,p_z)\) on the filled negative band has lower threshold
\[
           \nu_\mathrm{th}=2\min_{p_x}\sqrt{m^2+a^{-2}|E\sin p|^2}.
\]
The sum of particle and hole energies is at least this value, since the plane conserves the transverse label. The detector is local in the normal direction, allowing incoming and outgoing normal momenta to be chosen independently. At an interior minimizing normal momentum take them equal. The link current there has vertex proportional to \((\alpha\cdot e^x)\cos p_x\). The minimizing spatial vector is perpendicular to \(e^x\), so this vertex anticommutes with \(H\) and has a nonzero interband matrix element when \(\cos p_x\ne0\). Thus the lower threshold belongs to the spectral support. The thermodynamic limit is taken before resolving a threshold. The count is by distinct transverse momentum labels, with a single count for degeneracy in spin or normal momentum.

Put \(k_A=\sin p_A/a\) for tangential indices \(A,B\). At low physical energy the minimum lies in the interior. Minimizing explicitly gives
\[
 \frac{\nu_\mathrm{th}^2}{4}-m^2=k_A S^{AB}k_B,\qquad
 S^{AB}=q^{AB}-q^{Ax}q^{xB}/q^{xx},\qquad
                 (S^{-1})_{AB}=q_{AB}.
\]
At fixed low energy this is exact even at finite spacing in the stated sine coordinates. Indeed the required normal sine is \(-a\,e^x\cdot(e^A k_A)/|e^x|^2\); the ellipse bounded by \(S>0\) bounds the \(k_A\), so this sine is admissible for all sufficiently small \(a\). Three tangential measurements, in the two axis directions and their sum, determine the whole face block. The three coordinate faces then determine the entire covariant metric. Neither a gravitational action nor the value of Newton's constant enters the reconstruction.

## Counting resolved channels

Take a physical upper pair energy \(2\mathcal E>2m\) and set \(Q^2=\mathcal E^2-m^2\). In the tangential thermodynamic limit the number of allowed labels per unit coordinate area is
\[
 \mathcal D_a(\mathcal E)=
 \frac{4}{(2\pi)^2}\int_{k^t S k<Q^2}
 \frac{d^2k}{\sqrt{1-a^2 k_y^2}\sqrt{1-a^2 k_z^2}}.
\]
The factor four counts the two low-energy valleys on each tangential axis. Normal doublers have the same transverse label. For a single selected tangential valley the answer is divided by four. The finite-resolution expansion is
\[
 \mathcal D_a=
 \frac{Q^2}{\pi}\sqrt{\det(q_{AB})}\,
 \left[1+\frac{a^2Q^2}8\operatorname{tr}(S^{-1})+O(a^4)\right].
\]
The ellipse has area \(\pi Q^2/\sqrt{\det S}\) and its normalized second moment is \(Q^2 S^{-1}/4\). These facts give the coefficient and a uniform Taylor remainder for fixed frame and energy window. Only the **support** of the current spectrum is used. Summing squared transition strengths would define another observable. The same projected-momentum counting principle appears in ballistic transport; the present test uses the pair-creation threshold of a filled, gapped band. [Projected channel counts in ballistic transport](https://repository.tudelft.nl/file/File_f4064618-d706-4ac6-a778-9180f9b4bfaf)

For the skew frame in the checker, independent numerical minimization of the four-band energies gave maximum metric error \(1.2\times10^{-15}\) using sine coordinates. Integrating the allowed lattice momenta gave relative area errors \(2.37\times10^{-2}\) at \(a=0.24\), \(1.42\times10^{-3}\) at \(a=0.06\), and \(8.88\times10^{-5}\) at \(a=0.015\). [Threshold, current and counting checks](scripts/tensor_dirac_cut_area.py)

## A direct comparison with the spin constraint

Take \(q_{ij}=\delta_{ij}+h_{ij}+O(h^2)\) as the calibration of the oriented coframe. On an \(x\)-normal face the fractional area variation is \((h_{yy}+h_{zz})/2\). Summing the original scalar constraint transverse to \(x\) retains only this trace. Its exact staggered Fourier symbol on these momenta is \(-4\sin^2(p_x/2)(h_{yy}+h_{zz})\), including the native site phases. On an even periodic strip let the lapse be \(N_j=a\min(j,L-j)/2\). Its centered second difference divided by \(a^2\) equals \((\delta_{j,0}-\delta_{j,L/2})/a\). Discrete summation by parts gives, at every spacing,
\[
 a^3\sum_{\rm sites}N\,\frac{bh}{a^2}
 =2\big[\delta\mathcal A(0)-\delta\mathcal A(L/2)\big].
\]
An additive constant can make every clock rate positive. It leaves this equality intact. The checker independently evaluates the staggered scalar row and the determinant variation of the two faces. It gives \(-0.091228398\) per coordinate area on both sides. The threshold calculation calibrates the sign and size of a homogeneous area variation, and the lattice identity extends that geometric variation to an arbitrary collection of small strains on the faces. Using spectral support to localize a detector on a general curved patch would require a separate control of wavelength and gradients.

Multiplying the two sides by an arbitrary signed Hamiltonian gain preserves these measurements of the coframe. In particular this identity cannot set \(1/(16\pi G)\). A pair count also changes in known proportion to the chosen squared energy bandwidth. A dynamical test that distinguishes the local gain uses a coupled clock and an independently oriented coframe probe. [Positive spin densities and the dynamical clock](PACKET_LAPSE_IMPROVEMENT.md)

## What the ordinary site-cut entropy measures

For a diagonal frame \(v_x,v_y,v_z>0\), decompose the half-space ground state at fixed \(p_y,p_z\). A spin rotation reduces the restricted correlation matrix to copies of a one-dimensional Dirac projection depending on
\[
 \mu^2=\frac{(ma)^2+v_y^2\sin^2p_y+v_z^2\sin^2p_z}{v_x^2}.
\]
The rotation acts on each side separately, so the entropy also depends only on \(\mu\). Let \(P_r(\mu)\) be the normal-direction Fourier coefficients of that projection and \(B=P_{A,A^c}\) its block across the fixed site cut. Each singular value \(s\) contributes \(f(s)=h((1-\sqrt{1-4s^2})/2)\) to the entropy, with \(h\) the binary entropy in natural units. One has \(0\le f'(s)\le2\) on the interior, since \(\operatorname{atanh}u\le u/\sqrt{1-u^2}\). Consequently \(S(\mu)\le2\|B\|_1\), and the entropy difference for two such blocks is bounded by \(2\|B_1-B_2\|_1\).

For completeness \(\|B\|_1\le\sum_{r>0}r\|P_r\|_1\) by splitting the cross-cut block into bond offsets. The nonconstant symbol is a matrix linear combination of the components of \(F_\mu(x)=(x,\mu)/\sqrt{x^2+\mu^2}\) at \(x=\sin p_x\). Its first and third derivatives with respect to \(p_x\) have integrated norms bounded by \(C\) and \(C(1+\mu^{-2})\). In a neighborhood of a zero of the sine use \(|\partial_x^j F_\mu(x)|\le C_j\mu/(\mu+|x|)^{j+1}\) for \(1\le j\le3\) and change variable to \(x=\sin p_x\). Away from the zeros the derivatives are uniformly bounded. Integrating by parts gives
\[
 r\|P_r\|_1\le C\min\{1,(1+\mu^{-2})/r^2\},\qquad
                      S(\mu)\le C'(1+\mu^{-1}).
\]
For \(\mu\) in a compact positive interval the Fourier bounds and the trace-norm continuity estimate imply continuity of \(S(\mu)\). The four transverse nodal singularities of \(1/\mu\) are integrable in two dimensions. Dominated convergence now shows that the leading entropy per coordinate cut cell has the **same** limit under \(v_i\mapsto c\,v_i\) for any fixed \(c>0\) as \(a\to0\), with physical mass fixed. The proper face area under that change scales by \(c^{-2}\). The finite-slab entropy comparison in the checker uses two interfaces and ordinary eigenvalues of the restricted filled-band projector.

This excludes reading the leading fixed-site entropy as a constant times the proper area for this coordinate-regulated vacuum family. A proper-length regulator changes the comparison, and subleading mass-dependent entropy terms require their own analysis. Boundary terms in modular Hamiltonians can also matter when comparing a stress improvement with a region observable. [Herzog and Nishioka, half-space modular boundary terms](https://arxiv.org/abs/1610.02261)

## An absolute area measurement from three massive vacua

There is a finite combination that also works on a fully skew constant frame. Let \(O(m,a)\) be the half-space entropy in natural units or the ground-state variance of fermion number across one interface, **per coordinate area**. Use the transverse thermodynamic limit and the same laboratory units and frame for every mass. Then
\[
 \lim_{a\downarrow0}
 \frac{O(4m,a)-5O(2m,a)+4O(m,a)}{12m^2\log2}
       = c_O\sqrt{\det(q_{AB})},\qquad
      c_S=\frac{2}{3\pi},\quad c_{\rm Var}=\frac{2}{\pi^3}.
\]
All eight four-component Dirac valleys are included. Three independent species at these masses can supply the three readings in one product vacuum. The observable is a comparison of expectation values. It does not assign negative norm to a species. The entropy coefficient per continuum Dirac cone agrees with the continuum planar mass logarithm. [Rosenhaus and Smolkin, planar entanglement](https://arxiv.org/abs/1407.2891)

**One cut at fixed tangential momentum.** After a spin rotation the four-component normal chain consists of two copies of a two-component negative-band projector with symbol proportional before flattening to \((\cos p+\tau)\sigma_x+\mu\sigma_z\). Put \(s_A=\sin p_A,\ t=s^t S s,\ d=(am)^2\), so that \(\mu=\sqrt{d+t}/|e^x|\) and \(\tau=e^x\cdot e^A s_A/|e^x|^2\). A momentum translation changes sine to cosine without changing the cut. For \(\tau=0\), an onsite rotation on alternating sites reduces each two-component block to two scalar chains with staggered potentials of opposite sign. Their half-line entanglement energies are offset ladders \(h(\ell\pm1/4)\), \(\ell\in\mathbb Z\), where \(h=4\pi K(\kappa')/K(\kappa)\), \(\kappa=(1+\mu^2)^{-1/2}\), \(\kappa'=\sqrt{1-\kappa^2}\), and \(K\) is the complete elliptic integral with modulus convention. [Eisler, §V, Eqs. 64 and 72](https://arxiv.org/pdf/2410.16433)

For entropy sum the binary entropy of the Fermi function over these levels. For number variance sum \(1/(4\cosh^2(\epsilon/2))\). Their integrals over \(\epsilon\) are respectively \(\pi^2/3\) and \(1\). The shifted sum of either smooth, exponentially decaying function is its integral divided by \(h\), with \(o(1)\) error as \(h\to0\) by Poisson summation. Since \(1/h=\log(4/\mu)/(2\pi^2)+o(1)\), all four ladders together give \(F(\mu,0)=C_O\log(4/\mu)+o(1)\), with \(C_S=2/3,\ C_{\rm Var}=2/\pi^2\). The formula counts one normal interface. A long periodic interval has two.

**Exact reduction for skew frames.** A real automorphism of the unit disk \(z\mapsto(z+r)/(1+rz)\) induces \(x=(x'+u)/(1+ux')\) on \(x=\cos p\), \(u=2r/(1+r^2)\). Its unitary weighted composition on boundary wavefunctions has analytic weight \(\sqrt{1-r^2}/(1+rz)\). It preserves the Hardy space of nonnegative Fourier modes and its orthogonal complement, exactly the spatial half-line cut. Thus it preserves the entire restricted correlation spectrum. Multiplication by \(1+ux'>0\) leaves the occupied projector unchanged and gives the Bloch vector \(A x'+B\), with \(A=(1+\tau u,\mu u), B=(\tau+u,\mu)\). The choice
\[
 u=\frac{-2\tau}{1+\tau^2+\mu^2+\sqrt{(1+\tau^2+\mu^2)^2-4\tau^2}}
\]
makes \(A\cdot B=0\) and has \(|u|<1\) at every \(\mu>0\). A constant spin rotation reduces this exactly to the known chain with
\[
 \mu_{\rm eff}=\frac{|B|}{|A|}
 =\frac{\mu(1-u^2)}{(1+\tau u)^2+\mu^2u^2}.
\]
In particular, near \(\mu=\tau=0\) the ratio \(\mu_{\rm eff}/\mu\) is smooth in \(\mu^2,\tau\), positive, and tends to one. The checker verifies the half-line rule against restricted finite-chain spectra on both sides of \(|\tau|=1\). [Skew-chain and three-mass entropy checks](scripts/tensor_dirac_subleading_entropy.py)

**Extracting the finite coefficient.** Around each transverse valley use polar coordinates for \(S^{1/2}s\), with squared radius \(t\). The radial density summed over all four valleys has value \(w(0)=\sqrt{\det q_{AB}}/\pi\), and its angularly resolved Jacobian is smooth in \(t\) near zero. In each direction \(\tau\) is a fixed multiple of \(\sqrt t\). The only singular part of the one-cut answer is \(-C_O\log(t+d)/2\). To see that the bounded part contributes just an ordinary first-order term in \(d\), the shift-ladder sum can be differentiated. Poisson summation of its smooth level functions and their derivatives, together with the elliptic-integral expansion, bounds the nonlogarithmic derivative in \(\mu\) by an integrable remainder after radial integration. More explicitly, the even single-level functions are analytic for \(|\operatorname{Im}\epsilon|<\pi\). In the quarter-shifted sum the first Fourier harmonic vanishes. Shifting the Fourier contour to any fixed imaginary part between \(\pi/2\) and \(\pi\) gives a positive power \(>1\) of \(\mu\) for the first nonzero harmonic, up to logarithms. The differentiated remainder is bounded by a positive power of \(\mu\) times \(1/\mu\), also up to logarithms. With \(\mu\propto\sqrt{t+d}\) this is integrable when differentiating with respect to \(d\). The smooth effective-mass factor preserves these estimates. Away from the four valleys the exact functions are smooth. It follows that per **cut cell**
\[
 O_{\rm cell}(d)=O_{\rm cell}(0)+
             \frac{c_O\sqrt{\det q_{AB}}}{2}\,d\log d+B_O d+o(d).
\]
Here \(B_O\) depends on the frame and lattice prescription. Dividing by \(a^2\) and combining the three positive masses removes both \(O_{\rm cell}(0)\) and \(B_O\), leaving the stated finite, calibrated area. As a numerical cross-check the number-variance script computes \(\sum_{r>0} r\operatorname{tr}(P_r^\dagger P_r)\) from the original Fourier projector, independently of the entanglement ladders and the disk automorphism. On a fully skew frame its three-mass estimate was \(0.05815890\) at \(am=0.004\), against \(0.05801157\). [Independent charge-fluctuation calculation](scripts/tensor_dirac_area_fluctuation.py)

The variance reading requires statistics. For independent free species, in finite volume each cut charge has the distribution of a sum of independent Bernoulli variables with the restricted projector eigenvalues. If the cut variance is \(V\), the variance of its squared centered charge is \(2V^2+\kappa_4\), with \(|\kappa_4|\le V\). Consequently the divergent sampling noise of the three squared charges does not cancel along with their means. The area result determines a vacuum expectation and gives no finite-noise area operator for a single trial. The same mass comparison gives an independently measurable curvature response and a test on skew backgrounds. [Curvature, time response and scope](DIRAC_VACUUM_CURVATURE_TEST.md)
