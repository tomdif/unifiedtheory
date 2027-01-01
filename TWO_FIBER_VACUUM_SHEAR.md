# Both gravitational shears from a matter vacuum with two translation symmetries

A gapped real Gaussian field can give both metric shears finite inertia, the same wave speed, and the nonlinear shape dependence required by the two-Killing reduction of Einstein gravity. The construction has a fixed physical time step, a fixed longitudinal spacing and two continuous transverse coordinates. It gives a stationary vacuum preference for aligned metric shapes. The induced vacuum weight by itself has a divergent integral over relative shapes, even on a finite graph with the overall frame pinned.

## Microscopic model

Let \(i\) denote a site on a periodic square Euclidean lattice in \(t,z\), spacing \(a\), with both periods at least three. The transverse coordinates \(x,y\) range over \(\mathbb R^2\); all determinants below are densities per transverse coordinate area. Specify the transverse spatial metric by \(Q_i=A_i S_i\), \(A_i>0,\ S_i=S_i^T>0,\ \det S_i=1\). For a real field with transverse momentum \(p\), take the elementary onsite Gaussian with precision
\[
 d_i(p)=4+a^2(m^2+p^T Q_i^{-1}p),\qquad m>0 ,
\]
and nearest-neighbor base hopping of strength one. Normalize the uncoupled onsite Gaussians individually. With \(D=\mathrm{diag}(d_i)\) and \(T\) the nearest-neighbor adjacency, integrating the field gives the vacuum functional
\[
 \Gamma[S,A]=\frac12\int\!{d^2p\over(2\pi)^2}
        \operatorname{Tr}\log(I-D^{-1/2}TD^{-1/2}).
\]
The original precision \(D-T\) uses only nearest-neighbor base differences and a second-order transverse spatial operator. The Gaussian normalization is an input. It contributes only onsite functions and hence cannot change a gradient or a time response. With normalized sites the integral as displayed converges absolutely. In particular the hopping operator has norm at most \(4/(4+a^2m^2)<1\) and the first nonzero term of the integrated closed-walk series has two steps. At large \(|p|\), every such term has at least two inverse precisions. For the static real field the transfer in time is positive. At a finite transverse mode regulator its kernel is a Gaussian convolution with positive local multipliers on the two sides. The measured uniform dispersion satisfies
\[
 2\cosh(aE)=2+a^2(m^2+p^TQ^{-1}p)+2-2\cos(ak_z).
\]
The same \(Q\) that labels a shape is therefore measurable with matter wave packets. A long-wavelength massless probe with the same microscopic differences has limiting longitudinal speed one. The matter that induces the vacuum response is gapped. The transverse Lebesgue integral and common spacing of the two base directions are substantive microscopic inputs.

Translations of the two fiber coordinates depending on the base site can be implemented by pulling back the field on each link. In momentum space this multiplies the link by \(\exp[i p\cdot(\lambda_i-\lambda_j)]\); the resulting precision is a unitary conjugate of the original one. A closed pure relabeling gives unchanged determinants and identical endpoint transport when the boundary frames are restored. This is the subgroup of coordinate changes along the two fibers. Normal deformations of the base clock are a different requirement.

## Exact alignment beyond small strains

At fixed arbitrary \(A_i\), a constant \(S\) minimizes the full \(\Gamma\) on the base. To see this expand the logarithm in closed walks. Each term is a negative multiple of \(\int d^2p\,\prod_{j\in\mathrm{walk}}d_j(p)^{-1}\). Write each factor as an integral of indicators of its positive superlevel sets. These sets are centered ellipses, each with area independent of the orientation and strain of \(S_j\). The area of their intersection cannot exceed the smallest of their areas. A common \(S\) attains that upper bound since all the ellipses are then nested. For a backtrack on an edge with different endpoint shapes, open sets of pairs of levels make two nonnested ellipses of comparable area. Their intersection is strictly smaller. Connectedness now gives equality only for constant shape. In particular
\[
                 \Gamma[S_{\rm const},A]\le\Gamma[S,A]\le0.
\]
This comparison allows noncommuting shape matrices at different sites.

For constant \(A\), the backtracking walks alone give the quantitative bound
\[
 \Gamma[S,A]-\Gamma[S_{\rm const},A]\ \ge\
 {A\over8\pi a^2(4+a^2m^2)}\sum_{\langle ij\rangle}
 \left[1-{\arcsin(\tanh(r_{ij}/2))\over\sinh(r_{ij}/2)}\right],
 \qquad \cosh r_{ij}={1\over2}\operatorname{tr}(S_i^{-1}S_j).
\]
The ratio at \(r=0\) is defined by continuity. Combining the two propagators with a Feynman parameter \(v\) gives the determinant \(1+4v(1-v)\sinh^2(r_{ij}/2)\); integrating its inverse square root proves the bound. This isolates a strictly positive energetic cost from a subset of the microscopic paths.

## The physical-time coefficient and nonlinear wave action

Take a homogeneous background \(A\), and let the plus polarization be \(S=\exp(2\sigma\,\mathrm{diag}(1,-1))\). The cross polarization replaces the diagonal generator by the symmetric off-diagonal matrix with entries one. Write \(p=\sqrt A\,u\) at \(S=I\) and
\[
 G(l,u)=[4-2\cos l_t-2\cos l_z+a^2(m^2+|u|^2)]^{-1},\qquad
 v=-2a^2(u_x^2-u_y^2).
\]
For a strain of unit mean-square spatial profile the difference of Euclidean Hessian densities at base momentum \(k\) and zero is \(A/(4a^2)\int_{u,l}v^2[G(l+ak,u)-G(l,u)]^2\). The momentum-independent Hessian vanishes by transverse unimodular congruence. The \(l\) integral is normalized on the two-dimensional Brillouin zone and the \(u\) integral has measure \(d^2u/(2\pi)^2\). Taylor expansion, followed by the transverse integral, gives the common spatial-gradient coefficient and the physical-time inertia
\[
 I(A)={A\over 6\pi a^2}
       \int_{\rm BZ}{d^2l\over(2\pi)^2}
       {\sin^2 l_z\over a^2m^2+4-2\cos l_t-2\cos l_z}>0.
\]
For instance \(\int d^2u/(2\pi)^2 (u_x^2-u_y^2)^2/(b+a^2u^2)^4=1/(24\pi a^6 b)\). Exchange of the two base axes fixes equality of their coefficients. The transfer calculation independently uses the real excitation energy \(E\): the time-separation correlator of a massive mode is \(e^{-|n|aE}/(2\sinh aE)\). Its square has the two-particle threshold, and its second time moment recovers the displayed \(I(A)\) after continuation to real time. At \(a=0.83,\ m=1.2,\ A=1\), spatial and spectral calculations both give \(0.009042960344\). [Independent stiffness, time-response and alignment checks](scripts/tensor_two_fiber_shear_vacuum.py)

Global \(SL(2,\mathbb R)\) congruence is exact by a change of transverse momentum integration variables. The invariant quadratic form on traceless symmetric tangent matrices is unique up to a scalar since the stabilizer rotates the plus and cross tangent directions. Base reflections exclude a parity-odd term. It follows that the Lorentzian leading two-derivative shape action is
\[
 -{1\over16}\int dt\,dz\, I(A)\,
 \operatorname{tr}\!\left(S^{-1}\partial_b S\,S^{-1}\partial^b S\right).
\]
The normalization gives \(+I(A)\dot\sigma^2/2\) on either polarization. It fixes their nonlinear interactions at this derivative order. There is no invariant one-form on shape space to mix one shape derivative with one area derivative. On compact smooth positive families the small-gradient expansion follows by expanding the closed walks about their base point. Length moments of every fixed order are summable by the massive geometric bound, and logarithmic derivatives of each onsite inverse precision are bounded uniformly in transverse momentum. This gives the local coefficient with \(A=A(t,z)\), together with other terms independent of shape. The expansion is for variation scales large compared with the physical base spacing and correlation length. Removing the base spacing at fixed microscopic \(m\) gives \(I(A)\) of order \(A/a^2\); a finite absolute coefficient requires the stated physical regulator or a different limiting construction.

For \(ds^2=h_{ab}dx^a dx^b+A S_{IJ}dy^I dy^J\) with two commuting Killing directions and zero twists, the vacuum Einstein action contains \(-A\,\operatorname{tr}(S^{-1}\partial_bS\,S^{-1}\partial^b S)/(64\pi G)\) per transverse coordinate area. The vacuum therefore supplies the full leading shape action at \(G_{\rm shape}^{-1}=4\pi I(A)/A\) on the chosen flat base. This \(G_{\rm shape}\) follows from \(a,m\); equality to the Newton coupling of the other metric components has not been established. [Two-polarization vacuum Einstein equations in the Gowdy reduction](https://arxiv.org/abs/gr-qc/9307032)

## What the vacuum weight fails to supply

The area channel can be calculated in the same microscopic response. Put \(A=A_0e^\alpha\) and hold the base fixed. The area vertex is \(-a^2|u|^2\), while the plus vertex is \(-2a^2(u_x^2-u_y^2)\). The angular mean of the squared area vertex is half the corresponding plus mean; their cross term is zero. After subtracting its own zero-momentum Hessian, the exact quadratic area kernel at any base transfer is therefore half the shear kernel. In particular \(I_\alpha=I(A)/2>0\). The homogeneous vacuum functional is proportional to \(A\) and also exerts a volume force. Subtracting a volume term would leave the kinetic test intact.

In the same fixed base coordinates the reduced Lorentzian Einstein action instead contains \(+A(\partial\alpha)^2/(32\pi G)\) with signature \((-+)\), as well as \(A R_h/(16\pi G)\). At the Newton coefficient read from the shear this gives \(I_{\alpha,\rm GR}=-I(A)/4\). Thus even assigning the measured shear coupling to the full metric would give a wrong off-shell area response. The area is a constrained variable in GR. Its negative fixed-base coefficient is not evidence for a physical negative-norm mode.

The limiting Einstein base constraints are independent. In affine parameter \(\lambda\) on a twist-free base null ray, the \(R_{\lambda\lambda}=0\) equation requires
\[
 {d^2\sqrt A\over d\lambda^2}
 =-{\sqrt A\over8}\operatorname{tr}\!\left[
       (S^{-1}dS/d\lambda)^2\right].
\]
It follows directly from \(R_{\lambda\lambda}=-2(\sqrt A)''/\sqrt A-\operatorname{tr}[(S^{-1}S')^2]/4\). A finite shape wave therefore focuses the area at second order. Holding \(A\) fixed is consistent for the linear polarization tests and fails for a finite vacuum wave. No independent microscopic base lapse, shift or stationarity principle giving this equation has been obtained here.

A closed shear pulse makes the difference measurable after the shear has vanished. Set \(S=\mathrm{diag}(e^{2\epsilon f},e^{-2\epsilon f})\) along the affine ray, with \(f=\sin^2(\pi\lambda/T)\) for \(0<\lambda<T\), zero outside. Initially set \(R=\sqrt A=R_0,\ R'=0\). Einstein focusing requires \(R'(T)=-R_0\epsilon^2\pi^2/(2T)+O(\epsilon^4)\). The fixed-base two-derivative model leaves constant area compatible with an arbitrary single right-moving pulse after its uniform volume force is compensated: every Lorentz-contracted pair of right-moving gradients vanishes in its area equation. That model therefore does not select the outgoing slope even though its incoming and outgoing shapes and its linear polarizations match. In the test units \(R_0=T=1,\ \epsilon=0.003\), direct integration of the Einstein comparison equation gives the coefficient \(-4.93\) to the displayed precision.

Second, there is a direct obstruction to quantizing the shapes by the induced determinant alone. On a finite connected periodic base with at least one unpinned shape, fix finite transverse area factor \(V_\perp>0\) and any finite number \(n\) of matter copies. The putative effective weight \(e^{-nV_\perp\Gamma[S,A]}\) lies between one and the finite constant \(e^{-nV_\perp\Gamma[S_{\rm const},A]}\). The invariant volume of \(SL(2,\mathbb R)/SO(2)\) is infinite. Hence its product integral diverges even with one frame fixed and every other shape except one restricted to a compact set. No unrestricted normalized geometry vacuum follows from this trial measure. This test concerns a trial measure made with the transverse density; finite transverse momentum products need not possess the same congruence symmetry. The convergent determinant, the physical positive transfer of matter at static shape, and a quantum transfer for gravity are distinct claims.

## A normalizable finite geometry model from vacuum overlaps

There is an explicit modification that lets the shapes fluctuate. At each site use the normalized transverse oscillator wavefunction \(\psi_S(y)=\pi^{-1/2}\exp(-y^TSy/2)\). Its covariance measures the shape. A reference patch of transverse coordinate area \(V_\perp\) carries \(b\ge3\) copies and a coherent state of the same oscillator profile with mean additional occupation \(\mu_i=\gamma V_\perp A_i-b\ge0\). Here \(\gamma>0\) is an added occupation density; restrict the prescribed area to this range. Use the inner product of these marked states as the weight on each base edge. The exact inner product is positive and is independent of the choice of transverse orthonormal frame:
\[
 K_{ij}=h_{ij}^{\,b}
   \exp[-(\mu_i+\mu_j)/2+\sqrt{\mu_i\mu_j}\,h_{ij}],\qquad
 h_{ij}=\langle\psi_{S_i},\psi_{S_j}\rangle=\operatorname{sech}(r_{ij}/2).
\]
Both the fixed copies and the use of this overlap in the spatial and temporal links are specified microscopic operations. The total mean occupation supplies an independent area readout \((b+\mu_i)/(\gamma V_\perp)\).

For every \(i,j\), \(0<K_{ij}\le h_{ij}^b\le1\). In the invariant radial volume convention \(\sinh r\,dr\,d\theta\) the one-edge majorant has integral \(8\pi/(b-2)\). On a connected finite graph, pin one shape, keep an arbitrary spanning tree in the product upper bound, and integrate its leaves successively. This proves finite total weight bounded by \([8\pi/(b-2)]^{|\mathcal V|-1}\) times the maximum matter weight. The integral is strictly positive, so the joint shape model can be normalized. This works both for the bounded density trial above and for actual finite transverse mode products. For the latter the matter weight is uniformly bounded over all shapes at fixed regulator by \(d_i\ge4+a^2m^2\) and finite mode count.

With actual finite transverse mode products this normalization extends to a fluctuating area with measure \(dA\), pinning both area and shape at one site. Put \(Y=\sqrt{\mu}\). Angular integration at the other end of one link gives \(8\pi e^{-(Y-Y')^2/2}\int_0^1 h^{b-3}e^{-YY'(1-h)}dh\). This is bounded by \(C e^{-(Y-Y')^2/2}/(1+YY')\). The remaining measure is proportional to \(Y'dY'\). Its integral is uniformly bounded in \(Y\): for \(Y\ge1\) it is at most a Gaussian integral times \(1/Y\); for smaller \(Y\) the Gaussian controls the first moment. Successive integration along the tree again proves finiteness. The constant bound on the matter weight in this argument uses finite mode count. A transverse-volume limit with a fluctuating unbounded area needs independent control.

For actual finite matter modes the temporal edge \(K\) is a Gram kernel by construction. Multiplying it by the cross-time Gaussian field kernel, and by the positive half-slice weights on either side, gives a positive transfer quadratic form on finite-support or compact test states. The same statement holds with reflection-compatible boundary preparations. Thus this modification admits a finite pinned quantum statistical model for the shapes. Positivity of a continuum determinant density raised to an arbitrary noninteger power need not follow from the mode-product proof; the positivity assertion uses actual regulated degrees of freedom.

At fixed area the marked temporal link also distinguishes shape wavefunctions. If a compactly supported superposition of the marker vectors vanishes, project its coherent factor onto the Fock vacuum. In the coordinate representation of the remaining \(b\) oscillators this makes the Laplace transform of the shape superposition vanish at \(Q=\sum_{j=1}^b y_j y_j^T\), with kernel \(\exp[-\operatorname{tr}(SQ)/2]\). Since \(b\ge3\), these \(Q\)'s have full support on the positive symmetric matrices. Continuity and uniqueness of the multivariate Laplace transform of the compactly supported measure imply that the superposition had zero coefficient almost everywhere. Thus nonzero compact test wavefunctions in the shape coordinate have nonzero Gram norm.

At common area and small separation, \(-\log K_{ij}=(b+\mu)r_{ij}^2/8+O(r_{ij}^4)\). Since \(r=2|\delta\sigma|\) for a diagonal shear, the increment in the two-derivative inertia per transverse reference area is exactly \(\gamma A\), with equal spatial stiffness. A slowly varying \(\mu>0\) also produces the positive edge term \((\sqrt{\mu_i}-\sqrt{\mu_j})^2/2\), or \((\gamma V_\perp)^2(dA)^2/(8\mu)\) to quadratic order. It reinforces the positive area inertia. The measure can therefore be repaired while preserving both polarization degeneracy and the proportionality of their kinetic coefficient to area. The extra readout changes the numerical Newton coefficient. It supplies neither the affine null focusing law nor a proof of a massless graviton in the interacting infinite-volume quantum measure.
