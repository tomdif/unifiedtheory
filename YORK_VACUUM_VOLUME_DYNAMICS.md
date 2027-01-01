# A vacuum volume measurement that generates a three-dimensional metric flow

A scalar diffusion measurement, a conformal size register and canonical shape variables give a conditional derivation of the classical vacuum Einstein Hamiltonian on a regular York-time branch. The construction allows all three spatial coordinates to vary and both the metric and its conjugate momentum to move. A flat-spacetime calibration fixes the relative clock gain. The local clock version also allows mean curvature to vary over a slice. The physics input is a particular comparison and feedback law for microscopic degrees of freedom. Positivity of the original matter vacuum alone does not select that law.

## What is measured before identifying a spacetime

Work on a closed oriented spatial three-manifold. Write \(q\) for a positive seed metric, \(v=\sqrt{\det q}\), \(p^{ij}\) for its canonical momentum density, and \(\phi>0\) for an adjustable size reading. The material spatial metric is \(g=\phi^4q\), so its volume density is \(V_x=v\phi^6\). This parametrizes positive spatial metrics. The local Gaussian oscillators supply a concrete rod with mass density \(V_x\) and spring tensor \(V_x g^{ij}\). A scalar probe on those rods has positive spatial operator \(D_g=-\Delta_g\). The tracefree momentum energy is measured in the same rods. With \(p_{\rm tf}^{ij}=p^{ij}-q^{ij}q_{kl}p^{kl}/3\), put \(s=q_{ik}q_{jl}p^{ij}_{\rm tf}p^{kl}_{\rm tf}/v^2\). The chosen physical shear density, integrated in the seed coordinates, is \(v s\phi^{-6}\). [Material rod and occupied-band construction](VOLUME_SCREEN_INDUCED_CURVATURE.md)

Use two orbitals per spatial site with fast row \(((m^2+D_g)c_1+\epsilon c_2)\), its positive squared norm as energy, and a filled zero band. The measured first-orbital occupation divided by \(\epsilon^2\) tends to \(\mathrm{Tr}(m^2+D_g)^{-2}\) as \(\epsilon\to0\) at fixed regulator. The positive sign of this **occupation readout** is a choice of feedback. Subtract its flat-density baseline. After spatial refinement at fixed \(m>0\), the closed-manifold scalar heat expansion gives
\[
 {\cal B}_m=48\pi m^3\left[\mathrm{Tr}(m^2+D_g)^{-2}
                    -\frac{\mathrm{Vol}(g)}{8\pi m}\right]
 =\frac12\int R(g)\,dV_g+
 \frac{3}{80m^2}\int\!\left(R(g)^2+2|\mathrm{Ric}(g)|^2\right)dV_g+O(m^{-4}).
\]
Indeed \((m^2+D)^{-2}=\int_0^\infty t e^{-m^2t}e^{-tD}dt\), and in three dimensions \(|\mathrm{Riem}|^2=4|\mathrm{Ric}|^2-R^2\). Total divergences integrate out. The large-\(m\) expansion and any fixed number of parameter derivatives apply on smooth compact uniformly elliptic families with the requisite derivative bounds. They do not estimate a distributional quantum geometry. [Heat coefficients for Laplace-type operators](https://pages.uoregon.edu/gilkey/dirPDF/E27Handbook.pdf)

The finite-mass response is distinguishable. For a traceless transverse strain \(g=\exp[u\,S\cos(kz)]\), \(S\hat z=0\), the spatial-density second derivative of \({\cal B}_m\) at zero, divided by that of \(\tfrac12\int R\), is
\[
 r(z)=\frac{12}{z}\left[1-\frac{2}{\sqrt z}\arctan\frac{\sqrt z}{2}\right],
 \qquad z=k^2/m^2 .
\]
In the continuum momentum integral the two strain insertions displace a scalar mode by \(\pm k\). Combining the heat times with a parameter \(u'\in[0,1]\) gives the factor \(\int_0^1[1+zu'(1-u')]^{-1/2}du'\). The diagonal second derivative supplies the flat subtraction within the square brackets. Direct spectral differentiation reproduces \(r(4)=0.64380551\) and \(r(1/64)=0.99766277\). This is an actual mechanism suppressing extra spatial derivatives in the chosen smooth limit. [Independent vacuum-band stiffness check](scripts/tensor_york_vacuum_stiffness.py)

## Conformal relaxation and calibration

Compare neighboring size settings using a readout \(W\). Its three contributions are the baseline-subtracted occupation, positive shear energy and a volume bias quadratic in a clock coordinate \(T\). The output of the comparison is a positive volume-counting energy \(d\int V_x\,d^3x\). In the smooth curvature limit allow positive gains \(a,b,c,d\), with
\[
 W=\int v\left[a\{8|\nabla\phi|_q^2+R(q)\phi^2\}
                  +b s\phi^{-6}+c T^2\phi^6\right]d^3x .
\]
The first contribution follows from the conformal scalar-curvature transformation of the measured \({\cal B}_m\). No curvature derivative is programmed into the diffusion operator. An independent positive inertia for a free volume rotor gives the opposite proper-volume response in a time-symmetric test. The present construction makes volume a relaxed auxiliary coordinate whose readout drives the shape. [Direct recoil test of a positive volume rotor](VACUUM_INITIAL_SHEAR_RECOIL.md)

With \(A=3b/a,\ B=3c/a\), a stationary reading obeys
\[
 -8\Delta_q\phi+R(q)\phi-A s\phi^{-7}+BT^2\phi^5=0 .
\]
The minimization has a useful convexity property even when \(R(q)<0\). In the variable \(\xi=\phi^2\) its gradient term is \(2a|\nabla\xi|^2/\xi\), a convex perspective, the curvature term is affine, and the other two terms are \(b s\xi^{-3}+cT^2\xi^3\). On a connected closed manifold the positive solution is unique on a regular branch. For example \(s\) and \(|T|\) bounded away from zero give constant lower and upper barriers on bounded smooth geometry. For a general admissible positive solution the linearization is invertible whenever the reconstructed squared extrinsic curvature is not identically zero, by the lapse identity below. These statements do not require \(T\) to be spatially constant. Existence for arbitrarily prescribed free data is a separate question. [Compact CMC initial-data results](https://doi.org/10.1088/0264-9381/12/9/013)

The relative gain can be calibrated without field equations. Use a homogeneous flat torus seed of coordinate volume one, logarithmic traceless lengths \(\beta_i\) and canonical diagonal momenta \(P_i\), \(\sum\beta_i=\sum P_i=0\). The measured volume is \(\sqrt{A/B}\,|P|/(2|T|)\). Generating shape translations by \(dV\) gives the powers of the measured volume in the three physical lengths on the contracting \(T>0\) convention,
\[
 k_i=\tfrac13-\frac d2\sqrt{A/B}\,P_i/|P|.
\]
Use as the flat rod standard the local Milne wedge with spatial metric \(\operatorname{diag}(\tau_{\rm prop}^2,1,1)\) in boost and translation coordinates. Its powers are a permutation of \((1,0,0)\). This fixes \(d^2 A/B=8/3\). The same one-parameter calibration transfers to other shapes because the same scalar, tensor norm and volume ports are used everywhere. It leaves an overall momentum unit and clock unit. Below take \(A=1,\ B=2/3,\ d=4/3,\ a=1/2\), in units \(16\pi G=1\). The absolute measured Newton constant and universal matter coupling are additional physical information.

## The vacuum-generated Hamiltonian

At fixed regulator a zero-energy comparison band can encode the statistical weights of the size register for live, noncommuting shape and momentum operators. Adding the positive physical volume counter in a large common gap gives its compression as the actual band Hamiltonian. Only then take the semiclassical, narrow-distribution and smooth geometric limits described in the [quantum comparison construction](YORK_QUANTUM_COMPARISON_BAND.md). The earlier construction read conjugate volume phases for externally prescribed momentum labels. The present generator has simultaneous position and momentum dependence on an entire moving spatial metric. [Earlier volume response and phase](TENSOR_PACKET_SELF_GRAVITY.md#112-a-volume-clock-from-the-return-amplitude-of-microscopic-records)

In the resulting classical model put \(H_f=(4/3)\int f(x)V_x\,d^3x\), with \(f=\partial_t T\) the local clock rate. Use the complete conformal canonical pair and retain longitudinal momenta. At spatially constant \(T\), \(f=1\) advances one common time. With \(\lambda=2T^2/3\), the independently measured lapse is obtained from the adjoint of the size relaxation,
\[
 L=-8\Delta_q+R(q)+7s\phi^{-8}+5\lambda\phi^4,\qquad
 L(\phi N_f)=8 f\phi^5,\qquad
 [-\Delta_g+s\phi^{-12}+T^2/3]N_f=f.
\]
The last equality follows by applying the product rule and the stationarity equation. The lapse also measures the shape- and momentum-derivatives of \(H_f\) by implicit differentiation. For example \(\delta H_f/\delta T=-(4/3)V_x T N_f\) at fixed canonical data and smearing. Every symbol in these formulas is determined by the specified local rates, vacuum readout and elliptic response.

For comparison with vacuum GR choose extrinsic-curvature convention \(K_{ij}=-\dot g_{ij}/(2N)\) at zero shift. Reconstruct
\[
 \pi^{ij}=\phi^{-4}p_{\rm tf}^{ij}+\tfrac23 T V_x\,g^{ij},
 \qquad \pi^{ij}=V_x(Tg^{ij}-K^{ij}).
\]
The size equation is precisely the vacuum scalar constraint. The spatial momentum constraint on tracefree seed density is
\[
 -2q_{ij}\nabla_k p^{jk}-\tfrac43 V_x\,\partial_i T=0 .
\]
The scalar vacuum alone cannot impose it. A constant traceless momentum and a longitudinal traceless momentum of identical pointwise norm have equal size readouts on a flat seed. An independent material phase and vector relaxation can prepare the required longitudinal contribution when \(T\) varies. Alternatively, at constant \(T\), holding a curved seed in a real rest packet and releasing it gives zero initial classical momentum and both moment maps vanish without specifying a TT wave. For \(p=0\) on this branch the reconstructed scalar curvature is constant and the initial curvature force has a generally nonzero tracefree, divergence-free component. [Local phase and momentum preparation](LOCAL_YORK_VOLUME_PHASE.md)

The equivalence of the *full* classical evolution on the joint constraint surface follows by pulling back the canonical one-form,
\[
 \int\pi^{ij}\delta g_{ij}=\int p^{ij}\delta q_{ij}
            +\tfrac43\int T\,\delta V_x
 \ \equiv\ \int p^{ij}\delta q_{ij}-\tfrac43\int V_x\,\delta T .
\]
The equality modulo an exact differential holds for local \(T\), with all spatial integrals in coordinate measure. Thus the scalar constraint solved in these variables is \(P_T(x)+4V_x/3=0\). On its regular graph the characteristic flow modulo spatial relabelings is exactly the canonical evolution generated by \(H_{\dot T}\). This uses the Einstein Hamiltonian to **compare** two evolutions after constructing the candidate generator. It does not deduce the microscopic feedback law from a pre-existing spacetime symmetry. The corresponding classical reduction at uniform mean curvature is established work. [Arnowitt, Deser and Misner on canonical evolution](https://arxiv.org/abs/gr-qc/0405109) · [Fischer and Moncrief on the reduced Hamiltonian](https://www.prl.res.in/~library/gpdf/e-books/Springer_e-books/Mathematical%20and%20Quantum%20Aspects%20of%20Relativity%20and%20Cosmology%202000.pdf)

The [local clock commutator](LOCAL_YORK_CLOCK_ALGEBRA.md) gives a stronger check than agreement of solutions in one slicing. The momentum constraint and the transport of the local clock profile both appear with their independently fixed coefficients, including an exact cancellation on flat data. In particular the local construction need not begin on a CMC slice. The global-clock-only variant cannot cover all compact vacuum developments, as examples without any closed CMC slice are known. Coverage by a single nonsingular clock atlas, including the exceptional kernel on totally geodesic compact slices, remains a separate issue. [Chruściel, Isenberg and Pollack](https://arxiv.org/abs/gr-qc/0403066)

## Evolution checks in three spatial dimensions

On a periodic three-torus the executable starts with three genuinely independent TT wave directions. Each step solves the scalar stationarity and adjoint problems, differentiates the resulting volume with respect to every component of \(q,p\), and evolves both by their canonical equations. The Ricci diagnostic differentiates the emitted four-metric \(ds^2=-N^2dt^2+g_{ij}dx^idx^j\) and constructs its spacetime connection. Einstein evolution equations are absent from the integrator.

At the same final clock time, the maximum over the full grid and all Ricci components decreased from \(1.25\times10^{-3}\) to \(2.21\times10^{-4}\) under refinement. Increasing the volume-generator rate by 25 percent while keeping the independently read lapse gave \(0.309\) on the middle grid. With a separate curved rest preparation the model generated nonzero shear momentum with maximum initial rate \(4.018\); the maximum trace or divergence of that initial rate was \(4.1\times10^{-5}\) on \(17^3\) cells. During that release both canonical fields moved and the metric Ricci residual decreased to \(9.94\times10^{-4}\). A generic exact nearby family has four independent Weyl-invariant gradients and hence no continuous spacetime symmetry. The measured metric passes a separate rank test using direct four-dimensional curvature differentiation. [Volume evolution](scripts/tensor_york_volume_flow.py) · [Independent symmetry test and exact rank certificate](YORK_CURVATURE_RANK.md)

The analytic statement identifies a smooth classical Hamiltonian and its equations on the regular branch. The numerical runs test the limiting generator. A convergence theorem taking a sequence of the full noncommuting microscopic evolutions to a four-dimensional spacetime with simultaneously growing mode count has not been established. Quantum local-clock closure, a regulator-independent physical Hilbert space, and the relation of every material clock to the same reconstructed metric are still required for a fundamental theory.

A [backreacting matter test](YORK_MATERIAL_CLOCK_RESPONSE.md) couples a scalar to this size measurement, derives its proper-time recoil from the relaxed volume, and tests the reconstructed four-metric against the sourced Einstein equation. It also gives an independent clock-order experiment that distinguishes material spring gains with different wave speeds.

A [fixed-Planck-constant propagation result](LIVE_QUANTUM_CURVATURE_CLOCK.md) controls the true effect of the fermion curvature band on a finite-dimensional family of moving smooth geometries. A [physical radius sector](CLOSED_UNIVERSE_VACUUM_CLOCK.md) uses this result with a homogeneous scalar clock.
