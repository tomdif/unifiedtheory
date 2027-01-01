# Where a local metric switch enters the quantum clock algebra

Let the spatial metric be read in a commuting coordinate basis and let normal clocks be labeled by real laboratory profiles. The unwanted simultaneous matter transition and metric flip in the [homogeneous switching model](YORK_QUANTUM_PROBE_TRANSPORT.md#an-actual-quantum-shape-switch) cancels exactly when the metric switch and the matter energy it changes are both sampled by the same local clock. Curvature and pure-gravity ordering still require separate tests.

## An operator criterion for matter and geometry

Write the generator as \(\sum_i N_i(G_i+H_i)\), where \(G_i\) acts on the geometry and \(H_i\) is a material operator diagonal in the metric coordinates. For a transition \(a\to b\) set \(k_i=(G_i)_{ba}\) and \(\Delta H_j=H_j(a)-H_j(b)\). Its mixed commutator block is
\[
        \sum_{ij}(N_iM_j-M_iN_j) k_i\Delta H_j .
\]
It vanishes for arbitrary lapse profiles if and only if \(k_i\Delta H_j=k_j\Delta H_i\) for every pair. If a switch at \(r\) is labeled only by \(N_r\), every matter coefficient it changes must therefore be labeled by that same reading, up to changes with zero net material operator. The matter gradients may span multiple sites. This proof counts full matrix elements and needs no semiclassical wavefunction. A curvature energy diagonal in the metric basis has no mixed material block. The rule also applies to differential site momenta on a suitable common core by site commutation and antisymmetrization.

A scalar with reciprocal inertia \(1/V_i\) and forward-difference spring tension \(J_i^a=V_i g_i^{ab}\nabla_b^+\chi_i\) gives an independent displacement reading at site \(j\),
\[
 \sum_a\frac{M_j N_{j-e_a}-N_j M_{j-e_a}}{a_{\rm lat} V_j}\,J_{j-e_a}^a .
\]
It tends to \(g^{ab}(N\partial_a M-M\partial_a N)\partial_b\chi\) on smooth data. Finite canonical commutators of the quadratic material energies give the Weyl-ordered current from that measured displacement exactly before oscillator-level truncation. Pairing each endpoint of an undirected bond with its own lapse and stiffness also cancels the mixed block. Separately averaging the lapses and stiffnesses before multiplying introduces a different operator, even though both prescriptions are positive for positive lapses and agree in uniform time.

On a conformal and shear register with a rotated anisotropic three-metric, actual single-route mixed signals ranged from \(0.595\) to \(5.876\). Pairing at the same site canceled them to within \(1.2\times10^{-13}\). The independently computed material current agreed within \(1.2\times10^{-14}\) in unsaturated oscillator states. Separate averaging generated a metric flip plus two-quanta transition of amplitude \(0.0056467844\); endpoint pairing gave \(1.1\times10^{-17}\). The identity allows entangled geometry–matter states. It assumes configuration-independent lapse labels and the unreduced tensor product. Compressing to a quantum constraint band can alter it. [Actual matrices and mesh refinement](scripts/tensor_york_quantum_mixed_ward.py)

## A curvature detector confined to two graph steps

A scalar diffusion generator provides a separate local measurement of the spatial potential. For a continuum diffusion \(L\), define \(\Gamma(f,g)=[L(fg)-fLg-gLf]/2\) and \(\Gamma_2(f,g)=[L\Gamma(f,g)-\Gamma(Lf,g)-\Gamma(f,Lg)]/2\). At one point use three independent centered rod coordinates and their six quadratic products, with half the diagonal squares. The matrix of \(\Gamma\) on the linear rods gives \(g^{-1}\). In these nine templates write the \(\Gamma_2\) matrix as
\[
 \begin{pmatrix}A&B\\ B^t&C\end{pmatrix}.
\]
For \(L=\Delta_g\) the Bochner identity gives a sum of a Hessian inner product and a Ricci inner product of gradients. The quadratic templates have zero gradient at the origin and their Hessians span all symmetric Hessians. Thus the Schur complement \(A-BC^{-1}B^t\) cancels the Hessian of each of the three linear rods, including in curved coordinates. Tracing the remainder against \(g\) gives \(R\). This procedure only uses scalar probes. [Diffusion-operator Ricci identity](https://arxiv.org/abs/1401.0687)

If the diffusion is reversible with density \(\mu\) and drift \(\nabla\Phi\), where \(\Phi=\log(\mu/\sqrt{\det g})\), the same calculation gives \(R-\Delta_g\Phi\). Adding \(L\Phi-\Gamma(\Phi,\Phi)\) recovers \(R\). In a finite rate experiment, the difference of \(\log\mu\) across an edge comes from the ratio of its forward and reverse rates. Differences of \(\log\sqrt{\det g}\) follow from the observed rod Gram matrices. No independent density normalization is needed. The finite experiment applies the generator twice and uses only two edge hops. A finite positive diffusion *time* would have a different support.

For a symmetric positive midpoint stencil and smooth uniformly elliptic families within the tested conductance chart, centered Taylor expansion gives second-order consistency of both the readout and its smeared variations with respect to smooth metric perturbations. On a nonuniform three-dimensional test the rms curvature error fell from \(0.02027\) at \(16^3\) sites to \(0.00930\) at \(24^3\). Omitting the density-drift correction left an error above \(0.42\). A single-site shear variation of the smeared energy approached \(0.34383017\), with values \(0.35628519\) and \(0.34958736\). This local instrument uses the specified nine test fields and their contraction. It is distinct from the finite-mass occupied-band susceptibility, whose tails can be measured directly. [Rate-only test and metric variation](scripts/tensor_scalar_heat_local_curvature.py) · [Finite-mass comparison](SPECTRAL_LAPSE_LOCALITY.md)

## Which scalar-curvature and momentum couplings the clocks permit

On a connected regular chart suppose the normal density is \(\sqrt q F(R,p)\), with \(p^{ij}=\pi^{ij}/\sqrt q\). Allow smooth mixing between the full symmetric momentum and \(R\), and require rotation invariance. No spatial momentum derivatives or extra curvature tensors enter this particular ansatz. Denote \(S=F_p-q^{-1}\operatorname{tr}(F_p)\) with indices raised using \(q\). Differentiation of the scalar curvature and integration by parts in the antisymmetrized bracket give the momentum current \(F_R\nabla_i S^{ij}-S^{ij}\nabla_iF_R\). The independent spatial translation requires this to equal \(-2\nabla_i p^{ij}\) on arbitrary metric and momentum jets.

At \(F_R=0\) the map on a momentum variation would have rank at most one instead of six. Put \(B=S/F_R\). Independently varying \(\nabla R\) gives \(B_R=0\), and varying a single spatial momentum derivative gives the full Jacobian \(D_pB=-2 F_R^{-2} I\) (choose each spatial derivative direction in turn to read all six tensor entries). A scalar multiple of the identity Jacobian on a six-dimensional open set is constant if the map has no cross derivatives: each diagonal derivative depends only on its own coordinate and they are equal everywhere. Since \(B_R=0\) the same constant applies at all nearby \(R\). Rotational invariance fixes the integration tensor to a multiple of the metric. Integrating gives
\[
 F=-bR+b^{-1}\!\left[\operatorname{tr}(p^2)-\tfrac12(\operatorname{tr}p)^2\right]
                     +\lambda\operatorname{tr}p+\Lambda,\qquad b\ne0 .
\]
The positive shear calibration fixes \(b>0\); a choice of volume phase shifts the trace-linear term and time reversal sets it to zero in a time-even readout. Requiring the current only on the zero set of the scalar constraint would allow nonlinear reparametrizations \(F=f(F_{\rm GR})\) with \(f(0)=0, f'(0)=1\). These tests have off-shell content. More general metric inputs admit other canonical momentum conventions, e.g. shifting it by the derivative of \(\int\sqrt q R\). This calculation is conditional on the physical choice of canonical momenta. [Geometrodynamical rigidity](https://arxiv.org/abs/1608.08236) · [Examples with reparametrized gravity Hamiltonians](https://arxiv.org/abs/1905.02000)

## A third clock distinguishes quantum ordering prescriptions

For site-local kinetic terms quadratic in the six geometry momenta and a multiplication curvature potential, position-lattice Weyl ordering gives the classical first Poisson bracket exactly as a quantum first-order half-density displacement. At different sites the kinetic terms commute, at the same site their lapse multiples commute, and quantum brackets with a multiplication operator have no higher odd momentum contractions. This property depends on the spatial regulator. [Earlier first-clock and Fourier tests](GRAVITY_FROM_CLOCK_CONSTRAINTS.md#22-position-lattice-quantum-lapse-commutator-on-all-six-metric-coordinates)

The next commutator tests a different statement. In fixed linear metric coordinates let the first symbol be \(X^A p_A\), let \(K^{AB}\) be the momentum Hessian of the kinetic term, and let \(L_s\) be the third lapse. The difference from Weyl ordering the *classical nested symbol* is exactly the multiplication operator
\[
 \frac{\hbar^2}{8}\sum_s L_s
       (\partial_{sA}\partial_{sB}X_s^C)(\partial_{sC}K_s^{AB}).
\]
For the centered three-dimensional Christoffel/Ricci potential \(-\sum_s a^3N_s\sqrt q\,R\) and \(K(q)P=(2qPq-\operatorname{tr}(qP)q)/(a^3\sqrt q)\), its flat-background value for profiles varying only along \(z\) is
\[
 \frac{\hbar^2}{8a^5}\sum_s L_s
 \left[\frac{131}{16}(W_{s,s+2}+W_{s,s-2})
       -\frac{31}{8}(W_{s,s+1}+W_{s,s-1})\right],
 \qquad W_{s,j}=M_sN_j-N_s M_j .
\]
This includes derivatives in all six metric components in each cell. Exact arithmetic gives the two coefficients, checked independently against direct three-dimensional Ricci on finite-amplitude site deformations. For \(N=1,M=L=1+\eta\cos(kz)\), with fixed nonzero \(k,\eta\), the correction per unit coordinate volume grows as \(a^{-6}\). An onsite scalar ordering counterterm can adjust the coefficient at distance two at flat metric. Tuning it to cancel \(k=1\) leaves an \(a^{-4}\) discrepancy at \(k=2\). The term scales as \(s^{-5/2}\) under constant metric rescaling \(q\to sq\), so it is not a common phase for different volumes.

The cyclic sum still vanishes. The comparison is between two specified orderings, in fixed metric coordinates; the Weyl symbol of the target changes under nonlinear reparametrization. A nonzero contact on flat classical data does not by itself establish a surviving anomaly on bounded-energy physical states. Quantizing the third clock and its independently measured spatial action on such states remains open. [Symbolic six-component contraction and independent tests](scripts/tensor_adm_nested_weyl.py)
