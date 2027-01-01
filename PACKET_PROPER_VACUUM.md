# Do independent proper clocks select a coarse rod vacuum?

Independent clocks on two original daughter registers produce a definite correction to the Gaussian rod state. The correction repairs the first inverse-volume domain test. If one first fixes the pooled rods and then clocks a common relative pin, the two clocks have incompatible zero states. Giving an unconfined parent rod a positive kinetic energy exposes a further obstruction: the exact low energies of the model escape the entire family of conditional fast vacua.

Here a proper clock is the positive sandwich \(D^{-1/2}H D^{-1/2}\) of a bounded native fast pin. Applying this prescription to the fast pin is a microscopic model choice. The results below concern that choice at finite action quantum. They do not assume the signed gravitational kinetic operator is a positive fast pin. Work with enough observed rod tags to define each matrix; the count-conditioned original spatial means are Gaussian. If a microscopic implementation retains incomplete patterns, it must separately specify its volume reading there. Use unsigned physical volume \(|\det A|\) on the unrestricted Cartesian register. Statements restricted to the two-positive outcomes are explicitly conditioned after preparation. [Original conditional rod laws](PACKET_ORDERING_SUBDIVISION.md)

## Apply each clock on its own daughter first

Let \(H_i\ge0\) have a simple zero state \(\Omega_i\), gap \(\Delta_i>0\) and finite upper bound. This includes a finite sum of independent positive pins. Put \(M_i=|\det A_i|^{-1/2}\). Define the clock by the form \(\|H_i^{1/2}M_i\psi\|^2\) on the domain of \(M_i\). Its unique normalized zero ray is
\[
 \Phi_i=\frac{\sqrt{|\det A_i|}\,\Omega_i}
                {\|\sqrt{|\det A_i|}\,\Omega_i\|}.
\]
The Gaussian moments make the denominator finite. A zero of the form must satisfy \(M_i\psi=c\Omega_i\); this also proves uniqueness. The form is closed: the gap controls \(g=(I-|\Omega_i\rangle\langle\Omega_i|)M_i\psi\). Testing \(M_i\psi=c\Omega_i+g\) against any fixed vector \(u\) in the multiplier domain with \(\langle u,\Omega_i\rangle\ne0\) bounds \(|c|\) by a constant times \(\|\psi\|+\|g\|\). This gives equivalence to the closed graph norm of \(M_i\).

The sum of the two independent daughter clocks has the exact product zero ray \(\Phi_L\otimes\Phi_R\) at fixed true background coframe. Arbitrary positive scalar lapse values at the two daughters leave this ray invariant. Even for one daughter at each fixed background the gap is zero. Infinitely many disjoint test packets at increasing physical volumes have energy at most \(\|H_i\|/\inf|\det A_i|\) on their supports.

Write \(C=(A_L+A_R)/2,\ X=(A_L-A_R)/2,\ D_\pm=\det(C\pm X)\). For equal true rods and independent equal-variance observations, the raw pooled and difference variables are independent and \(X\) has independent \({\cal N}(0,\sigma^2)\) entries. The *predicted* corrected probability of \(C\) is proportional to its raw probability times
\[
 Z(C)=\mathbb E_X|D_+D_-|.
\]
Its conditional difference density is proportional to \(|D_+D_-|\exp(-\|X\|_F^2/(2\sigma^2))\). On positive outcomes replace the absolute product by \(D_+D_-\mathbf1_{D_+,D_->0}\) in these expressions. The signed comparison is an exact polynomial:
\[
 \mathbb E_X D_+D_-=(\det C)^2-\sigma^2\|\operatorname{cof}C\|_F^2
                  +2\sigma^4\|C\|_F^2-6\sigma^6 .
\]
Indeed \(D_\pm=d\pm (\operatorname{cof}C):X+C:\operatorname{cof}X\pm\det X\). Those three determinant terms belong to distinct centered Gaussian chaoses, with the variances displayed above. On compact positive nonsingular \(C\), the unsigned and two-positive answers differ from this polynomial by exponentially small errors at small \(\sigma\): a sign change requires a Gaussian deviation at least the least singular value, and Gaussian polynomial moments control the tail.

At fixed nonsingular \(C\), on the two-positive branch the corrected individual negative moment \(\mathbb E D_+^{-s}\) is finite precisely for \(0\le s<2\). The corrected additive-volume moment \(\mathbb E(D_++D_-)^{-s}\) is finite precisely for \(0\le s<4\). For the first upper bound, the new numerator is \(D_+^{1-s}D_-\); apply Hölder with a raw negative power smaller than one and use the finite Gaussian polynomial moments. Crossing a regular single determinant zero with its partner positive gives the matching divergence. For the second upper bound use \(D_+D_-\le(D_++D_-)^2/4\) and the raw sum threshold two. Near an independent joint zero the new transverse integral is proportional to \(\int uv(u+v)^{-s}\,du\,dv\) in the positive quadrant, giving divergence at four. Thus the individual \(D_i^{-1/2}\) multiplier has a vector on this corrected state; the individual \(D_i^{-1}\) multiplier still fails. Compression of an unreprepared full-domain Gaussian pin to the strictly positive orientation branch would remove its original exact zero ray. That is a different microscopic boundary condition.

## Fix the pooled rods before clocking a shared difference pin

Freeze \(C\) at a positive nonsingular value. Give \(X\) its normalized even Gaussian \(\chi\) on \(D_\pm>0\). Grant the common relative pin \(P^\perp=I-|\chi\rangle\langle\chi|\) this exact zero state. With \(w_\pm=1/D_\pm,\ W=w_++w_-\), the independent-clock sum on this *single* difference degree of freedom has form
\[
 q_C(\psi)=\Delta\sum_{\pm}\|P^\perp \sqrt{w_\pm}\psi\|^2,\qquad
 \Delta\kappa_C\langle W\rangle_\psi
 \le q_C(\psi)\le\Delta\langle W\rangle_\psi .
\]
To obtain the lower bound, sandwich \(I-\sum |u_\pm\chi\rangle\langle u_\pm\chi|\) by \(\sqrt W\), with \(u_\pm=\sqrt{w_\pm/W}\). Its nontrivial two-dimensional Gram matrix has equal diagonals \(1/2\) and off-diagonal \(m=\mathbb E_\chi\sqrt{D_+D_-}/(D_++D_-)\). The optimal constant in the weighted inequality is
\[
 \kappa_C=\tfrac12-m
 =\tfrac12\!\left[1-\mathbb E_\chi\operatorname{sech}
             \big(\tfrac12\log(D_+/D_-)\big)\right]>0.
\]
Strict positivity follows since \(D_+/D_-\) varies over the support. The bounded Gram operator gives the optimal constant by density of the range of \(\sqrt W\). The bounds also give a closed form on the common multiplier domain. At small noise, \(\log(D_+/D_-)=2\operatorname{tr}(C^{-1}X)+O(\|X\|^3)\) near zero. A Gaussian tail estimate away from that neighborhood gives \(\kappa_C=\sigma^2\|C^{-1}\|_F^2/4+O(\sigma^4)\).

The infimum of \(q_C\) is zero and is not an eigenvalue. To see the escape at this same fixed \(C\), take a unit rank-two three-dimensional rotation generator \(J\) with eigenvalues \(0,\pm i\). On the connected path \(X=tCJ\) both determinants equal \((\det C)(1+t^2)\). On fixed sufficiently small balls around these points the two volumes are still at least \(c_C t^2\) at large \(t\). For example, the least singular value of \(I\pm tJ\) is one and the top two grow as \(\sqrt{1+t^2}\); singular-value perturbation controls a whole ball after premultiplication by \(C^{-1}\). Normalized states on disjoint balls give infinitely many orthogonal low-energy trial states by the upper form bound. A zero eigenvector is excluded by the lower bound and \(W>0\). The escape is visible in the daughter volumes even though the pooled Cartesian coframe is fixed.

Fixing the **additive** daughter volume \(D_++D_-\le V_{\max}\) would give \(W\ge4/V_{\max}\), hence a strictly positive energy floor here. If both daughter coframes themselves are constrained to be symmetric positive definite with their midpoint \(C\), log-determinant concavity gives \(W\ge2/\det C\). Those restrictions change the allowed states. Conditioning the actual zero ray after independent daughter clocks, as in the preceding calculation, also changes the operation: the two independent pins do not act as the same relative projection after fixing \(C\).

## Unfreezing the background and testing the fast-vacuum approximation

Now let the true Cartesian coframe \(E\) itself be a quantum coordinate with bare positive inertia \(-\hbar^2\Delta_E/(2I)\), \(0<I<\infty\). At finite microscopic cutoff suppose the daughter fast pins are uniformly bounded in \(E\), as conjugate rank-one pins are, and the only other energy terms are their positive proper sandwiches. The exact full Hamiltonian, defined by its positive form, has infimum zero and no normalizable ground on unconfined coframes. Tensor a slowly varying normalized \(E\) wavefunction of width \(R\) with fast daughter packets supported near arbitrarily large positive volumes. The slow kinetic cost is \(O(R^{-2})\). The fast cost goes to zero by the uniform pin norm bound divided by those volumes, independent of the slow wavefunction. Conversely a zero form vector would have zero \(E\) gradient, incompatible with a nonzero square-integrable wavefunction on this infinite-volume domain. One may take the broad boxes inside \(GL^+(3)\) if desired. The argument concerns the specified positive slow inertia and proper weights; additional confining dynamics or a gravitational constraint need separate treatment.

The error of a natural adiabatic reduction has a quantitative lower bound in the same model. For one daughter with identical variance \(s^2\) in its nine Cartesian means, its exact conditional fast vacuum has real wavefunction
\(\Phi_E(A)\propto\sqrt{|\det A|}\exp[-\|A-E\|_F^2/(4s^2)]\).
Its quantum metric in the slow coframe is
\[
 g_{\alpha\beta}(E)=\operatorname{Cov}_{\Phi_E}(A_\alpha,A_\beta)/(4s^4),
 \qquad \operatorname{tr}g(E)\ge 3/(2s^2).
\]
This follows by differentiating the normalized exponential family. For the bound, condition one row on the other two. The extra absolute determinant depends only on its projection onto their normal. The two tangential components still have independent variance \(s^2\). Sum their conditional variances over all three rows and apply total covariance. On the positive orientation branch the same conditional tangential lower bound holds. At \(E=0\), Gaussian radial integration gives \(\mathbb E\|A\|^2=12s^2\) because the absolute determinant is homogeneous of degree three. At \(E=tI\), \(t\to\infty\), \(s^2\operatorname{tr}g\) tends to \(9/4\).

Consequently every normalized wavefunction of the form \(\varphi(E)\Phi_E\) has positive kinetic energy at least \(3\hbar^2/(4Is^2)\), even though the exact unrestricted infimum is zero. The Berry cross term vanishes for the real normalized fast state; the positive trace term doubles for two independent daughters following the same \(E\). This is a direct variational test. Integrating out the fast modes by retaining only the conditional exact vacua fails to recover the low-energy sector of this unconfined microscopic model, irrespective of the size of the original finite pin gap.

The [finite matrix, determinant and metric checks](scripts/tensor_packet_proper_vacuum.py) include a fixed-coframe relative-clock sequence with energies \(0.39340,\ 0.03895,\ 0.00246\) at rotation parameters \(3,10,40\). The exact coefficient of the weighted lower bound is \(0.0533115\) on that quadrature. The corrected single-daughter inverse integral stayed finite on a regular transverse slice, while the next negative moment diverged logarithmically. Three sampled reference coframes gave \(s^2\operatorname{tr}g=2.993,\ 2.209,\ 2.245\), above the universal bound \(1.5\).

## Confining the slow rods still leaves the fast-volume escape

Let \(K\) be any semibounded slow Hamiltonian on the coframe register, with lower spectral edge \(e_0\). The daughter observations remain independent Cartesian registers with unbounded physical volumes. At each coframe \(E\), let \(F(E)\) be the sum of the independent proper pin forms above, with a finite number of uniformly bounded, unclocked positive pins. The positive form sum, relative to \(e_0\), satisfies
\[
 \inf\sigma\!\left(K\otimes I+F\right)=e_0 .
\]
Positivity gives the lower bound. For every normalized slow trial state, take a tensor factor supported where every daughter volume exceeds \(L\). The fast contribution is at most \(L^{-1}\sum_i\sup_E\|H_i(E)\|\). Sending \(L\) to infinity and then taking a slow minimizing sequence proves equality. Disjoint supported packets give as many orthogonal low-energy trial states as desired.

Suppose \(K\) has a simple ground \(\varphi\). Equality in the slow bound forces any full ground to be a product \(\varphi\otimes\chi\). Equality in the fast bound then requires \(\chi\) to equal the conditional fast ground ray for almost every \(E\) with \(\varphi(E)\ne0\). For two distinct coframes the ratio of their corrected Gaussian amplitudes contains the nonconstant exponential of a linear functional of the observed rods. Their rays therefore differ. If the slow ground samples more than one coframe in this sense, the full spectral bottom is continuous even in a compact slow box or a confining slow potential. If \(K\) already has no ground, equality in the slow bound is itself impossible.

The finite checker restricts the slow register to two coframes, with exchange matrix \(\left(\begin{smallmatrix}1/2&-1/2\\-1/2&1/2\end{smallmatrix}\right)\), and diagonal observed rods \(\operatorname{diag}(D,1,1)\). Increasing the largest allowed fast volume from \(20\) to \(80\) to \(320\) reduces the exact full bottom from \(0.05\) to \(0.0125\) to \(0.003125\). Restricting to the two corrected Gaussian rays gives \(0.4848894\) throughout, from their exact overlap. The escaping coordinate is the microscopic observed volume. Bounding the slow geometry alone cannot prevent that escape in this parent.

## A threshold for reversible microscopic rod dynamics

One can change this outcome while preserving exactly the same conditional Gaussian for every true coframe. Measure Cartesian rod entries in fixed microscopic units, put \(r=\|A\|_F\), and choose the native reversible generator with quadratic form
\[
 Q_E=\nabla_A+(A-E)/(2s^2),\qquad
 h_{p,E}[u]=\int (1+r^2)^{p/2}|Q_Eu|^2\,d^9 A,\qquad p\ge0 .
\]
The coefficient sets the rate of stochastic relaxation of a displaced rod. It is new microscopic dynamics. All these generators have the same unclocked vacuum, since \(Q_E\Omega_E=0\). Writing the proper-clock state as \(\psi=\sqrt{|\det A|}\,u\) gives the same form \(h_{p,E}[u]\) in the Hilbert norm \(\int|\det A||u|^2\,d^9A\). Take the closure from smooth compactly supported \(u\) across the determinant-zero surface. It retains the same corrected zero ray for every \(p\).

For each fixed \(E\) and \(s>0\), the lower edge of the essential spectrum of the proper clock is
\[
 \inf\sigma_{\rm ess}=
 \begin{cases}
    0,&0\le p<1,\\[2pt]
    3\sqrt3/(4s^4),&p=1,\\[2pt]
    +\infty,&p>1 .
 \end{cases}
\]
Here \(+\infty\) denotes compact resolvent. To prove the claim put \(m=(1+r^2)^{p/2}\). Integration by parts yields \(h_{p,E}=\int(m|\nabla u|^2+V_{p,E}|u|^2)\), where
\[
 V_{p,E}=\frac{m|A-E|^2}{4s^4}
          -\frac{9m+\nabla m\cdot(A-E)}{2s^2}
        =\frac{r^{p+2}}{4s^4}(1+O(r^{-1})).
\]
The asymptotic is uniform for bounded \(E\). The raw form dominates the ordinary Gaussian oscillator, with gap \(1/s^2\) on the orthogonal complement of \(\Omega_E\) in unweighted \(L^2\). The missing scalar component is controlled by testing \(u\) against a smooth compactly supported function away from \(\det A=0\) with nonzero overlap with \(\Omega_E\), using Cauchy–Schwarz in the physical weighted norm. Thus a bound on the physical norm and the form controls the unweighted \(L^2\) norm. The potential expansion now controls the local \(H^1\) norm, so compactness on each fixed ball follows from Rellich. These bounds also ensure that the form closure defines a self-adjoint generator.

The singular-value inequality \(|\det A|\le r^3/(3\sqrt3)\) is saturated by \(A=tI\). If \(p>1\), the physical norm outside \(r>R\) of a form-bounded sequence is \(O(R^{1-p})\) in norm squared. This proves global compactness. At \(p=1\), the exterior potential is at least \([3\sqrt3/(4s^4)-o(1)]|\det A|\). A normalized weakly null, form-bounded sequence has unweighted \(L^2\) norm tending to zero on each fixed ball by local compactness and \(|\det A|>0\) almost everywhere. The potential bound gives the claimed lower essential edge. For the matching upper estimate at \(p=1\), take disjoint fixed-width smooth bumps in \(u\) centered on \(A=tI\). Their physical norms squared grow as \(t^3\) before normalization, their derivative cost is \(O(t^p)\), and the leading potential-to-norm ratio is \(3^{1+p/2}t^{p-1}/(4s^4)\). This also proves zero essential edge for \(p<1\). In particular, even an ordinary *unbounded* constant-mobility Gaussian oscillator cannot suppress the escape.

There is a corresponding positive existence result. On any finite set of slow coframes, couple the clocked \(p>1\) fast generators by a finite Hermitian slow Hamiltonian \(K\). The finite direct sum has compact resolvent, a property preserved by \(K\otimes I\). Its spectral bottom is an actual normalizable joint vacuum. If \(K\) has a simple ground supported on distinct coframes, its energy is strictly above \(\inf\sigma(K)\) by the product-state argument above. The same compactness holds on a bounded Lipschitz slow box with an ordinary positive Laplacian and bounded potential. The preceding fast bounds are uniform there. On bounded fast regions, joint compactness follows by combining slow \(H^1\) compactness for \(\psi\) with the compact fast map \(u\mapsto\sqrt{|\det A|}\,u\) from \(H^1\) on a ball to \(L^2\) there. For instance, approximate each map by finite-rank projections in its own coordinate and use the uniform bounds for the product projection. The exterior fast norm then tends uniformly to zero. This proves existence for these confined slow dynamics. Selecting the mobility exponent, removing slow confinement, and deriving gravitational constraints require further microscopic input.

In nine Cartesian coordinates the checker evaluates the exact Gaussian translation trial quotient by deterministic-seed sampling. For \(s=.65\) the critical \(p=1\) limit is \(7.27727\) to five decimals. Centers \(A=16I,64I\) gave \(7.29788,7.27854\), while \(p=0\) energies fell from \(0.26259\) to \(0.06565\). A separate finite radial restriction \(A=xI\) couples two true slow coframes through exchange and uses nearest-neighbor reversible gradients annihilating both native Gaussian targets at their respective coframes. For growing mobility \(1+x^2\), increasing the outer cutoff from \(x=5.55\) to \(16.05\) gave the same joint bottom \(0.03097603\) to the reported digits.

## A single common scale update suffices

There is a directional microscopic version of the preceding result. Start from the constant-mobility Gaussian form and add a finite number of fixed affine update generators \(V_\nu(A)=T_\nu A\), at fixed positive rates \(c_\nu\):
\[
 h_{\rm aff}[u]=\int\!\left(|Q_Eu|^2+
             \sum_\nu c_\nu\,|(T_\nu A):Q_Eu|^2\right)d^9 A .
\]
Every term still kills exactly the native Gaussian. Such a generator changes all observed rods coherently by the same infinitesimal matrix. Suppose first that each \(\operatorname{tr}T_\nu=0\), as for every volume-preserving linear transformation. Test on translates of one smooth compact bump centered on \(A=tI\). The only possible \(t^2u\) term in \((T_\nu A):Q_Eu\) has coefficient \(\operatorname{tr}T_\nu/(2s^2)\). Its cancellation leaves total numerator \(O(t^2)\) against physical norm squared of order \(t^3\). Separated bumps therefore put zero in the essential spectrum, even if all eight generators of \(\mathfrak{sl}(3)\) act at finite positive rates and the true coframe ranges in a bounded set. The confined-slow escape argument applies verbatim.

Adding just one \(T=I\) with fixed \(c>0\) gives compact resolvent for each fixed true coframe. Write \(b=(A-E)/(2s^2)\). Integration by parts now gives positive derivative form with tensor \(I+c|A\rangle\langle A|\), and potential
\[
 |b|^2+c(A:b)^2-\nabla_A\cdot[b+c(A:b)A].
\]
Its leading term is \(cr^4/(4s^4)\) and the divergence correction is \(O(r^2)\), uniformly for bounded \(E\). The local compactness and exterior norm argument above applies with the same \(1/R\) tail estimate. Further positive affine updates preserve compactness through the form inequality. Thus an additive Gaussian oscillator supplemented by one random common fractional dilation of the rods has a normalizable joint ground when the slow sector is confined. The scale-changing update and the slow geometry dynamics still need a microscopic origin.

For the same nine-coordinate trial centered at \(tI\), eight orthonormal traceless updates gave Rayleigh quotients \(0.55796,0.13949\) at \(t=16,64\). The single unit-norm dilation \(I/\sqrt3\) gave \(67.52,268.97\) there. The formal trace cancellation and quartic lower bound establish the two spectral conclusions independently of these sampled quotients.

## Rotation excitations produced by a radiative clock

Take the flat \(2\pi\)-periodic one-coordinate sector of the [compact spatial detector](FOUR_SPIN_CROSSED_EXCHANGE_KINETIC.md#local-clocks-acting-on-the-radiative-ground-state). Write \(a=2\pi/n\), and use independently prepared nine-coordinate rotation oscillators at the vertices, with the positive square root of the conditional bosonic covariance as the identification through shear variations. The fermionic ground occupation is carried with the conditional pin. Weight unit-lapse levels externally by \(aN_j\). The following is a subspace norm of the *quadratic strain Hessian* acting on the joint rotation and radiative vacua. The physical smearing and derivatives are taken before projection onto outgoing particles.

For diagonal strain \(e_j=\operatorname{diag}(E_j,G_j,1)\), \(E_j=e^{s_j}\), \(G_j=e^{-s_j}\), the dimensionless outgoing transverse mean rotations are exactly \(A_j=E_j-E_{j-1}\) around the second internal axis and \(B_j=-(G_j-G_{j-1})\) around the first. The longitudinal mean rotation vanishes. Write \(x_j=(r_1)_2-\mathbb E(r_1)_2\), \(\sigma^2=\hbar/(2\lambda)\). The conditional force matrix restricted to the pair \((r_1)_2,(r_2)_1\) is minus the swap, independently of \(s\). Consequently \(x_j\) is a real independent Gaussian of variance \(\sigma^2\) in the transported coordinates and \(x_j/\sigma\) acting on the vacuum is a normalized one-quantum state at site \(j\).

In the \(zx\) ring the mean compact angle is \(\theta=A_{j+1}-A_j\). The leading exact scaled level for a complementary rod of length \(g\) is
\[
 F_g(\theta)=e^{-(1+g^2)(1-\cos(\theta/2))}
                   \sin\!\big(2g\sin(\theta/2)\big),\qquad
 F_1(\theta)=\theta-11\theta^3/24+O(\theta^5).
\]
This follows from the signed tagged lower level by multiplying its density by \(a^2\); its separated-level mixing correction is \(O(a^3)\) with bounded control derivatives. A fluctuation \(x\) shifts \(\theta\) by \(a(x_{j+1}-x_j)\). In the \(xy\) group commutator the leading term in the same measured \(x_j\) is \(-B_j x_j\) in the integrated lattice sum. The axial component has no cubic term for two fixed perpendicular transverse axes. At unit lapse \(\sum_j[-B_j x_j+G_j(x_{j+1}-x_j)]=0\) by periodic summation. The \(yz\) ring has no \(x_j\) at this order. Thus, writing \(p_j=s_{j+1}-2s_j+s_{j-1}\), the integrated quadratic coefficient with one fast \(x\) is
\[
 -\frac{11}{8}\sum_j p_j^2(x_{j+1}-x_j)
\]
up to a remainder with \(O(a^2)\) local coefficients. The compact-return cubic is essential here.

To control the full Gaussian projection, apply integration by parts to each selected \(x_j\) in each scaled true level. For a smooth dimensionless level \(F\), the regression coefficient is \(a\partial_xF\) at the mean plus \(O(a^3)\). In fact the first averaged Taylor correction to the derivative vanishes by centered Gaussian symmetry. The bound still holds after two strain derivatives using fixed white noises. The mean's dimensionless control derivatives are bounded on a fixed finite stencil, the widths are smooth near flat coframes and all required Gaussian moments exist. The prefactor in the integrated energy is \(a^{-1}\). This proves the stated \(O(a^2)\) coefficient bound also for the unaveraged operator in the specified outgoing Hermite subspace. The flat wave variance of \(s_j\) is \(O(\log n)\). Orthogonality of the \(x_j\) therefore bounds the norm of the remainder on the vacuum by \(O(\sqrt n\,a^2\log n)\).

For the unit-lapse mean-link wave vacuum write \(\phi=\sqrt2s\), \([\phi_j,P_k]=i\hbar\delta_{jk}/a\), and exclude the zero mode. The three covariances \(C_h=\langle p_jp_{j+h}\rangle\) are given by
\[
 C_h={2\hbar\over n}\sum_k{|\sin(ak/2)|^3\cos(hak)
                          \over\sqrt{1+\eta_s d_k^2}},
 \quad (C_0,C_1,C_2)\longrightarrow{8\hbar\over\pi}(1/3,-1/5,1/35).
\]
Project onto one \(x\) excitation and exactly two plus-polarization wave quanta. Wick's identity gives \(\operatorname{Cov}(p_j^2,p_{j+h}^2)=2C_h^2\). For unit lapse the resulting norm divided by \(\sqrt n\) tends to \((11\sigma/8)\sqrt F\), with \(C_h\) in this table evaluated at their limits.

| Readout and centered fast register under reflection | \(F\) |
|---|---|
| Outgoing only | \(4(C_0^2-C_1^2)\) |
| Reflection average with \(x^-_j=x^+_j\) | \(3C_0^2-4C_1^2+C_2^2\) |
| Reflection average with \(x^-_j=-x^+_j\) | \(C_0^2-C_2^2\) |
| Reflection average with independent fast registers | \(2(C_0^2-C_1^2)\) |

The reflected arm is evaluated in reversed site order, with its own correct conditional **mean**. Its leading term therefore contains \(x^-_{j-1}-x^-_j\). For a smooth external lapse all four limits acquire the factor \([(2\pi)^{-1}\int N^2]^{1/2}\) in the norm. Differences in neighboring weights in the summation by parts contribute at most \(O(a\sqrt n\log n)\). The leading norms are unchanged if one uses the conditional-mean Hessian with the proved uniform frequency bound \(\Omega_k=|d_k|I+O(a)\). In that case project onto the two-particle space generated by the real Gaussian residual \(s-\mathbb E[s\mid t]\), orthogonal to the entire cross-polarization field \(t\). Only the \(s^2\) coefficient contributes. The residual's spectral covariance is proportional to \(1/(\Omega_k)_{++}\) by the Gaussian precision identity, giving the same three limits. Its two-particle vectors can be used as tests irrespective of whether they are energy eigenvectors.

This gives a lower bound on the full instantaneous off-band norm for each of the four detector choices. It is compatible with a vanishing single-clock off-band response on a *frozen* smooth coframe, since the radiative vacuum supplies cutoff-scale pairs. A fifth choice shares the centered transverse fluctuation across a face, \(x^-_j=x^+_{j+1}\). Its first difference cancels the outgoing one exactly at unit lapse in this channel. The preparation of the reflected registers is therefore part of the microscopic question. A bound on this projection alone leaves other outgoing sectors and finite-time evolution open.

At \(\hbar=1,\lambda=1.2\) the four coefficients are \(1.20541,0.94319,0.75061,0.85236\). A separate derivative of the actual compact levels gave \(-14.10225,-14.49435,-14.59406\) on a fixed seven-site stencil at \(a=.12,.06,.03\), respectively, against the predicted \(-14.62735\). The derivative includes the full Gaussian distribution and s-dependent covariance of the true vertex pins. The stencil test varies the spacing to resolve the analytic coefficients; the independent vacuum sum varies the physical cutoff on the fixed circle. [Executable calculation](scripts/tensor_packet_rotation_offband.py)

### A single low-frequency fast excitation with both radiative fields in vacuum

A different Hermite component keeps its physical Bohr frequency as the lattice refines. Select the uniform one-quantum readout of the fast coordinate \(w=(\delta r_1)_3\), namely \(n^{-1/2}\sum_jw_j/\sigma\) on the flat pin vacuum. Use unit lapse and the product radiative vacuum of the uniform mean-port quadratic Hamiltonian. For a spatially uniform unit displacement in its *whitened* direction (normalized to physical displacement one at flat coframe), the part of the outgoing integrated Hessian diagonal in polarization is
\[
 {1\over2}\sum_j(s_j-s_{j-1})^2+
 {1\over8}\sum_j(t_{j+1}-2t_j+t_{j-1})^2
\]
to the accuracy of \(O(a^2)\) local coefficient errors established above. Mixed \(st\) terms have zero vacuum contraction in this product state.

Here are the terms that distinguish the polarizations. The transverse \(xy\) group commutator has rotation logarithm \(A\times B+(A+B)\times(A\times B)/2\) through cubic order. The background \(A,B\) are transverse, perpendicular to linear order in either pure polarization, with equal linearized magnitudes \(|\delta^-s|\) or \(|\delta^-t|\) (using undivided differences). A longitudinal increment in \(A\) gives \(+|B|^2/2\) to the axial cubic. For pure \(s\), the other rings have no quadratic term in this increment. For pure \(t\), write the transverse coframe \(E=\exp(t\sigma_x)\) with \(\sigma_x=\left(\begin{smallmatrix}0&1\\1&0\end{smallmatrix}\right)\). The absolute force matrix on the two longitudinal coordinates \((r_1)_3,(r_2)_3\) is \(E^{-1}\). Their whitened uniform increment in physical coordinates thus equals \(E^{1/2}(1,0)^T=(\cosh(t/2),\sinh(t/2))^T\) sitewise. To first order the mean of \(B_j\) is \(\delta^-t_j\) around internal axis 2. The \(yz\) ring has second logarithm \(-B_j\times B_{j+1}/2\); its incremental axial contraction adds
\[
 \tfrac14\sum_j[t_j(t_{j+1}-t_j)-t_{j+1}(t_j-t_{j-1})]
 =\tfrac14\sum_j(t_{j-1}t_{j+1}-t_j^2).
\]
The \(zx\) second logarithm is linear or higher than quadratic under this increment. In detail \(A_{j,1}=-\delta^-\sinh t_j\) is odd, \(A_{j,2}=\delta^-\cosh t_j\) is even and starts at degree two, the complementary rod is \((\sinh t,\cosh t,0)\), and the increment in \(A_{j,3}\) is even. Its contracted second logarithm has no degree-two term. The nested cubic terms with one longitudinal and two transverse controls point along axis 3, orthogonal to both complementary transverse rods. The nonlinear scalar return of a single transverse-axis ring also gives no degree-two contribution for this perpendicular increment. Adding the \(xy\) and \(yz\) terms gives the indicated second-difference square for \(t\).

The vacuum variance of \(s_j-s_{j-1}\) tends to \(\hbar/\pi\), while that of the undivided second difference of \(t\) tends to \(8\hbar/(3\pi)\). Consequently the matrix element from joint vacuum to the normalized uniform \(w\) excitation, with *zero* outgoing wave quanta, obeys
\[
 {1\over\sqrt n}\langle 1_{w,0};0_{\rm wave}|
                    H^{(2)}_{\rm out}|0;0_{\rm wave}\rangle
     \longrightarrow {5\sigma\hbar\over6\pi}.
\]
Taking the Gaussian expectation of the radiation before reading the fast excitation retains this contribution. Subtracting a scalar vacuum energy leaves it unchanged. Exchanging the two longitudinal fast coordinates reverses the sign by the oriented transverse plaquette. Sharing uniform increments with the same sign across the reflected arm retains the matrix element. Independent arms give orthogonal excited outputs and a net norm factor \(1/\sqrt2\). A sign-reversed sharing cancels this uniform component.

On the *decoupled* wave-plus-pin reference Hamiltonian the output has one fast excitation with Bohr frequency \(\lambda\). A prescribed finite-time pulse with integrable envelope \(f(t)\) therefore multiplies this first-order transition amplitude by \(\widehat f(\lambda)/\hbar\) in magnitude. The coefficient still grows as \(\sqrt n\) if that Fourier component is nonzero. This perturbative statement gives neither a divergence of the exact transition probability at fixed coupling nor a prohibition on engineering a different pulse or detector.

One possible reflected implementation shares the face-shifted centered white rotation matrices by \(\xi_j^-=S\xi_{j+1}^+S\), \(S=\operatorname{diag}(1,1,-1)\), with the pin means and covariance maps used separately on each arm. This is an orthogonal identification and preserves the flat covariance. It gives the positive shifted sharing for the \(x\) pair channel and negative sharing for the uniform \(w\) contact. Both leading projections exhibited here cancel. The prescription uses neighboring registers; on the evidence here no conclusion follows for all remaining channels.

For \(\hbar=1,\lambda=1.2\) the uniform-contact limit is \(0.17122346\). At \(a=.03\), for two Fourier probes on 13 sites, the actual full-Gaussian longitudinal response in the cross polarization was \(0.6087460\) and \(9.9316867\), with leading predictions \(0.6063462\) and \(9.9361920\). Both registered plus probes and the zero-spread derivatives were also checked. [Native compact-level and oscillator checks](scripts/tensor_packet_rotation_offband.py)

### Displaced pins in the vacuum-compressed linear model

Two further uniform forces act on \(C=(\delta r_3)_{1,2}\). In the \(yz\) ring, the third-direction link conjugates \(B_{j+1}\) to \(B_{j+1}+C_j\times B_{j+1}\) to first order. The nested contribution to the transverse return through quadratic strain order includes \(-B_j\times(C_j\times B_{j+1})/2\). In the pure cross strain \(B_j=(0,d_j,0)+O(t^2)\) with \(d_j=t_j-t_{j-1}\). A uniform \(C_1\) thus gives \(-\sum_jd_jd_{j+1}/2\). The \(zx\) ring gives the opposite coefficient for \(C_2\). Both coefficients vanish on the plus strain. The covariance \(K_h=\langle d_jd_{j+h}\rangle\) tends to \(\hbar/[\pi(1-4h^2)]\), including \(K_1=-\hbar/(3\pi)\).

For completeness the other five uniform components have zero leading contraction. For a pure polarization the longitudinal mean rotation vanishes. The linear link differences and the variation of the local transverse group commutator through quadratic link degree cancel by the transverse components of the exact pin equation \(J+M\bar r=0\). This also cancels the coframe variation of an in-plane control width in those terms. In the two derivative rings the second logarithm of transverse controls points along axis 3. In their third logarithm a common constant transverse increment \(U\) in a single ring with collinear linearized angles \(b_jv,b_{j+1}v\) contributes a multiple of \((b_j^2-b_{j+1}^2)U_\perp\), whose uniform sum vanishes. The axial cubic of the \(xy\) commutator also has no sensitivity to a transverse increment when both mean angles are transverse. Finally a \(C_3\) increment has zero transverse contracted second logarithm for pure plus. For pure cross it is proportional to \(e_1\cdot(-\hat z\times B')+e_2\cdot(\hat z\times A')=0\), where \(A'=(-\delta^-\sinh t,\delta^-\cosh t,0)\) and \(B'=(-\delta^-\cosh t,\delta^-\sinh t,0)\) at the succeeding vertex. Its nested logarithms through this order point along axis 3. Mixed polarizations have vanishing vacuum expectation in the stated reference.

Consequently the outgoing uniform force per site at leading order is
\[
 f={\hbar\over6\pi}
 \begin{pmatrix}0&0&5\\0&0&-5\\1&-1&0\end{pmatrix}.
\]
Let \(g\) multiply this interaction. Freeze the waves in their reference vacuum and retain only the linear fast force. Since all four affected coordinate oscillators have unit mass and frequency \(\lambda\), completing the square gives \(\langle\delta r_{iA}\rangle=-g f_{iA}/\lambda^2\). For the cutoff force \(f^{(n)}\) of this compression the **exact** ground fidelity relative to the original product Gaussian is
\[
 |\langle\Omega_{\rm pin}|\Omega_{\rm disp}\rangle|^2
 =\exp\!\left[-{n g^2\over 4\sigma^2\lambda^4}
                     \|f^{(n)}\|_F^2\right].
\]
This displayed formula uses the four retained off-diagonal components. Other cutoff forces may be included with their actual covariance and stiffness; components with vanishing limit do not affect the leading exponent per site. In particular \((1/n)\log {\rm fidelity}\to-13g^2\hbar/(18\pi^2\lambda^3)\). The energy shift per site tends to \(-g^2\|f\|_F^2/(2\lambda^2)\). These conclusions concern the explicitly linearized, vacuum-compressed model with a prescribed coupling. The actual signed lower levels depend nonlinearly on the fast coordinates and also create radiation.

### What remains under a face-shifted reflection

The face-shifted conjugation above reverses all four uniform force components. It removes the leading displaced-oscillator effect in that compressed model. It still leaves an instantaneous off-band two-cross-wave channel. To see it, allow \(h_j\) to be an arbitrary whitened \((r_1)_3\) increment. For pure \(t\) the outgoing quadratic coefficient is
\[
 \tfrac12\sum_j h_jd_j^2+
 \tfrac14\sum_j(h_jt_jd_{j+1}-h_{j+1}t_{j+1}d_j).
\]
Average the outgoing expression with its reflected version using \(h^-_j=-h_{j+1}\). The first term cancels. Collecting coefficients of \(h_j\) in the second gives the residual \(\tfrac18\sum_j h_j d_j(d_{j+1}-d_{j-1})\). The two factors of the wave in this expression are independent centered Gaussians at each site, by translation invariance and parity. After projecting onto one fast excitation and two cross waves its norm divided by \(\sqrt n\) therefore tends to
\[
 {\sigma\over8}\sqrt{2K_0(K_0-K_2)}
 ={\sigma\hbar\over8\pi}\sqrt{32/15}>0 .
\]
The native compact levels in a nonuniform eleven-site probe gave \(0.6417075\) for the reflected combination, equal to the predicted coefficient to seven decimals. The opposite third-link forces on a separate Fourier probe were \(+0.8941259,-0.8941259\), also reproduced by the levels. Thus this specific mirror eliminates the leading uniform driving force while leaving a divergent high-frequency subspace norm of the unprojected instantaneous Hessian. The finite-time evolution of this remaining channel requires its own energy denominators.
