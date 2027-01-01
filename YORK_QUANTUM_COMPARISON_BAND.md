# A common quantum ground space for volume clocks at every site

There is a positive finite Hamiltonian that encodes arbitrary quantum states of the slow geometry in its exact ground space. The conditional comparison of two neighboring size settings uses operators on the live geometry. Shape and momentum can fail to commute. Arbitrary local volume readouts act on the same encoded space, and their real-time action can be measured without interpreting a classical fit as a quantum generator.

## An exact finite construction

Take a finite tensor product \({\cal H}\) for regulated shape and conjugate momentum, and one finite positive-size label per site. Let \(c\) be a configuration of these auxiliary labels. Choose invertible filters \(F_c\) on \({\cal H}\). A concrete choice is a fixed layered product of \(\exp[-b\widehat w_a(c)]\), with the \(w_a\) taken from the [vacuum comparison energy](YORK_VACUUM_VOLUME_DYNAMICS.md#conformal-relaxation-and-calibration). At fixed regulator a scalar spectral readout can be truncated to a polynomial in the nearest-neighbor rod Laplacian. Its diagonal entries are functions of rods in a bounded neighborhood. Compact uniformly elliptic regulator ranges allow the polynomial to approximate the massive resolvent trace and its required derivatives. This implements feedback of the calibrated signal. The filters, ordering, comparison rule, and final volume-counting interaction are specified physical choices.

For each edge \(c\to c'\) differing by one size level impose the row
\[
 A_{c'c}\Psi=\Psi_{c'}-F_{c'}F_c^{-1}\Psi_c .
\]
On a connected configuration graph define the Hamiltonian \(L=\sum A_{c'c}^\dagger A_{c'c}\). All products of edge transports around closed configuration paths telescope to the identity. More directly, \(L\Psi=0\) iff \(F_c^{-1}\Psi_c\) is the same vector for all \(c\). This proves that its kernel has exactly dimension \(\dim{\cal H}\). With \(Y\psi=(F_c\psi)_c,\ Z=\sum F_c^\dagger F_c\), the canonical isometry into that kernel is \(X=Y Z^{-1/2}\). The proof makes no commutativity assumption. The rows need not themselves be unitary.

If the same gate layout is used in every configuration, changing one local label changes the associated edge ratio only within its gate light cone. In the ratio of the partial products, unchanged gates disjoint from the previous support cancel with their inverses. Induction through the layers proves locality at fixed depth and gate range. An arbitrary sequential product, a cutoff on total momentum, or a growing-degree approximation to the resolvent can enlarge this support. Neither the normalization \(Z^{-1/2}\) nor an observable on the logical geometry is guaranteed to be local at arbitrary regulator.

At fixed finite regulator there is a gap above the encoded space. An explicit lower bound is \(\lambda_2({\cal G})(m/M)^2\), where \(\lambda_2\) is the first nonzero graph Laplacian eigenvalue and \(m,M\) respectively bound all filter singular values below and above. Indeed, setting \(\Psi_c=F_c y_c\) bounds the row energy below by \(m^2\sum_{\rm edges}\|y_{c'}-y_c\|^2\); comparison with the encoded constant \(y\) bounds the squared distance above by \(M^2\sum_c\|y_c-\bar y\|^2\). These constants may deteriorate with system size. Even convexity of the underlying classical local well is insufficient. Take a commuting constant-source York well \(b_0s\phi^{-6}+c_0T^2\phi^6\), whose minimum is at \(\phi_0\). Two allowed levels \(\phi_0e^{\pm u}\) have equal site cost. The positive gradient energy then makes the clamped size distribution an ordinary ferromagnetic Ising measure. Its two phases on a large low-temperature periodic box give a bottleneck for single-site updates. A uniform relaxation estimate must account for the scale of the discrete levels. [Periodic Ising dynamics](https://arxiv.org/abs/2106.11296)

The common gapped parent \(\Delta L\) can be lifted by \(V_f=\tfrac43\sum_x f_x\widehat V_x\), a physical counter diagonal in the size register. It is positive for a positive profile. A bounded signed profile at finite regulator can use a fixed reference-energy offset. As \(\Delta\to\infty\), its actual low-energy Hamiltonian on the encoded system converges to \(S_f=X^\dagger V_fX\). A Schur complement or gapped perturbation bound gives an energy error \(O(\|V_f\|^2/(\Delta\,\mathrm{gap}(L)))\) at fixed setup. The finite regulated generators are linear in the clock profile after compression and act on genuine noncommuting quantum inputs. A moving clock setting \(T\) also yields the connection term \(-i\hbar X^\dagger\dot X\) in the slow Schrödinger equation, in the large-gap adiabatic limit with a fixed smooth path. If an external laboratory time standard is unwanted for a single programmed path, a heavy positive free clock with momentum initially \(M\), Hamiltonian \(P^2/(2M)\), and position controlling this path approaches unit lab speed on finite intervals of bounded force as \(M\to\infty\). The chosen paths and the branch of relational evolution remain additional inputs.

## Obtaining the classical principal symbol

One explicit quantization at fixed spatial and auxiliary resolution assigns each smooth bounded local symbol \(w_a(q,p,c)\) its coherent-state (anti-Wick) operator on the relevant shape and momentum sites. Use local canonical charts, fixed packet-width convention and cutoffs equal to the desired symbols in a compact neighborhood. Invertibility is preserved by the exponential gates. In the finite-mode semiclassical limit the principal symbol of their product is \(e^{-b\sum_a w_a}\), independently of the ordering. Functional calculus for \(Z\), bounded below on that fixed compact family, gives the leading scalar symbol
\[
 S_f(q,p,T)=\frac{\sum_c e^{-2bW(c;q,p,T)}V_f(c;q)}
                  {\sum_c e^{-2bW(c;q,p,T)}}+O(\hbar).
\]
The normalized principal vector is real, so its leading scalar Berry connection vanishes. This assertion allows quantum ordering and connection corrections. One way to check semiclassical motion is to apply the scalar Egorov estimate after exact identification of the common band. For a simpler option in a fixed matrix model one can quantize \(\Delta L(q,p)+V_f\) directly and take the semiclassical limit at fixed gap before sending the gap large. The second option need not have the exact ground-space property proved above. A finite quantum wavepacket test of its actual position and momentum velocities is included. [Finite joint velocity test](scripts/tensor_york_joint_band.py) · [Semiclassical evolution for regulated matrix symbols](https://arxiv.org/abs/math-ph/0204018)

There is an order of limits which matters for this claim. At fixed cutoff the exact-band construction permits the large-penalty limit first. For semiclassical symbol estimates keep the number of modes, filter gain, gaps and symbol derivatives fixed. For each smooth finite family refine the scalar probe while \(m\) is fixed, then take the large-\(m\) limit, or ensure the resulting feedback errors are uniformly below the required accuracy. At fixed replica weight \(b\) let the size levels sample a continuous compact positive range **before** narrowing their distribution. For a smooth finite Galerkin family with a unique regular interior minimum, Laplace's method, including parameter derivatives, takes that average to the volume of the minimum as \(b\to\infty\). A fixed coarse level grid at \(b\to\infty\) would instead produce a staircase in the measured volume. Increasing the number of smooth size modes gives the continuum convex minimization on bounded regular branches. Equivalently, at fixed smooth controls one can differentiate the positive elliptic equation to determine the limiting susceptibility. The current calculation does not supply joint mesh-independent estimates on the full evolving quantum fields or justify holding a nonzero Planck constant while removing all cutoffs.

## A quantum clock loop has two contributions

For a particularly transparent implementation fix unit seed volume per cell and put the clock bias into scalar factors
\[
 F_c(T)=\exp[-b\sum_i T_i^2 V_i(c)/9]\,O_c .
\]
The \(O_c\) are arbitrary ordered, possibly noncommuting, geometry filters. Set \(v_i=4\widehat V_i/3,\ S_i=X^\dagger v_i X,\ P=XX^\dagger,\ A_i=X^\dagger\partial_iX,\ d_i=-bT_i/6\). Projecting the differentiated isometry perpendicular to the band gives the exact identity \((1-P)\partial_iX=d_i(1-P)v_iX\). It follows that
\[
 \begin{aligned}
 {\cal F}_{ij}&=\partial_i A_j-\partial_j A_i+[A_i,A_j]
                      =-d_i d_j[S_i,S_j],\\
 \partial_i S_j+[A_i,S_j]&=d_i L_{ij},\qquad
 L_{ij}=2X^\dagger v_i v_j X-\{S_i,S_j\}.
 \end{aligned}
\]
Here the anticommutator arises because the microscopic \(v_i\) commute. The physical generator of clock \(i\) in the encoded frame is \(H_i=S_i-i\hbar A_i\). In the convention of the [classical local bracket](LOCAL_YORK_CLOCK_ALGEBRA.md), the full comparison of two infinitesimal clock paths is
\[
 \boxed{\quad
 {\cal K}_{ij}=\frac{[H_i,H_j]}{i\hbar}+\partial_jH_i-\partial_iH_j
 =(1+\hbar^2d_i d_j)\frac{[S_i,S_j]}{i\hbar}
       +(d_j-d_i)L_{ij}.
 \quad}
\]
This is an exact finite-quantum answer for this bias and apparatus. Vanishing transport around loops of *size configurations* concerns the rows defining the ground space. Real time evolution along two different *clock paths* probes the displayed operator, which can be nonzero. The gravitational prediction requires it to generate the independently measured compensated spatial displacement on physical states. A nonzero curvature before imposing the spatial constraints is compatible with the classical algebra. A positive gap alone cannot establish the required identification.

In a directly diagonalized instance, three binary size sites couple to three noncommuting geometry qubits by neighbor filters. In 64 total dimensions there are exactly eight zero states; the first positive eigenvalue is \(1.816224985\). All constraint transport squares close within \(6.6\times10^{-15}\). The two compressed local counters have commutator norm \(0.02970709\). Direct differentiation of the ground projector gives the predicted Berry curvature to \(6.4\times10^{-13}\). A separate ordered evolution around shrinking clock rectangles gives the full curvature norm \(0.03342202\) in the chosen units. At penalty strength 1000, real-time leakage for the two tested profiles was below \(0.00073\). This test uses simple neighbor shape energies and finite Pauli ports. It verifies the noncommuting band and clock identities independently of the geometric continuum extrapolation. [Kernel, gap, leakage and clock loops](scripts/tensor_york_exact_band.py)

## Can both finite clocks constrain a physical state?

There is a sharper test than a nonzero operator norm. A solution of both local clock Schrödinger equations must obey \({\cal K}_{01}\Psi=0\). At a uniform clock reading, \(d_0=d_1\), so the necessary condition is simply \([S_0,S_1]\Psi=0\). A nonzero commutator could have a physical kernel. In this explicit instance it is invertible.

Use one shared two-state rod and two binary size labels \(i,j\), each with physical volume \(1\) or \(2\). Take
\[
 O_{ij}=B^j A^i,\qquad
 A=\mathrm{diag}(1,1/2),\qquad B=\tfrac14
 \begin{pmatrix}3&1\\1&3\end{pmatrix}.
\]
These are positive ordinary spin filters in two different bases. Set \(bT^2/9=\log 2\) at the common clock reading. Up to an irrelevant common factor \(F_{ij}=O_{ij}/2^{i+j}\). Define \(M_k=Y^\dagger v_kY\). Exact rational arithmetic then gives
\[
 \det [S_0,S_1]=
 \frac{\det(M_0Z^{-1}M_1-M_1Z^{-1}M_0)}{\det Z}
 =\frac{7267221504}{24160126693429}>0 .
\]
The two-dimensional encoded band therefore contains **zero** nonzero states that solve the two clock equations on a neighborhood of this profile, despite its exact common ground-space construction. Uniqueness of Schrödinger transport along a single path propagates zero initial data. This example rules out inferring quantum refoliation from a common ground space and the use of physical volume counters. The specific filters model one rod, so the calculation neither proves failure of the full geometric regulator in its continuum limit nor supplies the missing spatial transport degrees of freedom. It gives a finite, exact test for candidate corrections. [Exact clock-integrability check](scripts/tensor_york_quantum_integrability.py)

One repair can be audited completely. Couple a second, conjugate rod with exactly the opposite clock action on matrix states, so that parallel transport acts by \(M\mapsto U M U^\dagger\). The identity then survives every clock path. In this instance it spans the entire parallel sector. Along the common-time line the loop generator \(i{\cal K}_{01}\) is a nonzero real skew \(2\times2\) matrix. Its derivative along that line and its frame-connection commutator stay in the real skew line. Parallel transport also contributes the imaginary symmetric matrix \([i(S_0+S_1),i{\cal K}_{01}]/\hbar\). It is nonzero since \(S_0+S_1\) is real symmetric and nonscalar; for example \((M_0+M_1)_{00}Z_{11}-(M_0+M_1)_{11}Z_{00}=1369/4096\) with zero-based indices. Thus small loops at neighboring settings, transported to one base point, have two independent traceless generators. A \(2\times2\) matrix commuting with both is scalar. Identical conjugate doubling restores one comparison state but leaves no relative two-state dynamics in this pair. A physical quantum gravity mechanism needs enough surviving states to carry the measured waves.

## What full flatness forces for any number of binary counters

In this family one can characterize exactly when every encoded state can obey all the local clock equations. Assume a finite-dimensional slow space, binary counters with two distinct volumes per site, invertible local outcome filters, the squared-clock scalar bias above and an open set of independently varied clock readings. Whiten the zero-outcome Gram matrix by a fixed invertible change of seed coordinates. Write
\[
 Z(x)=\sum_{c\in\{0,1\}^n}\left(\prod_{i:c_i=1}x_i\right)G_c,\qquad G_0=I .
\]
Here \(x_i>0\) is the relative statistical weight of the two readings. Removing scalar biases common to all outcomes and subtracting the constant part of each physical volume counter leaves the same flatness test. Fixed whitening induces only a frame change on the encoded band.

If the full clock curvature vanishes on an open set, it vanishes at all real \(T_i\) by real analyticity and positivity of \(Z\). Simultaneously reversing the clock readings leaves \(Z,S_i\) unchanged and reverses every \(d_i\) in the exact identity. Adding and subtracting therefore gives separately \([S_i,S_j]=0\) and \(L_{ij}=0\) at generic profiles and by continuity throughout. For the indicator counters these equations read
\[
 Z_{ij}=Z_i Z^{-1}Z_j=Z_j Z^{-1}Z_i \qquad(i\ne j),
\]
where subscripts are derivatives in the independent \(x_i\). The equations extend to the nonnegative axes by continuity or polynomial identities. In particular \(\partial_j(Z^{-1}Z_i)=0\) for \(i\ne j\). On axis \(i\) the matrix is \(I+x_iB_i\) with \(B_i=G_{e_i}\). Equality of the mixed derivatives at zero gives \([B_i,B_j]=0\). Integrating the first-order equations with \(Z(0)=I\) then gives
\[
                 Z(x)=\prod_i(I+x_iB_i).
\]
Conversely this product gives both vanishing curvature terms at every profile. Thus every whole-band-flat apparatus of this particular kind has commuting, conditionally factorized volume readouts in a single logical basis. With unscaled filters the variables represent positive counter-bias ratios. Separate parameter-dependent unitary rotations of the outcome filters would introduce additional Berry data and are outside the statement. A physical sector that independently reduces the outcome forms has the corresponding restricted implication. A varying physical subspace need not obey a condition on the entire band.

Taking the scalar determinant of this matrix identity discards decisive information. There is an exact three-state example with \(\det Z(x,y)=\det Z(x,0)\det Z(0,y)\) everywhere. Its trace of clock curvature vanishes and every common-reading curvature has a null vector. At the tested common reading the time derivative of transport takes that null line out of itself, excluding every local parallel state. In the other direction a four-state example with two physical qubits has flat clocks everywhere and an entangling diagonal \(Z\otimes Z\) generator. A fixed reading gives unit concurrence at time \(\pi\) in the chosen units; genuine changing-clock motion also entangles. The rigidity concerns incompatibility of the volume readouts. Diagonal joint energies can entangle spatial subsystems. [Exact symbolic tests for both counterexamples](scripts/tensor_york_partition_integrability.py)

A complementary [quantum rod experiment](YORK_QUANTUM_PROBE_TRANSPORT.md) constructs the required translation on an external flat metric from an actual sequence of scalar quantum clock gates. Its cutoff analysis gives strong convergence for combined loops and a divergent vacuum norm for either individual clock generator. The spin-2 test in the same experiment reveals the role of polarization transport.
