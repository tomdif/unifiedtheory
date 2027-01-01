# An energy cost for universal matter shear in a filled vacuum

Suppose an onsite strain changes the measured spatial metric of every light matter excitation, and the auxiliary orbitals are moved to a heavy energy scale \(M\). In a class of free, filled, three-dimensional microscopic vacua, a fixed nonzero common shear requires an absolute temporal inertia density \(I_M\ge c M^2\) for all sufficiently large \(M\). The estimate also covers a bounded onsite coupling to the *velocity* of the strain if the light principal symbol is Dirac. The constant can depend on the target shear and on the uniform microscopic bounds.

## Hypotheses and observable

Use physical momentum \(p\), \(\hbar=1\), and write the unstrained matrix and instantaneous source as
\[
 H_M(p)=B_M+\sum_{i=1}^3 p_i A_{i,M},\qquad \partial_h H_M=T_M .
\]
The number of orbitals is fixed. The Hermitian rest matrix has light levels \(+m,-m\) of fixed multiplicities with fixed \(m>0\); its other eigenvalues have absolute values in \([M,CM]\). The velocities are uniformly bounded, \(\|T_M\|\le C M\), and the individual first-order light rest-energy slopes stay bounded. This last condition applies to every eigenvalue in each degenerate rest multiplet. The negative-energy bands are filled. There is no independent temporal contact term in the inertia under study.

Let \(P\) be the complete light rest projection, \(Q=1-P\), and \(n_\ell=\operatorname{rank} P\). Along direction \(n\) define
\[
 g'_M(n)=\frac{1}{n_\ell}[h u^2]\sum_{j\in\mathrm{light}}E_j(un,h)^2 .
\]
When all light squared dispersions have the same shear, this measures that shear, including for holes. A directional difference such as \(g'_M(\hat x)-g'_M(\hat y)\) measures the traceless part. For an instantaneous source it suffices that \(PA_M(n)P\) be uniformly invertible in one fixed direction, where \(A_M(n)=\sum n_i A_{i,M}\). For the moving-clock conclusion assume that, in the light subspace, \(PA_M(n)P=c_M\sum n_i\Gamma_{i,M}+o(1)\) uniformly on the unit sphere, with Hermitian Clifford matrices, \(0<c_{\min}\le c_M\le c_{\max}\). These are input properties of the measured light band.

For a Hermitian velocity coupling \(G_M\) at the same site with uniformly bounded norm, use the strain-dependent orbital basis \(e^{ihG_M}\). The equivalent residual drive and its inertia at \(h=0\) are
\[
 V_M(p)=T'_M+\sum_i p_i W_{i,M},\quad
 T'_M=T_M-i[B_M,G_M],\quad W_{i,M}=-i[A_{i,M},G_M],
\]
\[
 I_M=2\int\frac{d^3p}{(2\pi)^3}
 \sum_{E_j<0<E_b}\frac{|(V_M)_{bj}|^2}{(E_b-E_j)^3}.
\]
The formula follows by subtracting the instantaneous occupied-band connection from the velocity drive. A change of orbital basis preserves every static dispersion and its strain derivative. For the purely instantaneous problem take \(G_M=0\). The argument uses an open ball at the light rest scale and three-dimensional momentum regions below and comparable to the heavy scale. The continuum integral, or a regulator converging on these regions, is essential.

## What small inertia would imply

Assume, along a purported counterexample, \(I_M/M^2\to0\). Choose rest eigenbases and a subsequence on which the bounded matrices \(B_M/M,A_{i,M},T'_M/M,W_{i,M}\) converge. Write their limits as \(B_\infty,A_i,\tau,W_i\); \(\ker B_\infty=P\). At momenta \(p=Mk\) the momentum volume and the cubed spectral gap both scale as \(M^3\). Positivity of the inertia on every small open region where \(H_\infty(k)=B_\infty+A(k)\) is invertible implies
\[
 [\tau+W(k),\operatorname{sgn}H_\infty(k)]=0.
\]
Indeed the integrand divided by \(M^2\), including the change of measure, bounds a constant times the squared norm of the unlike-sign block of the rescaled source on such a compact region. Spectral projectors converge there. A nonzero unlike-sign block at one interior point would give a strictly positive integral by continuity.

At \(k=\pm r n\) with \(r\downarrow0\), in any direction with invertible \(PA(n)P\), the sign on heavy orbitals has the same limit from both sides. On the light space it tends to \(\pm\operatorname{sgn}(PA(n)P)\). This follows by eliminating the heavy block, which changes the light matrix \(\pm r PA(n)P\) by \(O(r^2)\); the light subspace tilts by \(O(r)\). The difference of the two sign limits is invertible on \(P\) and zero on \(Q\). Commuting with it forces \(P\tau Q=0\).

On the light rest ball \(|p|\le\varepsilon m/C_A\) with \(C_A\) a uniform velocity bound, each of the two light sign projections stays within \(O(\varepsilon)\) of its rest projection. Its opposite-light gaps are at most \(C m\). The ball volume is proportional to \(\varepsilon^3 m^3\). If the opposite-light block of \(T'_M/M\) had a nonzero limit, a fixed small \(\varepsilon\) would therefore force a positive contribution to \(I_M/M^2\). Finally, within each same-rest eigenspace the eigenvalues of the compressed \(T'_M\) are the individual first-order rest slopes; the commutator with \(B_M\) vanishes in this block. The bounded slope hypothesis gives \(P\tau P=0\). Thus \(\tau=Q\tau Q\).

## How heavy-only sources enter the light shear

For the direction \(n\), put \(A=A_M(n)\). Define \(f(z)=z\) in a neighborhood of the light spectrum and \(f(z)=0\) near the heavy spectrum. The derivative of the cluster squared-energy trace equals \(2\operatorname{tr}[(T'_M+uW_M(n)) f(B_M+uA)]\). This follows by differentiating its contour formula. For the constant source, insert the diagonal rest resolvent twice with \(A\). The coefficient of \(h u^2\) is
\[
 2\sum_{i,k,j}(T'_M)_{ji} A_{ik}A_{kj} f[E_i,E_k,E_j].
\]
The brackets on the right are second divided differences. They vanish when all three levels belong to the same cluster. For light \(x,y\) and heavy \(z\), the factor is \(-z/[(z-x)(z-y)]\). For light \(x\) and heavy \(y,z\), it is \(x/[(x-y)(x-z)]\). These formulas take their continuous limits at degeneracies. With fixed dimension the resulting bound, for \(M\ge2m\), is a constant times
\[
 \|A\|^2\left(
 \frac{\|PT'_MP\|+\|PT'_MQ\|}{M}
 +\frac{m\|QT'_MQ\|}{M^2}\right).
\]
This vanishes on the small-inertia subsequence. In particular, even an order-\(M\) source confined to heavy orbitals contributes only \(O(m/M)\). This completes the instantaneous-source proof: \(I_M=o(M^2)\) forces \(g'_M(n)\to0\) in every measured direction.

## A bounded moving clock can retain at most a dilation

For the velocity coupling there is still the term linear in \(uW_M(n)\). The first divided difference of \(f\) is 1 between light levels, 0 between heavy levels, and \(O(m/M)\) for a mixed pair. Its surviving contribution to the normalized trace coefficient is therefore
\[
 \lim g'_M(n)=\frac{2}{n_\ell}\operatorname{tr}_P(A_L(n)W_L(n)),
 \qquad A_L(n)=P A(n)P,\quad W_L(n)=P W(n)P .
\]
To constrain this trace use \(k=rn\) again. The tilted light subspace at \(k\) is related to \(P\) by an isometry differing from the inclusion by \(O(r)\). In these coordinates the compression of \(\tau+rW(n)\) is \(rW_L(n)+O(r^2)\), since \(\tau\) has only a heavy-heavy block. The scaled light Hamiltonian is \(r A_L(n)+O(r^2)\). The sign commutation above then gives \([W_L(n),\operatorname{sgn}A_L(n)]=0\) for every direction.

Write \(A_L(n)=c\Gamma(n)\). For \(u\perp n\), the matrix \(\Gamma(u)\) anticommutes with \(\Gamma(n)\), so conjugation by the latter gives \(\operatorname{tr}_P(\Gamma(u)W_L(n))=0\) for unit \(n\). Hence the vector with components \(\operatorname{tr}_P(\Gamma_i W_L(n))\) is parallel to \(n\) for every \(n\). It is a linear function of \(n\); applying it to basis vectors and to each pairwise sum shows it must equal a scalar times \(n\). Therefore the only possible surviving quadratic trace term is proportional to \(|n|^2\). Any fixed nonzero traceless shear contradicts the assumed subsequence. Since \(I_M\) is nonnegative, a directional difference bounded away from zero implies \(\liminf I_M/M^2>0\).

A quantitative angular check follows from the same identity. Put \(D_{ij}=n_\ell^{-1}\operatorname{tr}(\Gamma_i W_L(e_j))\), \(D_s=(D+D^t)/2\), \(D_a=(D-D^t)/2\), and \(\operatorname{dev}D_s=D_s-(\operatorname{tr}D_s)I/3\). In the normalized Frobenius inner product the two Clifford matrices transverse to \(n\) are orthonormal and interband. Bessel's inequality and the second and fourth moments of a uniform unit vector give
\[
 \frac{2}{n_\ell}\left\langle\|P_{+,n} W_L(n)P_{-,n}\|_F^2\right\rangle
 \ge \left\langle|Dn|^2-(n^t Dn)^2\right\rangle
 =\frac{\|\operatorname{dev}D_s\|_F^2}{5}+\frac{\|D_a\|_F^2}{3}.
\]
This checks which part of the measured shear necessarily produces occupied-to-empty transitions.

The proof uses no boost symmetry of heavy bands, no gravitational action and no choice of strain discretization beyond the stated Hamiltonian. A fixed heavy threshold, genuine interactions, a bare kinetic term, an independently strain-dependent hopping or a clock with a resolved response time changes the problem. An absolute Einstein kinetic coefficient from a constrained interacting vacuum remains open. [Explicit models and a sharp inverse-gap example](ISOLATED_MATTER_SHEAR.md) · [Spatial-range test for a different strain coupling](DIRAC_SHEAR_CONNECTION_RANGE.md) · [Numerical spectral checks](scripts/tensor_charge_paired_shear.py)
