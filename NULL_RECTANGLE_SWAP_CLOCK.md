# A four-corner clock for colliding gravitational waves

A quantum SWAP between two pairs of transverse Gaussian markers reads the signed polarization interference in a null rectangle. Together with the independently measured orbit area, it gives a clock comparison that stays regular when both incoming area derivatives vanish. Its continuum limit agrees with the known Nutku–Halil solution, including a fourth-order signal when the second-order response vanishes. This is an independent material readout of the two-symmetry classical sector already obtained in §46. [Prior characteristic construction](TENSOR_PACKET_SELF_GRAVITY.md#46-two-colliding-waves-and-the-independently-propagating-clock-phases) · [Nutku and Halil](https://doi.org/10.1103/PhysRevLett.39.1379)

## How the rectangular comparison works

Use null marker labels \(u,v\), area \(A>0\), and the two-dimensional unit-determinant shape \(S\). The metric assigned to the massive probe is
\[
 ds^2=-e^{2\Omega}du\,dv+A S_{IJ}dy^I dy^J .
\]
Area markings come from freely propagating material rays on the incoming characteristics. A finite reversible sum-and-shift register transports \(A(u,v)=A(u,0)+A(0,v)-A(0,0)\) into the interior. The register is exact before wraparound on quantized incoming areas. Replicating the local Gaussian shape dynamics in proportion to that count gives
\[
 A_{uv}=0,\qquad
 2A D_v S_u=-A_u S_v-A_v S_u
\]
for the smooth principal dynamics, where \(D\) is the hyperbolic target connection. The two incoming shears may point in independent target directions. [Reversible area transfer](TENSOR_PACKET_SELF_GRAVITY.md#43-a-reversible-microscopic-area-register-and-the-conjugate-phase) · [Shape transfer and radial flux calibration](CYLINDRICAL_TWO_SHEAR_VACUUM_CLOCK.md)

Compare the markers on the timelike diagonal (bottom-left to top-right) and on the spacelike diagonal (bottom-right to top-left) of each cell. Relay both results to their common future. Their antisymmetric SWAP probabilities are \(p=(1-\operatorname{sech}^2(d/2))/2\). For side lengths \(h,k\), a smooth history and bounded mesh aspect ratio,
\[
 p_{\rm time}-p_{\rm space}=
 \tfrac12 hk\,g_{\mathbb H}(S_u,S_v)+O((h+k)^4).
\]
This follows by expanding each squared distance symmetrically about the cell center. Apply opposite controlled phases of half a radian per antisymmetric event, sharing the phase equally among \(s\) independent pairs per diagonal as in the radial clock. The elementary phase signs are positive for the spacelike comparison and negative for the timelike one. The unwrapped mean phase difference is \((p_{\rm space}-p_{\rm time})/2\). For a fixed smooth rectangle tiled by \(O(h^{-2})\) comparable cells the variance summed over fresh independent pairs is \(O(1/s)\), because the nontrivial event probability per cell is \(O(h^2)\). A finite half-radian phase on a single pair measures its characteristic function. Replication gives the mean phase with unit visibility in the large-\(s\) limit.

Write \([f]_4=f_{11}+f_{00}-f_{10}-f_{01}\), \(U=S^{-1}S_u,\ V=S^{-1}S_v\). Subtract one quarter of the logarithmic area cross ratio from the accumulated signed phase. The limit is
\[
 \boxed{[\Omega]_4=-\tfrac14\log\frac{A_{11}A_{00}}{A_{10}A_{01}}
       -\tfrac18\iint\operatorname{tr}(UV)\,du\,dv .}
\]
Monotone relabelings of either incoming clock add separate one-variable functions to \(\Omega\), which cancel from this comparison. The normalization can be transferred from the flat-calibrated areal meter. In an areal chart, with \(A=\rho\) and \(u=t-\rho,\ v=t+\rho\), differentiate its two first-order readings to obtain \((\Omega+\tfrac14\log A)_{uv}=-\operatorname{tr}(UV)/8\). Regrading the two coordinates preserves its integral. Using the same finite SWAP circuit wherever \(A>0\) defines its extension to an area turning point. This is a specified physical circuit with measurable gains. The area cross ratio alone and the two separate incoming energies would discard the relative polarization.

## Boundary preparation and regularity

On each incoming ray use the independent harmonic screen. Put two separation vectors into the columns of \(X\), solve \(X''=K X\) with \(K\) symmetric and tracefree, and start with zero twist. Tracefreeness follows from the transverse Laplace springs of the screen. Then \(X'X^{-1}\) is symmetric wherever \(X\) is invertible. For \(A=\det X>0,\ S=X^T X/A,\ r=\sqrt A\), the determinant identity gives
\[
 r''=-\frac{r}{8}\operatorname{tr}[(S^{-1}S')^2].
\]
Prepare compatible areas and material frames at the intersection and use affine clocks on each incident ray. [Free-ray focusing measurement](HARMONIC_CLOCK_PLANE_WAVES.md)

In arbitrary marker coordinates the two incoming constraints are \(C_u=C_v=0\), with
\[
 C_u=A_{uu}-2\Omega_u A_u-\frac{A_u^2}{2A}+\frac{A}{4}\operatorname{tr}U^2,
\]
and its \(v\) counterpart. On the affine incoming boundaries this follows from the measured radius identity. The shape equation gives \(\partial_v(A\operatorname{tr}U^2)=-A_u\operatorname{tr}(UV)\). Differentiating \(C_u\) with the rectangular clock gives \(\partial_v C_u=0\), and likewise \(\partial_u C_v=0\). The block metric has \(R_{uu}=-C_u/A,\ R_{vv}=-C_v/A\). Its \(R_{uv}\) equation is the rectangular clock law, and its fiber equations are the area and shape wave equations. The remaining mixed entries vanish by the orthogonal symmetry assumption.

All these identities hold at \(A_u=0\) or \(A_v=0\). A stationary incoming area requires \(A_{uu}=-A\,\operatorname{tr}U^2/4\) there. Thus a strict quadratic minimum cannot be recovered by any smooth choice of the clock. If \(A_u\) vanishes throughout an open patch then \(U=0\) there. If \(A\) is constant on an open patch both shapes are constant and the base is locally flat. A zero of an area *derivative* is quite different from the before-caustic condition \(A>0\).

## An independent finite-amplitude comparison

Send two flat Jacobi screens \(X_u=\operatorname{diag}(1+au,1-au)\) and \(X_v=O_\theta^T\operatorname{diag}(1+bv,1-bv)O_\theta\) into the characteristic boundaries. They have zero transverse acceleration in the smooth incident regions and unit boundary clocks. Both first area derivatives vanish at their common corner. Their one-ray area records \(1-a^2u^2,\ 1-b^2v^2\) carry no information about \(\theta\), the relative orientation of their principal axes. These are the positive-side characteristic data of the impulsive-wave solution. Impulse matching across the two incoming fronts is a separate distributional issue.

For an independent reference, set \(x=au,\ y=bv\), \(A=1-x^2-y^2>0\), and
\[
 Z=x\sqrt{1-y^2}+e^{2i\theta}y\sqrt{1-x^2},\qquad
 e^{2\Omega}=\frac{1-|Z|^2}{\sqrt{1-x^2}\sqrt{1-y^2}\sqrt A}.
\]
Here \(Z\) is the target disk coordinate. This is the Nutku–Halil interaction-region solution in the chosen orientation. Expanding at the intersection gives \(\Omega_{uv}=-ab\cos(2\theta)\). At \(\theta=\pi/4\) it gives
\[
 \Omega(u,v)=\tfrac34 a^2b^2u^2v^2+O((|u|+|v|)^6).
\]
Both individual axes have zero clock change. For example at \(a=0.6,\ b=0.8\), the leading coefficients for angles \(0^\circ,45^\circ,90^\circ\) are \(-0.48,+0.1728,+0.48\), with respective degrees \(2,4,2\). [Original collision solution, Eq. 15](https://i-rep.emu.edu.tr/server/api/core/bitstreams/04d8ea32-4d4e-4674-8b46-9a0f6feca1d4/content)

The executable takes only the two incoming screens into its numerical evolution. It evolves the two shape coordinates, computes each diagonal's finite Gaussian SWAP probability, sums their signed half-differences, and subtracts the independently measured area cross ratio. The published solution enters only for comparison. For a square of side \(0.02\), the normalized \(45^\circ\) result is \(0.17286949\). For side \(0.8\), where the area has fallen to \(0.36\), the exact log lapse at the same angle is \(0.15256074\). A \(128^2\)-cell computation agrees to \(1.07\times10^{-5}\) in that lapse and \(3.05\times10^{-6}\) in the two shape coordinates. We also test two other orientations and require convergence for each. These are numerical and analytical checks of the continuum limiting mechanism. [Executable four-corner experiment](scripts/tensor_double_fold_clock.py)

The transverse frame, chart, readout coupling, source transfer and boundary preparation remain physical choices. Applying these comparisons to transverse-coordinate-dependent data would require dynamics for all spatial directions and for their common transport. A pure-metric interaction invisible to every collision in this sector changes a specific six-in, six-out graviton contact amplitude. [Exact scattering obstruction and a symmetry-breaking vacuum](TWO_SYMMETRY_SCATTERING_OBSTRUCTION.md)
