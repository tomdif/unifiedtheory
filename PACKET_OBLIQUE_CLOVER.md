# Oblique constrained strains in the spatial curvature clover

The unit-lapse compact curvature port has a negative quadratic energy on an explicit transverse spin wave. Reading all four corners of the elementary plaquette from the same physical links moves the instability away from the checkerboard but leaves it on an open set of lattice momenta. Rotating and recomputing the connection as well does not remove it. This test is for the chosen identification of the complete spatial spring with the selected curvature readout; an additional positive microscopic spin spring changes the Hamiltonian.

## The spin constraint and the detector coordinates

Use Bloch phase \(e^{iq\cdot x}\), \(q=(\theta,\theta,0)\), \(z=e^{i\theta}\), \(c=\cos\theta\). The native spin vector and the symmetric strain inserted at a detector vertex are
\[
 v=\frac1{\sqrt8}(1,1,-2/z,-\sqrt2,0,0),\qquad
 S=\frac1{\sqrt8}\begin{pmatrix}1&-1&0\\-1&1&0\\0&0&-2/z\end{pmatrix}.
\]
In the six-component convention the off-diagonal variables are \(\sqrt2 S_{ij}\). The tensor component \(ij\) physically carries offset \((e_i+e_j)/2\). Undoing its Bloch phase gives \(e^{-i\theta}(1,-1,0)^{\otimes2}/\sqrt8-2e^{-i\theta}e_z^{\otimes2}/\sqrt8\), which is traceless and transverse to \(d_i=2\sin(q_i/2)\). This verifies the spin kernel directly. The read here puts the six amplitudes with the *same lattice vertex label* into a coframe \(\exp(\operatorname{Re}(S e^{iq\cdot x}))\). Rephasing the strain before that read defines a different detector. [Original staggered offsets](scripts/compact_tensor_constraint_audit.py) · [Original compact response](scripts/tensor_packet_oblique_spring.py)

The formulas below give Rayleigh quotients of the phase-averaged Hessian divided by \(|d|^2=4(1-c)\), with the normalization of the original compact port. A negative quotient alone rules out a positive spring on the indicated sector.

## Shared links around the four corners

The outgoing dimensionless linearized rotation is \(r=J^t-(\operatorname{tr}J)I/2\), with \(J_{\cdot b}=(1-z^{-1},1-z^{-1},0)\times S_{\cdot b}\). For the unnormalized strain \(\sqrt8 S\) its three rows are
\[
 (-2+2/z)e_z,\quad (2-2/z)e_z,\quad
 (1-1/z)(-2/z,2/z,0).
\]
Use the selected positive link \(U_i(x)\) on each edge, and take the negative link at \(x\) to be \(U_i(x-e_i)^\dagger\). For signs \(s_i=\pm1\) the linear edge input is \(\bar r_i=s_i e^{-iq_i(1-s_i)/2}r_i\). The four signed contributions to the \(ij\) loop are
\[
 (\bar r_i,\; e^{is_i q_i}\bar r_j,\;-e^{is_j q_j}\bar r_i,\;-\bar r_j).
\]
Write the four vectors as \(r_\alpha\) and their sum as \(F\). Referencing the complementary rod at the base vertex with its oriented sign \(s_is_j\), the contribution to four times \(a^2\) times the phase-averaged quadratic coefficient is
\[
 s_i s_j\operatorname{Re}\!\left(2 S_k^*F+
 \sum_{\alpha<\beta}(r_\alpha^*\times r_\beta)_k\right)
 +a^3\left(|F|^2/4+(1-a^2)|F_k|^2/2\right).
\]
The first term denotes \(2\sum_b\overline{S_{kb}}F_b\). Terms linear in the second change of the selected rotation integrate to zero at unit lapse on the periodic lattice. This expression therefore follows by expanding the actual loop and its lower tagged level, including the gap correction at quadratic field order.

Substitution gives the exact outgoing and equal-corner readings
\[
\begin{aligned}
 R_{\rm outgoing}&=2c-1+\tfrac12 a^3(5-3a^2)(1-c),\\
 R_{\rm clover}&=(c+1)(c-\tfrac12)+\tfrac12 a^3(5-3a^2)(1-c).
\end{aligned}
\]
The second formula averages the four choices \((s_i,s_j)\) in each plane while retaining the original links. At \(\theta=\pi/2\) its leading value is \(-1/2\). At \(\cos\theta=-1/4\) it reaches \(-9/16\). At the checkerboard its leading value is zero, so the checkerboard alone would miss the instability. The [independent checker](scripts/tensor_packet_cubic_clover.py) verifies both polynomials by exact Laurent expansion. It also builds the entire periodic coframe, solves the nonlinear nine-coordinate pin at each site, and traverses every signed physical link before taking any Hessian. At \(\theta=\pi/2,\; a=0.18\), the outgoing read was \(-0.98570344\) and the clover read was \(-0.48570344\).

## Rotations of the pin stencil and of the strain

It is also possible to recompute the connection for every member of the proper cubic point group. A collocated polar tensor then transforms as \(S\mapsto OSO^t,\;q\mapsto Oq\). For the actual staggered spin group action first divide \(S_{ij}\) by \(p_{ij}(q)=e^{i(q_i+q_j)/2}\), rotate the resulting tensor, and multiply the components by \(p_{ij}(Oq)\). The difference consists of integer translations of individual components when a coordinate direction is reversed.

With the recomputed **outgoing** port at \(\theta=\pi\), the leading quotient is \(-3\) on every one of the 24 proper staggered rotations. Rotating an ordinary collocated strain instead gives twelve \(-3\) and twelve zeros. Cubic symmetry averages fail for either placement. A uniform common shift of the entire detector cancels in this translation-invariant energy.

Both changes can be made together: recompute the pins on each rotated stencil and take a four-corner clover of those links. At \(\theta=2\pi/3\), the exact resulting readings are

| Transformation of the spin strain | Combined diagnostic |
|---|---|
| Staggered cubic group action | \(-1/8+(93/32)a^3-(27/16)a^5\) |
| Collocated tensor rotation | \(-5/64+(345/128)a^3-(99/64)a^5\) |

The checker obtains these rational numbers by summing integer coframe, rotation and loop Taylor terms on a \(3^3\) periodic lattice. Twice the real part of the period-three Bloch factor only takes the values \(2,-1\). The same wave fits every lattice whose side count is divisible by three, with arbitrarily small physical spacing. For other site counts continuity supplies nearby negative modes as the lattice grows.

## Moving staggered components to a vertex

The reflection-symmetric nearest-neighbor co-location of each individual component uses an integer shift for \(S_{ii}\) and a four-corner interpolation for \(S_{ij}\), \(i\ne j\). The off-diagonal multiplier is \(e^{-i(q_i+q_j)/2}\cos(q_i/2)\cos(q_j/2)\). At \(q=(\pi,\pi,0)\) the other TT polarization consists entirely of \(xz\) and \(yz\), and both readings vanish.

There is also a representation obstruction if one requires inversion covariance of a single collocated polar rank-two tensor. This corner momentum equals its own inverse. Lattice inversion changes the sign of the staggered \(xz,yz\) components there because their translated site labels differ by one step in \(x\) or \(y\). Every component of a collocated polar rank-two output is inversion-even at this momentum. Any translation- and inversion-intertwining linear map to that output annihilates the stated polarization, including a map that mixes components. Proper rotations alone do not give this parity argument. Additional output channels, a different spring on staggered fields, or explicit suppression of the lattice-scale modes have different hypotheses.
