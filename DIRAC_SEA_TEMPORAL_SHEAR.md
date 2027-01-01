# Time-dependent shear of the filled Dirac band

For a prescribed unit-volume shear of the massive sine-Dirac lattice, the normalized three-mass difference of the vacuum's time-derivative coefficient converges to \(1/(3\pi^2)\). This equals the independently calculated spatial shear coefficient. Before the mass comparison the two coefficients differ even in the small-\(ma\) limit. [Static Dirac shear calculation](DIRAC_SEA_STATIC_SHEAR.md) · [Mass-dependent entropy per interface](PACKET_DIRAC_CUT_AREA.md)

## The frequency response

Use lapse one, scale factors \((e^{h(t)},e^{-h(t)},1)\), four Dirac components and the ordinary laboratory Schrödinger time. In lattice units let \(X=\sin p_x,\ Y=\sin p_y,\ Z=\sin p_z,\ \mu=ma\). At each momentum the exact driven Hamiltonian and its two strain derivatives at zero are
\[
 H(h)=\mu\beta+e^{-h}X\alpha_x+e^hY\alpha_y+Z\alpha_z,\qquad
 V=-X\alpha_x+Y\alpha_y,\quad V_2=X\alpha_x+Y\alpha_y .
\]
The trace of the time spin connection for this diagonal tetrad in the contracted Dirac equation is \(\tfrac12\partial_t\log(e^h e^{-h})=0\). The eigendirections of the tetrad are fixed, its volume stays one, and the matter Hilbert-space measure is constant. Thus the Hamiltonian stated here requires no additional time-dependent normalization term. Other microscopic time-derivative strain couplings would describe a different experiment. [Diagonal Bianchi-I Dirac connection](https://arxiv.org/abs/1409.4993)

The empty and filled levels have energies \(\pm E\), \(E^2=X^2+Y^2+Z^2+\mu^2\). The true matrix-element weight for a transition between them is
\[
 \mathcal T=\operatorname{tr}(P_-VP_+V)
   =2\{b-c^2/E^2\},\qquad b=X^2+Y^2,\quad c=Y^2-X^2 .
\]
In imaginary time the connected zero-temperature correlation at nonzero time separation is \(\mathcal T e^{-2E|\tau|}\). Its negative half Fourier transform is the coefficient of \(|h_\nu|^2\) in the effective Euclidean action per unit time, summed over signed frequencies. The contact from \(V_2\) is independent of \(\nu\). Subtracting the static response with identical mean-square strain therefore leaves
\[
 W(\nu)-W(0)
   =-\frac{2E\mathcal T}{4E^2+\nu^2}+\frac{\mathcal T}{2E}
   =\frac{\nu^2 \mathcal T}{2E(4E^2+\nu^2)},\qquad
 F_t(\mu)=\int_{\rm BZ}\frac{d^3p}{(2\pi)^3}\frac{\mathcal T}{8E^3}.
 \tag{1}
\]
This positive coefficient characterizes a single mass. Its physical value is \(a^{-2}F_t(ma)\). Retarded continuation from positive Euclidean frequency changes \(\nu^2\) into \(-(\omega+i0)^2\). The small-frequency dispersive response is real below the pair threshold \(2m\) in physical units. The sign in the continued inverse kernel is \(F_z k^2-F_t(\omega+i0)^2\), corresponding to a Lorentzian action with positive \(\dot h^2\) and negative \((\partial_z h)^2\) terms when the coefficients agree.

## Extracting the mass logarithm

Near each of eight nodes use \(X,Y,Z\) as coordinates, with radial variable \(r\). Their Jacobian is \(1+O(r^2)\). Averaging the integrand of (1) over directions gives
\[
 \frac{r^2}{6(r^2+\mu^2)^{3/2}}
 -\frac{r^4}{15(r^2+\mu^2)^{5/2}}
 =\frac1{10r}-\frac{\mu^2}{12r^3}
    +O(\mu^4/r^5)\qquad (r\gg\mu).
\]
The measure is \(r^2dr/(2\pi^2)\). Scaling \(r=\mu y\) in a fixed node ball and integrating its large-\(y\) expansion gives a constant, \(+\mu^2\log\mu/(24\pi^2)\), and a term linear in \(\mu^2\) with \(o(\mu^2)\) remainder. The derivative in \(\mu^2\) of the nonconstant Jacobian times the integrand is \(O(r^{-1})\) uniformly near a node and is integrable. Away from nodes differentiation under the integral is bounded. This controls all regions before performing the subtraction. A fixed homogeneous background \(h_0\) rescales \(X,Y\) by \(e^{-h_0},e^{h_0}\) near each node with unit determinant, leaving the logarithm unchanged. It follows that
\[
 \lim_{\mu\downarrow0}\frac{F_t(4\mu)-5F_t(2\mu)+4F_t(\mu)}
                              {12\mu^2\log2}
   =\frac{1}{3\pi^2}.
 \tag{2}
\]
The thermodynamic and low-derivative limits precede \(\mu\downarrow0\). In Euclidean signature either axial spatial variation or purely temporal variation gives \(R=-2(\partial h)^2\) on its respective shear family. Thus (2) agrees with the curvature coefficient \(-1/(6\pi^2)\) on these tests. Multiplication of its magnitude by \(4\pi\) gives \(2/(3\pi)\), the independently measured three-mass entropy coefficient per proper interface area. This agreement involves one tracefree strain, its time or space variations, and a signed comparison of three positive matter theories. It supplies neither the full curvature action nor a positive single vacuum whose absolute graviton dynamics has this coefficient.

The checker evolves the four-component Hamiltonian through a full imaginary-time shear cycle and extracts the half-filled ground price from the cycle transfer matrix. The response \(0.1156831739\) agrees with the finite-frequency interband formula \(0.1156831685\). At \(ma=.0025\) the absolute lattice coefficients were \(0.10966265\) in time and \(0.07772676\) in space. Their normalized mass contrasts were \(0.033780146\) and \(0.033785107\), against the shared limit \(0.033773728\). [Time evolution and Brillouin-zone checks](scripts/tensor_dirac_temporal_shear.py)
