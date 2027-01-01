# An angular shear realizes the outgoing transverse modes of moving backgrounds

There is a positive half-space construction for all homogeneous geodesic velocities of the unpolarized Gowdy shape model. Its microscopic input is a real unimodular shear acting on a circle of directions. Its inferred mass can have either sign, while the preparation Hamiltonian stays positive. This is an additional microscopic construction. The native hyperbolic chain independently determines the frequency with which it is compared. [Native background and vacuum force](GOWDY_SHEAR_VACUUM_BACKREACTION.md).

## Positive preparation and physical readout

Use depth \(y\ge0\), periodic spatial position \(z\), an angle \(\theta\) with unit uniform measure, and an externally set \(T>0\). At fixed real label \(p\) choose \(\ell=p-1/2\). For any depth ratio \(s=y/T\) let
\[
 N_s=\begin{pmatrix}1&2s\\0&1\end{pmatrix},\qquad
 B(s,\theta)=\|N_s(\cos\theta,\sin\theta)^t\|^2,\qquad
 A(y,\theta)=B(y/T,\theta)^{\ell/2}.
\]
In the bulk penalize the local row \(A(-\partial_y^2-\partial_z^2)A^{-1}\psi\) by its squared norm. Lock \(\partial_\theta\psi(0)=0\) by a positive boundary penalty. At finite depth impose a Dirichlet wall. Add the positive boundary energy \(\|\psi(0)\|^2/2\), then second quantize. For a nonzero spatial mode of magnitude \(k\), the unique zero-penalty amplitude of unit boundary value on the infinite half-line is \(A(y,\theta)e^{-ky}\). The other radial solution grows exponentially, whereas \(A\) and \(A^{-1}\) grow at most polynomially at fixed \(p,T\). On a spatial mesh the usual positive difference Laplacian replaces \(k\) by \(2|\sin(na/2)|/a\).

Define \(w(s)=\langle B(s,\theta)^\ell\rangle_\theta\). The unit-boundary mode has squared norm \(\sigma=\int_0^\infty e^{-2ky}w(y/T)dy\). After normalization its compressed boundary energy is \(E=1/(2\sigma)\). The physical field amplitude \(\sqrt\sigma\) can be measured by the linear functional
\[
 \psi\longmapsto\frac12\int dy\,\left\langle
    \frac{A(y/2,\theta)^2}{A(y,\theta)}\psi(y,\theta)
                                    \right\rangle_\theta .
\]
Indeed on the unit-boundary kernel the integral equals \(\sigma\) by changing depth variable. It uses the same shear at two prescribed depths and is evaluated on the compressed band. Equivalently the boundary source has overlap \(1/\sqrt\sigma\) and half its static inverse-energy response gives \(\sqrt\sigma\). The latter prescription uses the band resolvent. Distinct spatial momenta do not mix, and the normalized dark direction has zero diagonal Berry connection for real \(T\)-transport. Its mode is \(u=\sqrt\sigma\exp[-i\int E\,dT]\).

One can let \(p\) be a conserved register observable. In the bulk row the conjugated derivative is \(\partial_y-(p-1/2)\partial_y\log B/2\); the coefficients therefore involve at most two powers of this momentum before squaring the row. This extension allows positive preparation on bounded momentum bands. It does not identify the conserved register with a gravitational geodesic momentum by itself. The exponent and unit of shear are model choices. The direct readout above was specified at each fixed momentum and need not be local in its conjugate coordinate.

## Deriving the full dispersion

The eigenvalues of \(N_s^t N_s\) have product one and mean \(1+2s^2\). Rotate the angular variable at each depth. The elementary integral for the regular Legendre solution gives \(w(s)=P_\ell(1+2s^2)\). In particular \(w(0)=1,w'(0)=0\), and
\[
 s(1+s^2)w''+(1+3s^2)w'-4c s w=0,\qquad c=\ell(\ell+1).
\]
All integral weights are positive also when \(c>0\). Put \(L(b)=\int_0^\infty e^{-bs}w(s)ds\). Applying the Laplace transform to the displayed equation gives \(b^2L'''+3bL''+(b^2-4c)L'+bL=0\). Boundary terms use \(w(0)=1,w'(0)=0\). Since \(\sigma=T L(2kT)\), this is
\[
 \sigma'''+4(k^2-c/T^2)\sigma'+4c\sigma/T^3=0 .
\]
Its first integral \(2\sigma\sigma''-(\sigma')^2+4(k^2-c/T^2)\sigma^2\) equals one by taking \(T\to\infty\), using the Taylor expansion of \(w\) at zero in the positive Laplace integral. Differentiating the actual compressed mode therefore gives
\[
 u''+[k^2+(1/4-p^2)/T^2]u=0 .
\]
The large-time variance tends to \(1/(2k)\), so the two independent Bessel waves cannot have an interference term in their variance. Their Wronskian and the sign of the phase select \(u=\sqrt{\pi T}H^{(2)}_{|p|}(kT)/2\) up to a fixed phase. The real Riccati frequency of this field may be negative at low \(kT\). The underlying one-particle phase rate \(1/(2\sigma)\) remains positive. [Legendre angular integral](https://dlmf.nist.gov/14.12.E7) · [Bessel equation and asymptotics](https://dlmf.nist.gov/10.17).

For example, \(p=3/2\) gives \(\ell=1\) and \(w=1+2(y/T)^2\) exactly, so \(\sigma=[1+(kT)^{-2}]/(2k)\). This exceeds the variance ceiling of the nonnegative-mass model at every momentum. At \(p=0\) the angular model and the original two-Gaussian construction give identical uniform two-point modes with different auxiliary degrees of freedom.

The strong-penalty construction uses ordered limits as in the earlier model. At fixed finite regulators and an isolated kernel, take the penalty to infinity on a compact interval of external times, and then remove the angular, depth and lattice regulators mode by mode. The finite-depth kernel has the additional Dirichlet image. Its polynomially weighted error decays exponentially for fixed \(k>0,T,p\). No common infinite-cutoff gap or normal outgoing homogeneous oscillator is required by this claim. The construction realizes the state on each background; its feedback on a quantum register must be tested separately. [Numerical checks](scripts/tensor_gowdy_shear_backreaction.py).
