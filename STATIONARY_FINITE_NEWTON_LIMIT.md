# Fixed Newton coupling as the stationary carriers become heavy

For the signed scalar–Proca microscopic Hamiltonian, an ordered regulator limit gives a finite **absolute** stationary Einstein coefficient with zero volume term. No division of the full energy by a divergent mass scale is necessary. The same scaling gives a growing dynamical response of the unrestricted volume coordinate, which survives even if only momenta below the lightest mass are counted. [Local Hamiltonian and stationary determinant](STATIONARY_SIGNED_VACUUM.md)

Replace the squared masses by \(X,X+d,X+2d,X+3d\), with \(X,d>0\), and keep weights \((-1,3,-3,1)\). The first three mass moments still vanish. The exact proper-time weight is \(w(t)=e^{-Xt}(1-e^{-dt})^3\). In units with \(\hbar=c=1\) fix a positive number \(L_N\) of mass dimension two. Choose \(d=d(X)\) by
\[
 I_1=\int_0^\infty {w(t)\over t^2}\,dt=L_N .
\]
For fixed \(X\), the integral is continuous strictly increasing from zero to infinity as \(d\) runs over positive values. The latter follows by setting \(y=dt\) and using dominated convergence in \(I_1/d\). With \(S=t_1+t_2+t_3\) on the unit cube the exact identities are
\[
 I_1=d^3\int_{[0,1]^3}{d^3t\over (X+dS)^2},\qquad
 I_2=\int_0^\infty{w(t)\over t}\,dt
 =2d^3\int_{[0,1]^3}{d^3t\over (X+dS)^3}.
\]
It follows by rescaling that \(d/X\to0,\ d^3/X^2\to L_N\). Moreover \(I_2\le2L_N/X\), and \(\int w(t)\,dt\le6L_N/X^2\). The mass spacings and multiplicities are explicit calibration inputs. Newton's constant can be specified by \(L_N=2\pi/G\).

Take the local cochain continuum limit for each \(X\) first. On smooth compact positive static backgrounds, and in the controlled stationary neighborhood of zero shift, the uniform heat remainder then gives
\[
 E_X[q,N,\beta]=-{L_N\over32\pi^2}
 \int N\sqrt q\,[R_q+K_{ij}K^{ij}-K^2]\,d^3x+O_{q,N,\beta}(X^{-1}).
\]
The same bound holds for the first two parameter derivatives on smooth bounded compact families in that neighborhood, by the differentiated parametrix. For heat times beyond a fixed small time the massive weight is exponentially suppressed, uniformly as \(d/X\to0\). Thus energy, stationary forces and susceptibilities converge with the absolute normalization indicated. All fast thresholds tend to infinity. This is a stationary effective-action limit on geometries coupled to the microscopic Hamiltonian. It places no quantum measure on the geometric variables.

The limit also distinguishes two explanations of the failure to obtain physical gravity. The spurious pair produced by a resonant coordinate pulse is pushed to arbitrarily high frequency as \(X\to\infty\). But the adiabatic low-frequency response to homogeneous scale variation remains incompatible with the required finite Einstein coefficient if the scale is promoted to an unconstrained passive coordinate. At the lightest mass the actual model contains three positive real scalar oscillators per momentum. For one of them at \(q=e^{2\sigma}I,\ N=1,\beta=0\) the inertia per oscillator at \(\sigma=0\) is
\[
 {1\over8\sqrt{p^2+X}}\left(3-{p^2\over p^2+X}\right)^2 .
\]
This follows from the vacuum-to-two-quantum matrix element or the adiabatic formula for an oscillator of inertia \(e^{3\sigma}\) and frequency \((e^{-2\sigma}p^2+X)^{1/2}\). Just the three real scalars with \(|p|\le\sqrt X\) give inertia per unit volume at least \(25X/(64\sqrt2\,\pi^2)\) in the thermodynamic continuum. Other independent physical sectors add nonnegative spectral weights. The microscopic regulator must resolve these momenta in the stated order of limits. A coordinate-dependent but momentum-independent local squeezing would replace 3 by some normalization slope \(a\). Its best possible value for one species leaves the strictly positive bound
\[
 {X\over16\pi^2}\inf_a\int_0^1
 {u^2\,du\over\sqrt{1+u^2}}\left(a-{u^2\over1+u^2}\right)^2
 \simeq 2.44579\times10^{-5}\,X .
\]
This is a weighted variance of a nonconstant function. The Lorentzian homogeneous off-shell ADM inertia at this fixed Newton coefficient is finite and negative. Hence moving the masses out of reach, while calibrating the absolute stationary curvature correctly, cannot by itself include the missing gravitational time constraint or yield vacuum radiation. [Physical-time inertia test](HODGE_LORENTZIAN_KINETIC.md) · [Mass calibration, shear convergence and variance check](scripts/tensor_stationary_finite_newton.py)

A spatially varying transverse, traceless wave gives a physical polarization test with the volume held exactly fixed. Its stationary stiffness converges to the Einstein value, while three physical scalar sectors alone give a lower bound on its inertia that grows linearly with the smallest squared mass. [Gravitational-wave inertia calculation](STATIONARY_TT_WAVE_TEST.md)
