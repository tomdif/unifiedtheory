# A spatial shear measurement rules out a unitary covariant extension of the exact stationary response

The signed scalar–Proca Hamiltonian reproduces a stationary Einstein term. Its exact finite-mass response also predicts the mixed force between **two static, disjoint shear sources**. The sign of that force rules out a local Lorentz-invariant positive-Hilbert-space matter theory with a Hermitian stress tensor that retains the same full stationary response. The obstruction can be measured entirely at zero temporal frequency. [Stationary construction](STATIONARY_SIGNED_VACUUM.md)

On infinite flat space choose sources for \(T_{xy}\) which are uniform in time, \(x\) and \(y\), and separated along \(z\). Use connected-response sign, so the observable is minus the cross Hessian of the Euclidean generating functional in disjoint sources, up to a positive convention for their normalization. Source seagulls and polynomial contact terms have no cross contribution at positive separation. A flat Lorentz-invariant positive theory in its vacuum has a nonnegative spectral measure in this polarization. After Euclidean continuation \(T_{xy}\) is even under \(z\) reflection. Equivalently a transfer sum with separation \(L>0\) weights squared matrix elements by positive exponentials. The uniform directions can be regulated by broad smearings and a density per parallel volume.

The stationary functional on real spacelike momentum agrees with the corresponding signed combination of free covariant determinants. Its off-contact connected response is therefore the same signed sum of the individual free-field responses. In a fixed positive normalization the physical Proca spectral density minus three scalar densities is \(s^2(1+8\mu/s)\sqrt{1-4\mu/s}\) above \(s=4\mu\), where \(\mu=m^2\). This follows by summing the physical polarizations. Its use here computes a spatial transform of individually unitary free theories; it assumes no timelike continuation of the microscopic proxy itself. [Polarization sums and conventions](HODGE_LORENTZIAN_STRESS_TEST.md)

Fourier transforming \(1/(q_z^2+s)\) at positive \(L\) gives \(e^{-\sqrt{s}L}/(2\sqrt{s})\). For each positive difference define
\[
 G_\mu(L)=\int_0^\infty dp\,p^2(p^2+12\mu)e^{-L\sqrt{p^2+4\mu}} .
\]
The substitution \(s=p^2+4\mu\) gives this expression with the same positive normalization at each mass. With \(c=(-1,3,-3,1)\), \(\mu_j=jM^2\), the actual signed spatial signal is \(\mathcal G(L)=\sum_jc_jG_{\mu_j}(L)\). By scaling \(p\) and using the threshold in the lightest integral,
\[
 {\mathcal G(L)\over G_{M^2}(L)}
 \le -1+3\,2^{5/2}e^{-2(\sqrt2-1)ML}+32e^{-2ML}.
\]
It is strictly negative for every \(L\ge5/M\). The numerical ratio at \(L=5/M\) is \(-0.864862485\), with an analytical upper bound \(-0.728903924\). Smooth nonnegative source profiles supported on separated parallel slabs give the same sign if their minimum separation is at least \(5/M\). Any covariant theory that preserves all these stationary forces inherits the wrong spatial reflection sign. Altering only the response at explicitly time-dependent sources cannot fix this result and preserve Lorentz covariance. The original laboratory Hamiltonian has an ordinary positive Hilbert space in its chosen external time.

There is also a derivative test on the spacelike correlator at \(z=q_z^2=0\). Write its noncontact dispersive Taylor coefficients as \((-1)^n I_n\). For \(n\ge3\) the individual free-field integrals converge and
\[
 I_n=
 \left[\mathrm B(n-2,3/2)+2\mathrm B(n-1,3/2)\right]
 \sum_j c_j(4jM^2)^{2-n}<0 .
\]
For \(r=n-2>0\), the signed sum of \(j^{-r}\) is a negative Laplace integral with factor \(e^{-t}(1-e^{-t})^3\). In particular \(I_3=-3/(40M^2)\) in the displayed normalization. A positive measure gives \(I_n\ge0\). A polynomial subtraction can mask finitely many Taylor tests; the separated-source test is independent of such subtractions. [Executable spatial and moment checks](scripts/tensor_stationary_shear_positivity.py)

This result concerns the absolute stationary responses of the specific microscopic construction at finite \(M\). At fixed macroscopic separation the discrepant massive signal tends to zero exponentially as \(M\to\infty\); the normalized leading Einstein functional survives. A fully dynamical gravitational vacuum could have other stationary observables beyond that leading term. A comparison of two physical theories can also have signed force differences, whereas the positivity requirement here concerns a single absolute stress response.
