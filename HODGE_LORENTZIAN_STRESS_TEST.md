# A real-time stress test of the four-dimensional Hodge determinant

There are two different four-dimensional experiments. In the Hodge ground-energy construction a spatial operator on a Riemannian four-manifold evolves in an additional time. A possible spacetime experiment would use a four-dimensional Gaussian matter determinant and test it by coupling to a real, conserved stress source. For the direct logarithmic replacement of the mass-filtered Hodge functional, the latter experiment gives **negative absorptive stress weight** over a finite timelike interval. The obstruction is independent of the sign chosen for the induced Einstein term. [Four-space ground energy](HODGE_VACUUM_CURVATURE.md)

## The finite Einstein term of the logarithmic functional

On a smooth closed four-dimensional Euclidean geometry put \(W_p(x)=\tfrac12\log\det(\Delta_p+x)\), with \(x>0\) denoting squared mass. Use the signs \(c=(-1,3,-3,1)\) and form
\[
 \Gamma_M[g]=\sum_{j=1}^4 c_j\{4W_0(jM^2)-W_1(jM^2)\}.
\]
The mass difference makes the proper-time integral convergent and the bundle ranks cancel its volume term. With the Laplacian and curvature conventions of the Hodge construction, the leading local term is
\[
 \Gamma_M[g]=\frac{M^2(9\log3-14\log2)}{32\pi^2}\int R\,dV+O(1)
\]
at large \(M\) on each fixed smooth closed background. Indeed the scalar-minus-one-form heat coefficient of order \(t\) is \(+R\), and its proper-time factor after rescaling is \(\int_0^\infty e^{-t}(1-e^{-t})^3dt/t^2=9\log3-14\log2>0\). A conventional positive Newton constant gives a negative coefficient in the Euclidean action; reversing the sign of the whole functional can match it.

## Two incompatible spectral signs

For a physical minimally coupled massive Proca particle the metric determinant is \(W_P=W_1-W_0\) up to local normalization conventions. The scalar subtraction accounts for the constraint on the massive vector. At a given mass the candidate Hodge combination is therefore \(3W_0-W_P\). A real scalar and a Proca particle each have positive stress spectral measure. A difference of their responses need not have that property. [Buchbinder, de Paula Netto and Shapiro, massive vector quantization on curved backgrounds](https://arxiv.org/abs/1703.00526)

Choose timelike rest momentum with invariant \(s>0\), and project the spatial stress onto its traceless spin-two part. Write \(r=x/s\). Up to one positive common normalization, the two-particle spectral densities for one real scalar and one real Proca field are
\[
 \rho_0=s^2(1-4r)^{5/2},\qquad
 \rho_P=s^2(13+56r+48r^2)\sqrt{1-4r}
\]
above \(s=4x\); both vanish below threshold. A scalar curvature improvement contributes a pure spatial trace in this rest frame and leaves this test intact. A direct calculation takes particle momenta \((\sqrt{s}/2,0,0,\pm k)\) with \(k^2=s/4-x\). Projecting the scalar stress gives squared norm \(8k^4/3\). Summing the projected Proca stress over its nine polarization pairs gives \(8(13k^4+40k^2x+30x^2)/3\). The common two-body phase space supplies the square root. The same polynomials appear in the spin-two decay widths in [Bernal et al., equations A5 and A7](https://doi.org/10.1103/PhysRevD.97.115020).

Their difference simplifies to \(\rho_P-3\rho_0=10s^2(1+8r)\sqrt{1-4r}\). Consider the sign convention of \(-\Gamma_M\), which weights this difference by \(c_j\). Dividing out the common positive factor, its absorptive weight is
\[
 \sum_{j:\,4jM^2<s}c_j\left(1+\frac{8jM^2}{s}\right)
                     \sqrt{1-\frac{4jM^2}{s}} .
\]
At \(s=5M^2\) this is \(-13/(5\sqrt5)\); at \(s=10M^2\) it is \((39-9\sqrt3)/(5\sqrt5)>0\). Continuity gives open intervals of opposite sign. For \(\Gamma_M\) the signs are reversed. For a Hermitian stress source in a positive Hilbert space this cut is a sum of squared matrix elements with positive weights. Hence **neither orientation is the absolute metric generating functional of a reflection-positive matter theory**, regardless of how its particles might be represented. Local geometric counterterms have no absorptive part at these positive timelike invariants. This argument applies to the stated four-dimensional logarithmic functional. It leaves the original positive external-time Hamiltonian's role as a static experiment intact.

The sign change persists for **every nontrivial finite zero-sum mass filter** on this Hodge combination. For \(x>0\) write \(g_x(s)=(1+8x/s)\sqrt{(1-4x/s)_+}\), where the positive part imposes the two-particle threshold. The elementary identity
\[
 s^{-1/2}g_x(s)=2\frac{d}{ds}\left[\sqrt s\,(1-4x/s)_+^{3/2}\right]
\]
holds through the threshold. For any real coefficients \(c_i\) summing to zero, the weighted primitive vanishes at zero and falls as \(O(s^{-1/2})\) at infinity. Therefore \(\int_0^\infty s^{-1/2}\sum_i c_i g_{x_i}(s)\,ds=0\), with absolute convergence. After combining equal masses, a nonzero coefficient at the lightest surviving threshold gives an interval where the integrand has its sign. The zero integral forces an interval of the opposite sign. No choice of mass spacings or positive overall Newton normalization within this class removes the obstruction.

The same expression has a unitary interpretation as a *contrast*. Prepare two theories with twelve real scalars and four Proca particles each. In the first, use \(3c_j\) scalars at masses with \(c_j>0\) and \(-c_j\) vectors at masses with \(c_j<0\). In the second, interchange each triplet of scalars with one vector. These are different positive mass assignments for the same inventory of Lorentz representations. Both have the same counts of physical polarizations at every mass and the same free flat dispersion at each such mass. Their curved-background determinant difference is exactly \(\Gamma_M\), with a common regulator and the same convention for independent bare geometry terms. A contrast of two positive spectral measures can have either sign.

## A positive single-setting benchmark for the Einstein term

The repository already gives a different covariant construction with physical Lorentz representations, following Frolov and Fursaev. It uses two minimal multiplets. Multiplet \(A\) contains four real scalars and one Dirac fermion. Multiplet \(B\) contains four Proca fields and three Dirac fermions. Each multiplet cancels the flat zero-point term at a common mass, while their signed Ricci heat weights are \(+R\) and \(-R\), respectively. With one \(A\) at \(M^2\), two \(B\) at \(2M^2\), and one \(A\) at \(3M^2\), the Euclidean induced term is
\[
 -\frac{M^2(3\log3-4\log2)}{32\pi^2}\int R\,dV .
\]
This is the existing \(X=2M^2,\ d=M^2\) specialization. In the heat trace the Ricci weights combine as \(e^{-t}(1-e^{-t})^2\) after rescaling; its integral against \(dt/t^2\) is \(3\log3-4\log2>0\). All physical scalar, spinor and vector production probabilities add in the absolute timelike stress spectrum, including for fermions. The sign of a fermionic functional determinant in the Euclidean action does not reverse its production probability. The full absolute determinant still needs curvature-squared renormalization. An independently chosen bare Einstein term shifts the total coupling. [Existing calculation and assumptions](FOUR_SPIN_CROSSED_EXCHANGE_KINETIC.md) · [Frolov and Fursaev, induced gravity with vector fields](https://arxiv.org/abs/hep-th/9806078)

This benchmark supplies a reflection-positive matter sector in flat space and a covariant nonlinear Einstein term for a prescribed smooth metric. Its input scalar, Proca and Dirac kinetic operators use the same Lorentzian metric. Their shared propagation cone is a consequence of that choice. Obtaining both the metric and its causal cone from an independently specified microscopic vacuum remains an additional dynamical requirement.

The independent executable contracts all physical Proca polarizations, verifies both cut signs using exact radicals, and checks both proper-time coefficients to 45 decimal places. [Polarization and proper-time checks](scripts/tensor_hodge_lorentzian_cut.py)
