# What a common-cone vacuum selects on a curved slice

The mass coupling between two Weyl systems gives an exact positive energy for the difference of their full spatial hopping operators, including on a curved inhomogeneous slice. The energy of a common geometry survives as a separate term. A spectrum of ordinary minimally coupled particles gives it a finite conventional Einstein coefficient under covariant matching. A homogeneous expansion test distinguishes that coefficient from the response of the bare finite-cutoff Hamiltonian.

## A finite curved-slice bound

Use two finite Hermitian Weyl operators \(D_A,D_B\) on equal-dimensional spin spaces, and a prescribed unitary identification of their spin frames. Work in the identified spaces (equivalently replace \(D_B\) by \(U D_B U^\dagger\)). The one-particle fermion matrix, with mass \(m>0\), is

\[
 h=\begin{pmatrix}D_A&mI\\mI&-D_B\end{pmatrix}.
\]

Attach two real scalar oscillators per scalar lattice degree of freedom on each side with squared frequencies \(K_s+m^2\), where \(K_s\ge0\) is its spatial scalar stiffness. With a half-filled symmetric zero of energy the fermion ground energy is \(-\operatorname{Tr}|h|/2\). Ordinary negative-level filling gives this same energy if \(\operatorname{Tr}D_A=\operatorname{Tr}D_B\), and otherwise adds the explicit term \(\operatorname{Tr}h/2\). Put

\[
 E_{\rm self}(s)=\operatorname{Tr}_{0}\sqrt{K_s+m^2}
       -\tfrac12\operatorname{Tr}_{\rm spin}\sqrt{D_s^2+m^2}.
\]

The exact many-body ground energy is \(E_{\rm self}(A)+E_{\rm self}(B)+L\), where the extra trace convention, if used, is as above. Deleting the off-diagonal blocks of \(h^2\) gives \(T=\operatorname{diag}(D_A^2+m^2,D_B^2+m^2)\) and \(Y=h^2-T\) has off-diagonal blocks \(m(D_A-D_B)\). Then

\[
 L=\tfrac12\big[\operatorname{Tr}\sqrt T-\operatorname{Tr}\sqrt{T+Y}\big]
 \ \ge\ \frac{m^2}{8\|h\|^3}\operatorname{Tr}(D_A-D_B)^2.
\]

Indeed \(\operatorname{Tr}[(2\sqrt T)^{-1}Y]=0\). On \(0<X\le bI\) the Hessian of \(\operatorname{Tr}\sqrt X\) is at most \(-\operatorname{Tr}Y^2/(4b^{3/2})\) in direction \(Y\). In an eigenbasis the coefficients are the divided differences of \(1/(2\sqrt x)\), bounded above by its derivative at \(b\). The segment from \(T\) to \(h^2\) lies in \([0,\|h\|^2 I]\). Taylor's integral remainder gives the inequality, using a positive regularization at a zero endpoint. Thus \(L=0\) exactly when the identified operators agree. The scalar stiffness can be the ordinary scalar Laplacian. Its difference from the square of the spin operator contributes to \(E_{\rm self}\).

For example take the symmetric centered nearest-neighbor Weyl hopping \(\sum_j\{\sigma\cdot E^j,S_j\}/2\), where \(S_j=(T_j-T_j^\dagger)/(2ia)\). For at least three sites per direction the off-diagonal entries give exactly

\[
 \|D_A-D_B\|_{\rm HS}^2
 = \frac{1}{4a^2}\sum_{x,j}
       |\delta E^j(x)+\delta E^j(x+a e_j)|^2
\]

when the Weyl operators contain only the displayed hopping. Onsite terms contribute their separate squared norms. Bounded smooth coframes give \(\|h\|\le C/a\) at fixed mass. For a fixed Fourier window the face averages have a uniformly bounded inverse there, so \(L\ge c m^2 a^{-2}\|\delta E\|_{L^2_h}^2\), where the measure in the discrete norm is \(a^3\) per site. A staggered endpoint modulation can evade the midpoint average outside that window. Local spin gauge covariance requires consistent connection/transport data in both operators. A fixed identity mass bridge measures their difference in the specified spin frame.

This is a bound on the relative term. At equal geometries and identical endpoint content the full ground energy is stationary against opposite variations by exchange symmetry. Stability against such variations requires that their other contributions to the negative Hessian be smaller than the positive bound. A prescribed finite continuum common Einstein coefficient alone gives no uniform finite-cutoff Hessian estimate.

## A covariant comparison using only physical particles

In the smooth common spacetime assume ordinary minimal coupling to the same prescribed metric and its spin connection. One selector edge then contains four real scalars and one massive Dirac fermion. In Euclidean signature write the vacuum effective action as a sum of logarithmic determinants. The coefficients in the table absorb the determinant factors and statistics. Here the heat trace of \(\nabla^*\nabla+E\) has local coefficient \(\operatorname{tr}(R/6-E)\).

| Physical particles | Determinant contribution | Rank coefficient | Coefficient of \(R\) |
|---|---|---:|---:|
| One real scalar | \(\frac12\log\det(\Delta_0+m^2)\) | \(1/2\) | \(1/12\) |
| One Dirac | \(-\frac12\log\det(\nabla^*\nabla+R/4+m^2)\) on four spin components | \(-2\) | \(1/6\) |
| One massive Proca | \(\frac12[\log\det(\Delta_1+m^2)-\log\det(\Delta_0+m^2)]\) | \(3/2\) | \(-1/4\) |

For the Proca determinant the scalar factor enforces the longitudinal constraint, leaving three positive physical polarizations. Its Ricci term follows from the Hodge identity on one-forms. The classical action uses \(dA\) and the positive mass. In field space the negative determinant sign of a Dirac fermion is the ordinary Grassmann sign. [Massive vector determinant](https://arxiv.org/abs/1703.00526) · [Induced gravity from physical matter spectra](https://arxiv.org/abs/hep-th/9607104)

Use one selector at mass \(M\) and one at \(\sqrt3 M\). At mass \(\sqrt2M\) add four Procas and three Diracs to **each** endpoint. All masses have zero net rank. The three curvature weights are \(w=(1/2,-1,1/2)\). They have \(\sum w=\sum w m^2=0\), though every physical species has positive norm. On the common geometry the cosmological heat coefficient cancels within each mass, and

\[
 C_{\rm EH}=\frac1{(4\pi)^2}\int_0^\infty
 \frac{\tfrac12 e^{-M^2 s}(1-e^{-M^2 s})^2}{s^2}\,ds
 =\frac{M^2}{(4\pi)^2}\left(\frac32\log3-2\log2\right)>0 .
\]

The proper-time definition of \(\log\det\) gives \(-C_{\rm EH}\int R\,dV\) in Euclidean signature, hence \(+C_{\rm EH}\int \sqrt{-g}R\) in conventional Lorentzian normalization. Integrating by parts and applying the exponential difference integral proves the equality. The derivative expansion assumes curvature and external frequencies small in mass units. Coefficients of curvature squared generally require separate renormalization. The additional particles are pinned to separately specified endpoint geometries. They give contributions to each endpoint energy and leave the exact relative term of the two selector masses intact. This heat definition assumes the continuum covariant regulator and counts one Dirac species per stated multiplet. A centered spatial lattice has additional cones; its finite-matrix test below does not establish this matching.

## A common expansion distinguishes the two time prescriptions

Let \(q_{ij}=e^{2\sigma(t)}\delta_{ij}\) on a compact flat slice with unit lapse and comoving cutoff. Canonical quantization of a minimally coupled real scalar gives, for each real mode of coordinate momentum \(p\), inertia parameter \(Z=e^{3\sigma}\) in \(H=P^2/(2Z)+Z\omega^2 Q^2/2\), with \(\omega^2=m^2+e^{-2\sigma}|p|^2\). Its vacuum connects to its second excited state. The spectral formula \(2\sum_{n>0}|\langle n|\partial_\sigma H|0\rangle|^2/(E_n-E_0)^3\) gives

\[
 I_p=\frac{(\partial_\sigma\log(Z\omega))^2}{8\omega}
 =\frac{(3-e^{-2\sigma}|p|^2/\omega^2)^2}{8\omega}\ge\frac1{2\omega}.
\]

At \(\sigma=0\) the eight real scalars in the two selector masses alone give \(I/V=\Lambda^2/\pi^2+O(M^2\log(\Lambda/M))\) with a spherical cutoff in the infinite-volume mode integral. Every independent passive Hamiltonian coupled through \(\sigma\) adds a nonnegative spectral contribution. For the four-dimensional Einstein action above, the corresponding coefficient of \(V\dot\sigma^2/2\) at flat space is \(-12 C_{\rm EH}\), after removal of the time endpoint term. A mere static vacuum-energy shift cannot alter the measured inertia. Consequently the flat lock and the covariant heat coefficient together do not derive the time coupling of a microscopic common metric. The gap persists even for slowly varying geometries below the matter production threshold. Obtaining the target sign requires a change to the time response, such as a derived gravitational constraint or additional time-derivative contributions. [Microscopic mass response](https://arxiv.org/abs/1309.6354) · [Physical-time Hodge test](HODGE_LORENTZIAN_KINETIC.md)

The numerical check uses a genuine curved spatial slice \(e^{2f(z)}dx^2+e^{-2f(z)}dy^2+dz^2\). The two transverse spin-connection contributions to the contracted spatial Dirac operator cancel since the logarithmic scale derivatives are \(f'\) and \(-f'\). At \(m=1\), \(f_A=0.17\sin z,\ f_B=-0.08\sin z\) on a \(3\times3\times5\) grid, the full spin and scalar matrices give a relative energy \(0.0404139\) above its lower bound \(0.0292506\). The equal-geometry energy is nonzero and its extra relative term vanishes to roundoff. The script separately checks the three heat coefficients, the proper-time integral, and the eight-scalar inertial divergence. [Executable check](scripts/tensor_curved_cone_multiplets.py)
