# Do the occupied-band lapse charges admit a physical state?

At finite stiffness the actual ground of the screened two-orbital detector has no simultaneous sharp local lapse charges on a fixed geometry. Its response to a slowly changed lapse can tend to zero while its fluctuations under the same local energy operator grow. An alternative finite-range hopping uses particle and hole exclusion to give the detector a common local eigenspace. Even after that improvement, the finite-mass metric constraints have a nonzero mutual bracket on data satisfying all the proposed constraints. [The volume-screen Hamiltonian and physical lapse](VOLUME_SCREEN_INDUCED_CURVATURE.md)

## The actual affine clock at finite stiffness

Fix a finite connected spatial mesh and metric, \(A=M^2+D>0\), \(D=-\Delta_q\) in a site half-density basis, mixing \(\epsilon>0\), energy gain \(\eta>0\), and stiffness \(\Lambda>0\). Use one particle per site on average, with two orbitals per site and conserved total particle number. The local rows and the Hamiltonian for a spatial multiplication operator \(N\) are
\[
 b=A c_1+\epsilon c_2,\qquad H[N]=\Lambda b^\dagger N b-\eta c_1^\dagger N c_1 .
\]
All claims in this section concern this affine Hamiltonian, including its slow orbital term. Its true ground generally differs from the determinant filling the kernel of \(b\). A different experiment coupling a pair-creation amplitude to \(\sqrt N\) makes a nonlinear Hamiltonian in \(N\) and has a different susceptibility.

For \(A\)-eigenvalue \(u\), set \(d(u)=\Lambda(u^2+\epsilon^2)-\eta\) and let \(e_\pm(u)\) be the roots of \(e^2-d(u)e-\eta\Lambda\epsilon^2=0\). There is one eigenvalue of each sign. The ground of \(H[1]\) at the specified filling is unique. Define
\[
 \tanh(2\varphi_u)=\frac{2\sqrt{\eta/\Lambda}\,u}{u^2+\epsilon^2+\eta/\Lambda},\qquad
 W_{vu}= e_+(v)|e_-(u)|\sinh^2(\varphi_v-\varphi_u).
\]
For any real spatial perturbation \(F\), its variance and the second derivative of the true relaxed ground energy at uniform lapse \(n>0\) are
\[
 \|[H[F]-\langle H[F]\rangle]\Omega\|^2=\sum_{uv}|F_{vu}|^2W_{vu},\qquad
 -\frac n2 E''_{nI}[F,F]=\sum_{uv}\frac{|F_{vu}|^2W_{vu}}{e_+(v)+|e_-(u)|}.
\]
Eigenvectors, including degeneracy labels, are summed here. To prove both identities form
\[
 Y_u=\begin{pmatrix}\sqrt\Lambda\,u&\sqrt\Lambda\,\epsilon\\ \sqrt\eta&0\end{pmatrix},
 \qquad J=\mathrm{diag}(1,-1).
\]
The one-particle lapse matrix between spatial levels is \(F_{vu}Y_v^\dagger JY_u\). At a uniform lapse the two normalized band eigenvectors \(w_\pm\) map under \(Y\) to \(J\)-orthogonal columns of squared norms \(e_+,e_-\). Normalize them by \(\sqrt{|e_\pm|}\) and choose their signs. They are the time and space columns of a real hyperbolic rotation. Twice the off-diagonal of \(YY^\dagger\) divided by its trace gives \(\tanh(2\varphi)\). Each occupied-to-empty amplitude therefore has squared magnitude \(|F_{vu}|^2W_{vu}\). Slater particle–hole orthogonality gives the variance, and ground-state perturbation theory supplies the energy denominator.

A weight vanishes exactly for \(u=v\) or \(uv=\epsilon^2+\eta/\Lambda\). Under the sufficient condition \(M^4>\epsilon^2+\eta/\Lambda\), the Hessian nullspace consists precisely of \([A,F]=0\). For site multiplication on a connected stencil this forces \(F\) constant. The affine clock's Hessian thus has rank one less than the site count. The constant direction has zero curvature by positive homogeneity. This rank persists near any positive uniform lapse. If one first eliminates the fermions by their static ground energy and gives the lapses primary momenta \(p_N=0\) with no kinetic term, the secondary equations are \(C_x=\partial H_{\rm eff}/\partial N_x=0\). The matrix of their brackets with \(p_N\) contains this Hessian. Fixing the overall lapse normalization, the relative lapse directions and their equations are second-class pairs and locally determine the relative clock profile. Overall time scaling remains free if all the other slow terms are linear in lapse. This is a statement about the adiabatic effective Hamiltonian. In the full uneliminated fermionic system the microscopic lapse coupling is exactly affine.

There is also a direct constraint test on the true fixed-geometry Hilbert space. Subtract from each site charge its mean in \(\Omega\), writing \(C[F]\) for the centered charge. Since \(C[1]=H[1]-E_0\ge0\) has one ground state, the charges for all sites could have a common zero only in that state. A nonconstant \(F\) excludes it. More quantitatively let \(t=\|C[F]\Omega\|\), \(L=\|C[F]\|\), and let \(G>0\) be the many-body gap of \(C[1]\). For every normalized state,
\[
 \langle C[1]^2+C[F]^2\rangle\ \ge \frac{t^2}{1+(L/G)^2+t^2/G^2}.
\]
Writing \(Q=1-|\Omega\rangle\langle\Omega|\) gives \(\|Q\psi\|\le\|C[1]\psi\|/G\) and \(t|\langle\Omega,\psi\rangle|\le\|C[F]\psi\|+L\|Q\psi\|\). Squaring proves the bound. At fixed mesh and other parameters \(L=O(\Lambda)\), \(G\) grows linearly in \(\Lambda\), and \(t\) has a strictly positive limit below. Thus simultaneous approximate zero charges are excluded even as the gap tends to infinity at that mesh. This bound is not uniform over growing meshes. It permits a distinct joint constraint if a dynamical metric acts on the fermion eigenvectors.

## A local charge can have divergent variance in the curvature limit

Taking \(\Lambda\to\infty\) on the true ground at fixed mesh gives
\[
 W_{vu}\ \longrightarrow \eta^2\epsilon^2\frac{(v-u)^2(uv-\epsilon^2)^2}
 {(u^2+\epsilon^2)^3(v^2+\epsilon^2)} .
\]
This follows by using \(e_+(v)\sim\Lambda(v^2+\epsilon^2)\), \(|e_-(u)|\sim\eta\epsilon^2/(u^2+\epsilon^2)\), and \(\varphi_u\sim\sqrt{\eta/\Lambda}\,u/(u^2+\epsilon^2)\). The extra denominator in the relaxed energy Hessian makes that Hessian tend to zero. Evaluating the *unbounded-in-the-limit charge* on the bare dark determinant before this limit need not give the same variance.

In flat continuum infinite-volume Fourier normalization take \(u=p^2+M^2\), \(v=(p+k)^2+M^2\). The ratio of this last kernel to \(\eta^2\epsilon^2(v-u)^2/u^4\) is
\[
 \frac{(1-\epsilon^2/(uv))^2}{(1+\epsilon^2/u^2)^3(1+\epsilon^2/v^2)}
 =1+O(\epsilon^2/M^4)
\]
uniformly in momentum. A Fourier component of unit norm per volume therefore contributes variance density
\[
 \eta^2\epsilon^2\left(\frac{|k|^2}{48\pi M^3}
                   +\frac{|k|^4}{64\pi M^5}\right)[1+O(\epsilon^2/M^4)] .
\]
The angular integral uses \(v-u=2p\cdot k+k^2\), with \(\int d^3p/[(2\pi)^3u^4]=1/(64\pi M^5)\) and \(\int p^2d^3p/[(2\pi)^3u^4]=1/(64\pi M^3)\). A real cosine with unit amplitude has half that response. The integrands are integrable at high momentum. The same ordered flat continuum result for nearest-neighbor lattices uses \(\lambda_a(p)\asymp p^2\) in the first zone and \(|\lambda_a(p+k)-\lambda_a(p)|\le C_k(1+|p|)\) for fixed physical \(k\). After taking the stipulated stiffness and spatial cutoff limits, the calibration \(\eta\epsilon^2=96\pi a M^3\) gives leading variance density \(192\pi a^2 M^3|k|^2/\epsilon^2\). A geometric volume subtraction changes none of the off-band amplitudes. Sending \(\epsilon\) to zero at fixed \(\eta\epsilon^2\) enhances this effect. The calculation addresses a bare instantaneous local charge. Dressed charges or finite-time measurements are different observables.

## Exact absence of detector fluctuations with two orthogonal CAR rows

There is a finite-range change of the slow hopping that avoids this particular difficulty. Keep \(b\), set \(d=-\epsilon c_1+A c_2\), and choose \(z=\epsilon r(A)d\), with \(r\) any real polynomial. For every two sites \(\{b_x,z_y^\dagger\}=0\), including at nonuniform geometry. Use
\[
 H_r[N]=\Lambda b^\dagger Nb-\eta z^\dagger N z .
\]
For positive lapse the bright one-particle subspace has strictly positive energy and the dark subspace is nonpositive. At the stated total filling all dark levels are occupied. The same determinant is therefore the unique ground for every positive lapse at finite \(\Lambda\). On it every local charge is exactly scalar, with summed eigenvalue
\[
 E_r[N]=-\eta\epsilon^2\mathrm{Tr}\,N(A^2+\epsilon^2)r(A)^2 .
\]
Equivalently the positive local particle and hole operators \(\Lambda b_x^\dagger b_x+\eta z_x z_x^\dagger\) annihilate the determinant by the CAR. Their reordering adds the metric-dependent scalar \(\eta\{z_x,z_x^\dagger\}\). Including that subtraction in the full energy would also remove the very curvature term intended to constrain the metric.

Finite-range approximations to the original trace can be explicit. For \(\operatorname{spec}A\subset[l,b_0]\), \(l=M^2\), put \(t(x)=(2x-b_0-l)/(b_0-l)\), \(R_k(x)=T_k(t(x))/T_k(t(i\epsilon))\), and define the real polynomial on the real axis by
\[
 r(x)=\left|\frac{1-R_k(x)}{x-i\epsilon}\right|^2 .
\]
The numerator vanishes at \(i\epsilon\), so \(r\) has degree at most \(2k-2\). On the interval \((x^2+\epsilon^2)r(x)=|1-R_k(x)|^2\) and \(\delta=\sup|(x^2+\epsilon^2)r(x)-1|\le2s+s^2\), with \(s\le1/\sinh(2k\sqrt{l/b_0})\). The bound follows from the complex cosine formula for Chebyshev polynomials and \(\operatorname{arcosh}[(b_0+l)/(b_0-l)]=2\operatorname{artanh}\sqrt{l/b_0}\). The absolute trace error is at most \(\eta\epsilon^2\|N\|(2\delta+\delta^2)\mathrm{Tr}(A^2+\epsilon^2)^{-1}\). For mesh spacing \(h\) with \(b_0=O(h^{-2})\), \(k=O((hM)^{-1}\log^2(1/h))\) gives superpolynomially small error and physical row radius \(O(M^{-1}\log^2(1/h))\), which shrinks when \(M\) grows polynomially with \(1/h\) and \(hM\to0\). Fixed smooth metric derivatives also admit this accuracy when the corresponding lattice variations grow polynomially with the cutoff. In the eigenbasis the divided differences of \(R_k\) bound its differentiated Hilbert–Schmidt norm by \(2k^2s\|\delta A\|_{\rm HS}/(b_0-l)\). The row algebra gives exactly zero outgoing vacuum amplitude at each polynomial order. The new acquisition row and its range are additional microscopic choices.

## A lapse bracket on the simultaneous classical constraint surface

Even an exactly affine occupied-band compression leaves the finite physical screening length. Work on large flat three-tori and subtract the measured uniform energy density there, so the compressed flat scalar potential vanishes pointwise. Use the continuum DeWitt kinetic normalization from the screen. Choose \(k=(1,0,0)\), \(l=(0,2,0)\), \(K=k+l\), \(e=(2,-1,0)/\sqrt5\), \(z=(0,0,1)\), and set \(E_+=ee^t-zz^t\), \(E_\times=ez^t+ze^t\). At \(q=I\) use
\[
 \pi(x)=s_0[E_+\cos(K\cdot x)+E_\times\sin(K\cdot x)]
              +2s_0 I/\sqrt3 .
\]
The two transverse polarizations are Frobenius-orthogonal, each of squared norm two. Their combined squared norm is constant. The trace term cancels the scalar kinetic constraint everywhere, and \(K\cdot E_+=K\cdot E_\times=0\) gives zero momentum constraint. Thus these data satisfy all the proposed scalar and momentum equations before evaluating the bracket.

Let \(f_{M,\epsilon}(|k|)\) denote the transverse curvature multiplier in the first metric variation of the actual compressed trace, normalized to the large-mass Einstein coefficient. For lapses \(N=\cos(k\cdot x)\) and \(M_2=\cos(l\cdot x)\), in the infinite-volume limit of the periodic calculation one obtains
\[
 \frac{\{H[N],H[M_2]\}}{\mathrm{Vol}}=
 \frac{2s_0}{5}[f_{M,\epsilon}(1)-f_{M,\epsilon}(2)] .
\]
Indeed after trace reversal the bracket pairs \(2\pi^{ij}\) with \(\cos(k\cdot x)\cos(l\cdot x)[k_i k_j f(1)-l_i l_j f(2)]\). Both quadratic contractions with \(E_+\) equal \(4/5\), and the third cosine has average \(1/4\) against the first two. The homogeneous and sine terms integrate to zero. Adding constants to make both lapses positive has no effect on this example.

For the \(\epsilon=0\) resolvent with \(\eta\epsilon^2\) held fixed the multiplier is explicitly \(3[(\arctan x)/x-1/(1+x^2)]/(2x^2)\), \(x=|k|/(2M)\), strictly decreasing. At fixed \(M>0\) the exact trace and its flat metric derivative depend continuously on \(\epsilon^2\) near zero. At sufficiently small positive \(\epsilon\) the bracket therefore remains nonzero. Convergence of the periodic momentum sums, with torus periods multiples of \(2\pi\), gives finite large tori with nonzero bracket and all constraints satisfied. Equivalently, for fixed \(\epsilon\) one can take transfer momenta in fixed nonzero ratios to progressively larger \(M\), since the dimensionless deformation is \(\epsilon/M^2\). This test uses general lapse profiles and does not contradict a fixed-wavelength classical limit.

For a direct finite-\(\epsilon\) calculation differentiate the half-density Laplacian in a conformal direction. With \(u=M^2+p^2,v=M^2+(p+k)^2\), its vertex in the trace has factor \([p^2+(p+k)^2+k^2/2](u+v)/[(u^2+\epsilon^2)(v^2+\epsilon^2)]\). Integrate over \(p\), subtract the uniform value, and multiply by \(24\pi M^3/k^2\) to obtain the normalized multiplier. At \(M=s_0=1\) the brackets per volume are \(0.134269625,0.130492725,0.113460374\) at \(\epsilon/M^2=0,0.2,0.5\). A nonzero value on the simultaneous zero surface excludes closure into the proposed constraints there, even allowing field-dependent coefficients. Preserving every local lapse as gauge would require extra restrictions or dynamical terms. The screened Hamiltonian tends to classical ADM on fixed smooth scales, but its localized detector energy or a common fermion ground alone does not select all quantum gravitational constraints. [Finite mesh, continuum variance, common ground and on-shell bracket checks](scripts/tensor_shared_dark_lapse_constraints.py)
