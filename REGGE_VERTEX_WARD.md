# What moving a vertex tests about the gravitational clock

Consider a regular Euclidean four-simplex with boundary side \(L\). Add one interior vertex \(O\) and join it to the five boundary vertices. The five radial squared lengths are dynamical. Moving \(O\) freely in a flat realization produces four independent solutions with the same boundary data. A continuous family of stationary solutions must have a tangent in the kernel of the interior Hessian. This gives a direct check on a candidate microscopic curvature action before assigning a Hamiltonian to a normal deformation.

For a standard flat-simplex Regge action with cosmological constant, the four zero eigenvalues lift together. On a symmetric curved stationary branch, with interior deficit \(\delta\), their ratio to the single radial eigenvalue is

\[
\frac{\lambda_{\rm disp}}{\lambda_{\rm rad}}
=\frac{\delta^2}{300}+O(\delta^3)
=\frac{(\Lambda L^2)^2}{57600}+O((\Lambda L^2)^3).
\]

This ratio uses the edgewise Euclidean inner product on the five dimensionless squared lengths. Hessian rank at a stationary point is independent of a nonsingular coordinate choice. The squared-curvature lifting of vertex modes was found numerically on other Regge complexes. The calculation here gives a coefficient on a four-dimensional stationary cell and compares it with an explicit curvature-adapted displacement orbit. [Bahr and Dittrich, *Broken gauge symmetries and constraints in Regge calculus*](https://arxiv.org/abs/0905.1670)

## The stationary cell

Set \(L=1\), let \(s_i=|Oi|^2\), and use
\[
S=\sum_{\rm int}A_t\delta_t+
\sum_{\partial}A_t\psi_t-\Lambda\sum_{\sigma}V_\sigma.
\]
The boundary exterior angles \(\psi_t\) ensure the fixed-boundary variational principle. By the flat Schläfli identity, the radial gradient is \(\sum_t\delta_t\,\partial_i A_t-\Lambda\,\partial_i\sum_\sigma V_\sigma\), summed over the ten interior triangles. On the symmetric line \(s_i=s>3/8\), small offsets from \(s_0=2/5\) are nondegenerate. Put \(w=4s-1,\ v=8s-3,\ \alpha=(2s-1)/v\). Each small simplex has Gram matrix \(G=I/2+(s-1/2)\mathbf1\mathbf1^T\) at its radial apex, volume \(\sqrt v/96\) and interior hinge cosine \(c=(2s-1)/(6s-2)\). Three simplices meet at each interior triangle. Hence each of the five equations reduces to
\[
F=\frac{\delta(s)}{\sqrt w}-\frac{\Lambda}{24\sqrt v}=0,\qquad
\delta(s)=2\pi-3\arccos c,\qquad
\Lambda(s)=24\delta(s)\sqrt{v/w}.
\]
The coupling is held fixed when taking the Hessian at each stationary configuration.

Permutation symmetry splits the five length variations into \(\mathbf1\) and its orthogonal complement. At the flat point the latter is the physical displacement of the mesh vertex inside an unchanged simplex: the four derivatives \(ds_i=2(O-i)\cdot dO\) have zero sum and span this space. For a zero-sum vector \(u\), the three contributions to \(u^T S''u/\|u\|^2\) are
\[
\begin{split}
\sum_t \delta\, A_t'' &: -\frac{\delta}{4\sqrt w}(5+3/w),\\
\sum_t A_t'\delta_t' &: -\frac{3(5s-2)}{2(3s-1)w\sqrt v},\\
-\Lambda\sum_\sigma V_\sigma'' &: \frac{\delta}{\sqrt w}(4-\alpha).
\end{split}
\]
Here \(A_{ij}=\sqrt{2(s_i+s_j)-1-(s_i-s_j)^2}/4\). The angular derivative follows by differentiating the inverse Gram, \(dG^{-1}=-G^{-1}(dG)G^{-1}\), in the normalized face-normal cosine. In a simplex with four included vertices \(S\), the sum of \((u_i+u_j)^2\) over its six pairs is \(2\sum_{i\in S}u_i^2+(\sum_{i\in S}u_i)^2\). The volume term follows by twice differentiating \(\sqrt{\det G}/24\). With \(h=s-2/5\), the order-\(h\) terms in the three contributions cancel, giving
\[
\delta=25\sqrt3\,h+O(h^2),\qquad
\lambda_{\rm disp}=\frac{625\sqrt5}{4}\,h^2+O(h^3)
=\frac{\sqrt5}{12}\,\delta^2+O(\delta^3).
\]
The singlet eigenvalue is \(dF/ds\) at fixed \(\Lambda\). It tends to \(25\sqrt5\). All five eigenvalues are therefore nonzero at sufficiently small positive or negative nonzero curvature on the branch. Any proposal for an exact finite-cutoff normal redundancy on these edge variables must change this result.

## Eliminating the radial length on the full displacement orbit

The symmetric test understates the information available from the five radial edges. At \(L=1\) write them in terms of interior barycentric coordinates \(b_i>0,\ \sum b_i=1\) and one independent scalar \(t\):
\[
s_i=\tfrac12(1-2b_i+\sum_j b_j^2)+t,\qquad
b_i=\tfrac15+\overline s-s_i .
\]
At \(t=0\) this is an ordinary flat subdivision of the boundary simplex. Its four-volume is \(V_0=\sqrt5/96\), and the five daughter volumes are \(V_i=b_i V_0\). The rank-one flat Regge Hessian on the five squared lengths is \(k(b)b_i b_j\), where
\[
k(b)=\frac{\sqrt5(1-\sum_i b_i^2)}{20\prod_i b_i} .
\]
For example, apply the flat five-to-one length-Hessian formula to the two radial edges \(Oi,Oj\). Its geometric factor is \(D=V_0(1-\sum b_i^2)\) from the boundary squared lengths and daughter volumes. The volume ratio is \(b_i b_j/(V_0^2\prod b_i)\). Dividing by \(4\ell_i\ell_j\) converts the length Hessian to squared lengths; the sign is the \(+\sum A\delta\) convention used above. Summing every matrix entry gives \(\partial_t^2S_R=k(b)\). [Dittrich, Kamiński and Steinhaus, Eqs. (2.10) and (2.11)](https://arxiv.org/pdf/1404.5288)

The altitude of the parent over any facet is \(H=\sqrt{5/8}\). Adding \(t\) to all squared lengths from \(O\) holds its projection onto each facet fixed and adds \(t\) to the corresponding squared altitude. Consequently \(V_i(t)=V_i(0)\sqrt{1+t/(H b_i)^2}\), giving
\[
V_t(b,0)=\frac{\sqrt5}{120}\sum_i b_i^{-1}.
\]
By the implicit-function theorem, the radial stationary point is \(t=\Lambda V_t/k+O(\Lambda^2)\). Substituting gives the action seen by the position of the mesh vertex:
\[
 S_{\rm red}(b)=S_R(0)-\Lambda V_0-
 \frac{\Lambda^2}{288\sqrt5}
 \frac{(\prod_i b_i)(\sum_i b_i^{-1})^2}{1-\sum_i b_i^2}
 +O(\Lambda^3).
\]
Here \(S_R(0)\) is the same boundary action at every flat subdivision. The remainder and its first derivatives are uniform on compact subsets of the open barycentric simplex. At the barycentre the fraction has expansion \(1/4-(5/16)\sum_i(b_i-1/5)^2+O(|b-1/5|^3)\). Its Hessian reproduces the four positive eigenvalues above.

There is therefore an intrinsic improvement through this order on a whole five-simplex star. Add \(+\Lambda^2(\prod_i b_i)(\sum_i b_i^{-1})^2/[288\sqrt5(1-\sum_i b_i^2)]\), using the \(b_i\) measured from the edges. This term preserves the radial stationarity equation and cancels the tangential force through order \(\Lambda^2\). At \(b=(2,3,4,5,6)/20\) the check solves the exact radial equation and differentiates along \(db=(1,-1,0,0,0)\). As \(\Lambda\) falls from \(10^{-3}\) to \(10^{-5}\), the corrected tangential derivative divided by \(\Lambda^2\) falls from \(1.4350\times10^{-7}\) to \(1.4354\times10^{-9}\). The correction uses measurements across the entire star. Its derivation fixes the result of classical radial elimination on this orbit and does not prescribe the microscopic interaction that would generate it.

## An exact displacement orbit at constant background curvature

For positive sectional curvature \(K\), take the boundary vertices to be the five orthonormal coordinate vectors on the unit \(S^4\) of the ambient \(\mathbb R^5\), scaling all distances by \(K^{-1/2}\). Every positive unit vector \(y\) in this spherical simplex is a valid new vertex. Its five radial lengths satisfy \(\sqrt K\,\ell_i=\arccos y_i\) and have four independent tangents. The curved-simplex action with coefficient \(+3K\sum_\sigma V_\sigma\), corresponding to \(\Lambda=3K\), has radial gradient \(\sum_t\delta_t\,dA_t\) by \(\sum_{t\subset\sigma}A_t\,d\theta_t=3K\,dV_\sigma\). All ten deficits vanish identically for a subdivision of the same spherical simplex. Consequently every \(y\) is stationary, the action is constant on the four-dimensional orbit and its tangent lies in the Hessian kernel even away from the barycentre. Curvature resides inside each simplex in this construction. [Bahr and Dittrich, *Regge calculus from a new angle*](https://arxiv.org/abs/0907.4325)

The direct calculation differentiates five independently assembled edge equations to 90-digit working precision. It tests both signs of the flat-simplex displacement and the spherical orbit at a nonsymmetric point. At \(|h|=10^{-7}\) the measured \(\lambda_{\rm disp}/(\lambda_{\rm rad}\delta^2)\) is \(0.003333279\) and \(0.003333388\). On the spherical orbit the four tangent columns in the radial lengths have Gram determinant \(0.0003905503\). [Reproducible check](scripts/tensor_regge_vertex_ward.py)

For long-wavelength constant curvature the lifted-to-radial eigenvalue ratio vanishes as \(L^4\) at fixed physical \(\Lambda\). Inferring an exact continuum local clock algebra would also require uniform control across many coupled cells, including radiative Weyl curvature and nonconstant lapses. The spherical orbit tests a constant-sectional-curvature sector with prescribed curved-simplex weights. A microscopic derivation must still generate those weights, or provide its own curvature-dependent displacement law.

## Two fillings with the same action and different boundary forces

An elementary four-dimensional three-to-three Pachner move tests boundary momentum. Split six vertices into two triangles \(A,B\), with squared edge lengths \(a,b\) inside the respective triangles and \(c\) on all nine cross edges. In filling \(A\) the three four-simplices each contain triangle \(A\) and two vertices of \(B\). Filling \(B\) exchanges the roles. The two fillings have identical boundary tetrahedra, all fifteen edge lengths belong to that boundary, and \(\Lambda=0\). The two Regge actions include the standard exterior-angle term. A mismatch of their derivatives is an observable difference of their Dirichlet-to-Neumann maps even when their values agree. The generic dependence of the quadratic Regge action on this move is known. [Dittrich and Steinhaus, *Path integral measure and triangulation independence in discrete gravity*](https://arxiv.org/abs/1110.6866)

Let \(c_0=(a+b)/3,\ \tau=c-c_0\). At \(\tau=0\) the two triangles have a common centre and lie in orthogonal planes of a flat Euclidean four-space. At small nonzero \(\tau\) each filling has one interior hinge carrying all its curvature. For filling \(A\), put \(Z=4(c-a/3)-b\). The interior dihedral angles, indexed by the two omitted simplex vertices, satisfy
\[
\cos\theta_{BB}=1-\frac{b}{2(c-a/3)},\qquad
\cos\theta_{AB}=\sqrt{\frac{ab}{(3Z+a)(Z+b)}},\qquad
\cos\theta_{AA}=\frac{3Z-2a}{2(3Z+a)}.
\]
These follow by taking the inverse Gram of one simplex or by projecting the two \(B\) vertices onto the plane normal to \(A\). Denote the three triangle areas by \(A_a=\sqrt3 a/4,\ U=\sqrt{a(4c-a)}/4,\ V=\sqrt{b(4c-b)}/4\). Then
\[
S_A=A_a(2\pi-3\theta_{BB})+
9U(\pi-2\theta_{AB})+9V(\pi-\theta_{AA}),\qquad
S_B(a,b,c)=S_A(b,a,c).
\]
At \(\tau=0\) the exterior angles agree between the two fillings. Their slopes in \(c\) differ. For the nine \(AAB\) triangles the difference of the exterior-angle slopes, filling \(A\) minus filling \(B\), is \(-3\sqrt3\sqrt{a+4b}/(b\sqrt a)\). The \(ABB\) result follows by exchanging \(a,b\) and reversing the sign. The Schläfli identity gives
\[
S_A-S_B=\frac{81}{4}\left(\frac1a-\frac1b\right)\tau^2+O(\tau^3).
\]
The entire fifteen-by-fifteen difference of flat Hessians in squared edge coordinates is \(\tfrac12(1/a-1/b)\eta\eta^T\), with \(\eta=+1\) on cross edges and \(-1\) on the six other edges. Indeed \(S_A-S_B\) and its gradient vanish on the hypersurface of flatly embeddable boundary lengths. Its single normal is \(\eta\), as follows from the equal and opposite affine dependences of the two centred triangles. The coefficient then follows by varying all cross edges together.

Now put \(a=L^2+d,\ b=L^2-d\). At \(d=0\) the actions agree for every \(c\) by exchange symmetry. At the flat point all the Hessian entries also agree. Nevertheless their predicted force conjugate to \(d\) differs for a curved boundary:
\[
\left.\partial_d(S_A-S_B)\right|_{d=0}
=-\frac{81}{2L^4}\tau^2+O(\tau^3/L^6)
=-\frac{\delta^2}{6}+O(\delta^3),
\]
where \(\delta=2\pi-3\theta_{BB}=9\sqrt3\,\tau/L^2+O(\tau^2/L^4)\). In taking \(\partial_d\), the mean squared side and the cross edges are held fixed. The difference is \(-\delta^2/36+O(\delta^3)\) on each of the three \(A\) edges, the opposite on each of the three \(B\) edges, and zero on every cross edge. The direct fifteen-edge calculation gives \(-0.166666671667\) for \(\partial_d(S_A-S_B)/\delta^2\) at \(\tau/L^2=10^{-8}\). A diagonal phase comparison restricted to \(d=0\) misses this experiment altogether. For a proposed semiclassical gluing kernel with phase \(S/\hbar\), the relative phase shifts the momentum of a narrow shape packet by \(\partial_d(S_A-S_B)\), with sign set by the order of the two kernels.

### A local hinge calibration cannot cancel this force on every boundary

Suppose a microscopic prescription can add an arbitrary smooth function of the single interior hinge's area and deficit, preserving its zero-deficit value and its linear Regge coefficient. On this family its leading term is \(B(a)\delta_A^2\) or \(B(b)\delta_B^2\). \(B\) can have any dependence on size and on fixed parameters of the detector. The standard boundary term is held fixed; adding the same function of the common boundary data to both actions also cancels from their difference. The deficit slopes are \(\partial_c\delta_A=9\sqrt3/b\) and \(\partial_c\delta_B=9\sqrt3/a\) at the flat point. Canceling the order-\(\tau^2\) difference for every \(a,b>0\) would require
\[
F(a)-F(b)=\frac{ab(a-b)}{12},\qquad F(a)=a^2 B(a).
\]
On the three ordered pairs \((1,2),(2,3),(3,1)\) in fixed squared-length units, the left side telescopes to zero and the right side sums to \(-1/6\). This excludes every such single-hinge calibration, including one optimized over an arbitrary function \(B\). It also bounds the error. If \(C_{ab}\) is the residual coefficient of \(\tau^2\), at least one of these three pairs obeys \(\lvert a^2b^2 C_{ab}/243\rvert\ge1/18\).

Information about neighboring lengths suffices at this order on this family. Use the same dimensionless coefficient \(\kappa(a,b)=ab/[3\sqrt3(a^2+ab+b^2)]\) in both fillings and add \(\kappa(a,b)A_{\rm hinge}\delta_{\rm hinge}^2\). Substitution cancels the full quadratic difference and its tangential shape derivative along the flat family. The checker independently differentiates the two complete corrected actions for all three ordered pairs. This construction uses the size of the opposite triangle as well as that of the hinge. It supplies a test of a proposed microscopic mechanism for that neighboring information. It neither fixes a correction for generic boundary shapes nor identifies a Euclidean change of filling with a pair of Lorentzian clock evolutions. A finite-cutoff mismatch can also tend to zero under refinement; this local calculation does not control such a limit. [Full edge check and exact cycle](scripts/tensor_regge_vertex_ward.py)
