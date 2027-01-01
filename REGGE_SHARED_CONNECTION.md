# A single fine Regge connection gives the insertion response on triangular dual loops

On the centered nine-simplex refinement of a four-dimensional \(3\leftrightarrow3\) circuit, ordinary vector transport around its six triangular dual loops gives both eigenvalues of the Regge insertion response with one constant normalization. A vertex oscillator shared by the entire dual graph instead sees an additional square-loop term. The two probes can be distinguished on the same fine connection. All distances and transports here are Euclidean. [Regge insertion eigenvalues](REGGE_STATIONARY_INSERTION.md) · [Direct nearest-face transport test](scripts/tensor_regge_shared_holonomy.py)

## Which fine holonomies carry the signal

Let the six boundary vertices form two centered equilateral triangles in orthogonal two-planes, with squared circumradii \(a,b>0\). Vary all nine cross squared lengths by \(u\) and keep the triangle edges fixed. Write \(X,Y\) for the increases of the three radial squared lengths in groups \(A,B\) at fixed centered insertion \(O\). Use \(D=a^2+ab+b^2\). Subscripts \(AA,BB,AB\) on a deficit refer to the two boundary vertices of its triangular hinge through \(O\). To first order at the flat geometry,

\[
 d\delta_{AA}=3\sqrt3\,dY/b,\quad
 d\delta_{BB}=3\sqrt3\,dX/a,\quad
 d\delta_{AB}=6(dX+dY-du)/\sqrt{ab}.
\]

Indeed the two diagonal blocks of the apex Gram matrix have diagonal \(a+X\), off-diagonal \(-a/2+X\), and the corresponding \(b,Y\) entries. All mixed entries are \((X+Y-u)/2\). Differentiating the normalized inverse-Gram angles gives these three deficits, including the four incident angles on the mixed hinge. The area gradients along \(X\) are \(\sqrt3/2\) on each of three \(AA\) hinges and \(\sqrt{b/a}/4\) on each of nine mixed hinges. With the analogous \(Y\) row, the Regge equations \(\sum_h dA_h\,\delta_h=0\) give
\[
 X'=a^2/D,\qquad Y'=b^2/D,\qquad X'+Y'-1=-ab/D .
\]
Primes denote \(u\)-derivatives at zero. Symmetry makes these the complete six radial equations on the centered branch. A different positive local rule giving the same slopes is derived below.

The dual graph has nine nodes, indexed by which vertex of each triangle is omitted from a simplex. Each coordinate forms a three-cycle. Its six three-cycles encircle the \(AA,BB\) hinges. The nine elementary four-cycles encircle the \(AB\) hinges. Ordinary Levi–Civita hinge holonomy fixes the hinge tangent plane. For \(AA\) it rotates plane \(B\) by \(\delta_{AA}\) at first order, and for \(BB\) it rotates plane \(A\) by \(\delta_{BB}\). These are all the three-cycles of the graph, so selecting length three uses only the combinatorics of the connection.

Pin one oscillator displacement \(\xi\in\mathbb R^4\) at the beginning and end of each three-link circuit, with two independent internal four-vector oscillators per circuit and spring energy \(k\|z_{v'}-U_{v'v}z_v\|^2/2\) per link. Parallel translation along the first two links reduces the endpoints to \(\xi,W\xi\). Completing squares gives exactly \(k\|\xi-W\xi\|^2/6\). The internal Dirichlet Hessian has eigenvalues \(k,3k\) per polarization. With isotropic oscillator inertia its quantum zero-point energy is independent of \(W,\xi\). Pins compared at different base simplices can be transported there along a fixed tree. Its path choice drops out of the leading result because the flat loop holonomy is the identity.

Let \(P_A,P_B\) project onto the two original planes. The Hessian of the dynamical phase action \(-T E\) for a hold of duration \(T\), after two \(u\)-derivatives, is
\[
 \nabla_\xi^2\partial_u^2(-T E)
    =-\frac{54Tk}{D^2}(a^2P_A+b^2P_B).
\]
Thus \(Tk=3/2\) in geometric Regge action units reproduces the insertion Hessian. The ratio requires no tuning. Physical units restore the common overall action coefficient. The probe pin \(\xi\) is operationally independent of the fluctuating mesh insertion. Reproducing a mixed response does not give an action functional for arbitrary mesh displacements.

## A field shared across all nine vertices gives a different response

With just one oscillator per dual vertex, retain the same link springs and fix a single vertex to \(\xi\). Write \(U_e=I+u A_e+O(u^2)\) in globally aligned flat charts. Relaxing the other vertex fields gives a Dirichlet energy \(ku^2\|P_{\rm cycle}(A\xi)\|^2/2+O(u^3)\). This follows by projecting the link vector \(A_e\xi\) orthogonally off vertex differences. Fixing one vertex removes the constant zero mode of the scalar incidence matrix.

On the periodic \(3\times3\) grid the cycle projection splits into the constant link fields in the two directions and the curls of square-face fields. The triangular holonomies give the first part. All three horizontal loop sums agree, as do the three vertical sums. In the flat frame they give \(27(a^2P_A+b^2P_B)/D^2\) for the squared projected norm as a form in \(\xi\). In the second part the squared projected norm is the squared curl contracted with the inverse square-face Laplacian on mean-zero fields. This follows by projecting a link field onto the image of the adjoint of the face curl matrix.

Each mixed-hinge curvature is \(\delta'_{AB}\,s_i\wedge t_j\), up to common orientation, for unit vectors \(s_i\in A,t_j\in B\) perpendicular in their planes to the retained mixed hinge rays. The triples are cyclically rotated by \(120^\circ\) and sum to zero. Orient the grid faces consistently with the cyclic orders. Cyclic rotations act transitively and preserve this orientation, so the sign is common. The curl is mean-zero separately in each coordinate and has square-lattice Laplacian eigenvalue \(3+3=6\). Summing \((s_i\wedge t_j)^T(s_i\wedge t_j)\) gives \(9I_4/2\). The additional square contribution is therefore \(3(\delta'_{AB})^2I_4/4=27ab I_4/D^2\). The resulting two eigenvalues have ratio \(a/b\). For \(a=1,b=2\) direct nearest-face parallel transport and the fully relaxed graph give \(0.25\) for the triangular channels and \(0.5\) for the shared vertex graph. A quantum oscillator realization of this latter Dirichlet problem may have a holonomy-dependent zero-point energy, but it is independent of the pinned vector.

## What selects the radial heights

There is a constructive positive local alternative to using the signed Regge equations as input. Sum \(1-\cos\delta_h\) over the fine hinge transports with positive weights \(w_3,w_4\) for three- and four-sided dual faces. On an ordinary simple SO(4) rotation this plaquette energy is \((4-\operatorname{tr} W_h)/2\), computable directly from face-to-face transports. At the center the leading positive potential is
\[
 \tfrac{81}{2}w_3 (X^2/a^2+Y^2/b^2)
       +162w_4(X+Y-u)^2/(ab).
\]
Let \(t=4w_4/w_3\). Its unique two-height minimum to first order has
\[
 X'=t a^2/[ab+t(a^2+b^2)],\quad
 Y'=t b^2/[ab+t(a^2+b^2)] .
\]
A fixed common probe gain reproduces the Regge magnitude at every ratio exactly when \(t=1\). Equal plaquette weights reproduce the ratio for the independent triangular probe, while changing the magnitude by a shape-dependent factor. With \(w_3:w_4=4:1\), strict positivity of the two-height Hessian gives a unique smooth nearby solution at the fixed center by the implicit-function theorem. The centered shift equations vanish there by symmetry. This establishes selection of these two mean squared lengths in a specified positive classical potential. The weight ratio, the channel architecture, and the hold normalization are independent physical inputs.

The usual circumcentric weights \(A_h/A_h^*\) provide a geometric comparison. At the flat center the simplex circumcenters are \(-X_i-Y_j\), where \(X_i,Y_j\) are the two omitted boundary vertices. Thus those weights for \(AA,BB,AB\) are \(a/(3b),b/(3a),1/6\). For these weights the two-height minimum gives \(X'=-2(a/b)^2s,\ Y'=-2(b/a)^2s\), where \(s=X'+Y'-1\). The triangular probe then gives ratio \((a/b)^6\). Variations of the weights away from flatness enter the potential only at cubic and higher order.

The executable derives simplex frames separately by Cholesky factorization and glues each adjacent pair by the unique proper rotation identifying the oriented shared three-face. It solves the finite-curvature Regge heights before taking a centered derivative, multiplies actual links around every triangle, and independently minimizes the common pinned graph at nonzero curvature. The comparison concerns this Euclidean family, ordinary SO(4) transport, and stationary shaped cells. Dynamical quantum heights, nonsymmetric boundary perturbations, and a Lorentzian gravitational vacuum require further analysis.

## A true quantum ground within one selected chart

The positive \(4:1\) potential also stabilizes all four insertion coordinates at nonzero small \(u\). Let \(t=(X,Y)\), and write \(t_*(x,u)\) for its exact local height minimum, with \(x\in\mathbb R^4\) the Cartesian insertion. At zero curvature, \(t_*(x,0)=0\) and the whole four-dimensional family is flat. Both the reduced potential and its first \(u\)-derivative vanish there. Consequently \(V_{\rm red}=u^2 B(x,u)/2\) with smooth \(B\). At the symmetric center \(B(0,0)=324/D\). Its Cartesian position Hessian on the two planes is
\[
 B_A=\frac{324(2b^2+ab+12a^2)}{bD^2},\qquad
 B_B=\frac{324(2a^2+ab+12b^2)}{aD^2}.
\]
Both are strictly positive for every positive pair of radii. The six-edge positive potential therefore has a strict local minimum for small nonzero \(u\). At the center the triangular cyclic rotations exclude all invariant position covectors, including derivatives of the stationary heights with respect to position. For nearby nonsymmetric boundaries the positive Hessian of \(B\) allows the critical insertion to continue by the implicit-function theorem in the fourteen flat boundary directions and the transverse displacement. The explicit Regge readout match above was derived on the centered orthogonal family.

The executable verifies the position Hessian over the exact field \(\mathbb Q(b/a)\). Its certificate uses \(a=1\), a displacement \(x=sX_0\) along an \(A\) vertex and the relaxed height slopes. Their first \(s\)-derivatives vanish by symmetry, and their second derivatives drop out by height stationarity. In each simplex the area of a hinge is common to all incident simplices. Thus the square of its deficit derivative can be computed as
\[
 (\delta_h')^2 =
 \frac{1}{4A_h^2}
 \left[\sum_{\sigma\supset h}\sqrt{\det g_\sigma}
 \left(-dq_{ij}+\tfrac12q_{ij}
 (dq_{ii}/q_{ii}+dq_{jj}/q_{jj})\right)\right]^2 ,
\]
where \(g_\sigma\) is the four-ray Gram matrix based at the insertion, \(q=g_\sigma^{-1}\), and \(i,j\) are opposite the hinge. This is the inverse-Gram dihedral-angle derivative. Squaring after summing cancels the hinge square root. In the two equilateral oblique bases, the remaining determinants and their insertion jets are rational in \(b/a\). Summing the exact second jets with weights four and one gives \(B_A\); interchanging the two triangles gives \(B_B\).

Choose a small, fixed compact coordinate neighborhood of the centered flat insertion with Dirichlet radial boundaries. Quantize all six radial variables with kinetic energy \(-\epsilon^2\Delta/2\), and add both the positive Wilson potential and the independent three-link oscillator Hamiltonians described above. The latter retain fixed ordinary oscillator inertia and physical Planck constant. The small parameter \(\epsilon\) can be obtained by increasing the geometric inertia. At fixed geometry \(s=(x,t)\) and external pin \(\xi=vn\), \(\|n\|=1\), the exact conditional fast ground energy is \(E_0+v^2 L(s,u,n)\), with
\[
 L(s,u,n)=\frac{k}{6}\sum_{\text{six triangles }h}\|(I-W_h)n\|^2 .
\]
Here the loops may be compared at a common basepoint using a fixed tree. The additive zero point \(E_0\) is geometry-independent. The conditional normalized ground Gaussian is smooth in the radial coordinates with bounded first derivatives on the compact neighborhood and for small pins. The fiber ground inequality and positivity of the radial kinetic energy give a lower bound on the full quantum ground. A normalized slow bump of width \(\sqrt\epsilon\) centered at the classical minimum, multiplied by the actual conditional oscillator ground, gives the corresponding upper bound
\[
 0\le E_{\rm joint}(u,v)-E_0-
         \min_s [V(s,u)+v^2 L(s,u,n)]\le C\epsilon .
\]
Smoothness gives a uniform upper bound on the second derivatives of the scalar potential. The bump stays away from the Dirichlet wall for the minimizing configurations used here. Its kinetic cost and its averaged potential excess are both \(O(\epsilon)\). Compact radial bounds and harmonic confinement of the link oscillators guarantee a normalizable quantum ground.

For the centered family, strict convexity of the height and normalized insertion minima gives, after decreasing the chart,
\[
 V(s,u)-V_{\min}(u)\ \ge c\big(\|t-t_*(x,u)\|^2+u^2\|x\|^2\big).
\]
At its minimum \(L=O(u^2)\). Since the probe penalty is nonnegative, a minimum after adding \(v^2L\) has \(t-t_*(x,u)=O(|uv|)\) and \(x=O(|v|)\). On the flat section each \(W_h=I\); along its smooth height continuation \((W_h-I)/u\) is a smooth function of \(x,u\). The additional \(O(|uv|)\) change in heights perturbs this quotient by \(O(|v|)\). Consequently the upper bound obtained by evaluating at the unperturbed minimum and the lower bound obtained at the perturbed minimum have the same limiting probe energy. In fixed reference length and energy units,
\[
 \lim_{\substack{u,v\to0,\;uv\ne0\\
                   \epsilon/(u^2v^2)\to0}}
 \frac{E_{\rm joint}(u,v)-E_{\rm joint}(u,0)}{u^2v^2}
 =\frac{27 k}{2D^2}\,n^T(a^2P_A+b^2P_B)n .
\]
This compares ground energies of one local quantum Hamiltonian with the probe displaced and undisplaced. It provides a microscopic realization of the measured mixed susceptibility on this bounded cell, without assuming the Regge height equations. The large-inertia hierarchy controls the error in the divided difference. At finite geometric inertia, alternative boundary conditions or with many interacting cells, the same limit has not been established. The positive Wilson parent is explicitly specified and gives a local ground in the chosen chart. Its plaquette weights and circuit routing have yet to be selected by a physically independent vacuum principle.

## A tilted counterexample and an ordinary six-link return

Each independent triangular loop fails a stronger geometric test. Take \(a=b=1\), \(Y_i=(cX_i,sX_i)\) in orthonormal copies of \(\mathbb R^2\), with each \(A\) vertex represented by \((X_i,0)\), \(c=3/5\), \(s=4/5\). Any sum of the separate triangular energies has vanishing contraction between \((X_0,0)\) and \(Y_0\). Each ordinary triangular holonomy rotates a normal plane, and one of these two probe vectors lies in its fixed tangent plane. Exact rational differentiation of the Regge two-height Schur complement gives instead
\[
 \langle(X_0,0),\nabla_x^2\partial_u^2 S_{\rm red}\,Y_0\rangle
 =-135/16,\qquad \nabla_x^2\partial_u^2 S_{\rm red}=-(225/16)I_4 .
\]
The checker obtains the two Cartesian eigenvalues by polarizing along \((X_0,0)\pm Y_0\). Cyclic rotation, reflection and interchange of the triangles make these the symmetric and antisymmetric two-dimensional eigenspaces. The height slopes \((1/3,1/3)\) have zero Regge residual. Their first derivatives with respect to insertion vanish at the center by the cyclic symmetry. The flat boundary exterior-angle times the second area derivative is independent of insertion. The calculation retains all other interior and boundary terms \(dA\,d\delta\).

At each dual vertex concatenate the horizontal three-cycle with the reversed vertical three-cycle. Pin a single six-link oscillator circuit on this route. Use the cyclic orders of the two oriented boundary planes with positive product orientation. This makes the relative sign well defined up to simultaneous reversal at linear order. The relative orientation is a physical routing choice. At zero curvature each loop returns the identity, so the first derivative of the composite is the difference of the two triangular derivatives. The two unit simple normal generators for the two tilted hinges obey
\[
 (J_A-J_B)^T(J_A-J_B)=s^2 I_4.
\]
This follows by writing one oriented normal plane as \(B_0\) and the other as the span of \(s e_{A_i}-c e_{B_i}\). Both triangular deficit slopes have square \(3/s^4=1875/256\). With the same one six-link circuit at each of nine base nodes and \(Tk_6=1\), the squared composite generator is multiplied by \(-3\) in \(\nabla_\xi^2\partial_u^2(-TE)\). This gives exactly \(-225I_4/16\). It also gives the earlier orthogonal result for independently varying positive \(a,b\) because the two simple rotations then have orthogonal images. Neighbor transports suffice in both cases. There is no chiral or dualized connection in these circuits.

To select the same central geometry from positive springs on the tilted star, keep weight four for triangular Wilson terms and give each mixed term the weight \(1/(1-d_{ij}^2)\), where \(d_{ij}\) is the cosine between its two primal hinge rays. This inverse squared sine is computed locally as \(\|X_i\|^2\|Y_j\|^2/\|X_i\wedge Y_j\|^2\). The unnormalized \(4:1\) selector gives a height slope of approximately \(0.310606\) at this skew example, which changes the response. For any two transverse planes with principal-angle sine product \(S>0\) and centered equilateral triangles, the first-order formulas at the fixed center become
\[
 d\delta_{AA}=3\sqrt3\,dY/(b S),\qquad
 d\delta_{BB}=3\sqrt3\,dX/(a S),\qquad
 d\delta_{AB}=\frac{6\sqrt{1-d_{ij}^2}}{\sqrt{ab}\,S}(dX+dY-du).
\]
For \(AA\), the three other rays projected normal to the hinge sum to zero in the flat embedding. Every two of them therefore span the same unsigned parallelogram area \(A_\perp=(\sqrt3/2)bS\). Summing their three differentiated angles gives \(\mathbf1^T dG_\perp\mathbf1/(2A_\perp)\) where \(G_\perp\) is their projected Gram. The original three rays also sum to zero, so derivatives of the projection terms give zero in this contraction; the numerator is \(9dY\). For a mixed hinge the four normals are opposite pairs \(\pm p,\pm q\). The diagonal normalization derivatives cancel in the four-angle sum. The remaining numerator is the sum of projected cross-Gram derivatives between the two pairs. Adding back the two projected-out hinge rays leaves it unchanged. Each complete triple has zero flat sum, giving \(9(dX+dY-du)/2\). Dividing the four-ray determinant by the two-ray area gives \(|p\wedge q|=(3/4)\sqrt{ab}\,S/\sqrt{1-d_{ij}^2}\).

The sine normalization thus multiplies the entire centered positive quadratic height potential by the common factor \(1/S^2\) relative to the orthogonal case. It selects the same height slopes. At the rational tilted point the weighted potential also has positive insertion curvatures \(19125/16\) and \(25875/16\) for \(\nabla_x^2\partial_u^2 V_{\rm red}\) on its orthonormal symmetric and antisymmetric subspaces, respectively. The executable verifies both over the rationals, including derivatives of the weights with insertion. Hence the single-chart quantum ground-energy argument applies on this skew cell with the six-link composite and these weights. Around each orthogonal symmetric point, the weighted mixed terms only increase the old nonnegative potential. Their quadratic-height coefficients coincide at the center, so the normalized insertion Hessian remains strictly positive. Continuity then gives position stability for sufficiently small isoclinic tilts, which preserve the centered cyclic symmetry.

Across four tested isoclinic tilts with varied radii and relative in-plane phases, direct products of the six ordinary transports match all sixteen Regge matrix entries within \(4\times10^{-7}\). Using the same orientation for both three-cycles changes the prediction by up to \(31.64\). The exact rational skew certificate and the all-ratios orthogonal calculation establish the response on those specified families. The additional tilted checks are numerical. A stationary center for arbitrary orientations or arbitrary boundary triangles, a global quantum ground outside this chart, and a general gravitational Ward identity remain open. [Full transport and exact curvature checks](scripts/tensor_regge_shared_holonomy.py)
