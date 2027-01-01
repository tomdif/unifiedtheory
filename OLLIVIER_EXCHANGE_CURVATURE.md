# Spatial Ricci curvature from measured hopping currents

The inverse-length transport rule from Ultrametrica can measure the spatial
Ricci tensor on a sequence of three-dimensional geometric graphs. In the
construction below this works on either sign of curvature, permits an
arbitrary smooth lapse, and measures variations of the reference metric.
The graph approximating the metric and the procedure for comparing two
geometries are inputs.

## The microscopic experiment

At revision 77f03245d4a4f59f15504b96b4af9c47cb35546a the engine assigns
each edge a length \(a_{xy}\) and conductance \(w_{xy}=1/a_{xy}\). Its
transport observable uses neighbor probabilities \(w_{xy}/\sum_z w_{xz}\)
with zero mass at the center. Its cost is the shortest-path length.
The edge observable is \(1-W_1(m_x,m_y)/a_{xy}\). The engine implements
specialized transport solvers for bridges and horizon edges of its graph.
On a general graph the definition requires the full transport problem.
The engine's phase current is separately proportional to
\(w_{xy}\operatorname{Im}(\overline\phi_x e^{i\theta_{xy}}\phi_y)\).
[Pinned engine, lengths](https://github.com/0thernes/ultrametrica/blob/77f03245d4a4f59f15504b96b4af9c47cb35546a/src/engine/holography.js#L473-L483)
and [current](https://github.com/0thernes/ultrametrica/blob/77f03245d4a4f59f15504b96b4af9c47cb35546a/src/engine/holography.js#L776-L793)
and [transport](https://github.com/0thernes/ultrametrica/blob/77f03245d4a4f59f15504b96b4af9c47cb35546a/src/engine/holography.js#L935-L1031).

There is an exact real-time occupation measurement of these probabilities.
In the single-polarization one-excitation block, let the native hopping
matrix have entries \(H_{xy}=-w_{xy}\) off the diagonal and arbitrary real
diagonal. For a chosen source \(x\) of degree \(k\), prepare
\[
 |\psi_x\rangle=(|x\rangle+i\sum_{y\sim x}|y\rangle)/\sqrt{k+1}.
\]
The Schrödinger equation gives
\[
 {d\over dt}\langle n_y\rangle_{t=0}={2w_{xy}\over k+1}\quad(y\sim x).
\]
Hopping between two neighbors makes zero contribution because they have
the same phase. The source occupation decreases at the sum of the rates.
Normalizing the outward rates yields \(m_x\) exactly. No imaginary-time
rotation or dissipative walk is involved. The rates also give all \(a_{xy}\)
under the inverse-length calibration. Repeating the experiment and solving
the finite transportation linear program gives the edge observable. This
requires a prepared excitation above the empty vacuum. Conjugating all
amplitudes reverses the current and leaves the metric observable invariant.
A background magnetic flux is unnecessary for the experiment.

## Continuum coefficient for inverse-length sampling

Let \(g\) be a smooth metric on a closed three-manifold. Use \(\epsilon\)
below its convexity scale and centers a distance
\(\delta\asymp\epsilon\) apart, with \(\delta\le\epsilon\). In the continuum
the exact radial sampling law is
\[
 m_x(dz)={\mathbf 1_{0<r<\epsilon}\over Z_x r}\,dV_g(z),
 \qquad r=d_g(x,z).
\]
For \(y=\exp_x(\delta v)\), \(|v|=1\), it satisfies
\[
 1-W_1(m_x,m_y)/\delta
 ={\epsilon^2\over12}\operatorname{Ric}_g(v,v)
       + O(\epsilon^3+\epsilon^2\delta).
 \tag{1}
\]
The inverse length changes the coefficient relative to uniform balls.

For the upper bound on \(W_1\), decompose the radial weight exactly as
\[
 {\mathbf1_{r\le\epsilon}\over r}=
 {\mathbf1_{r\le\epsilon}\over\epsilon}+
 \int_0^\epsilon{\mathbf1_{r\le s}\over s^2}\,ds .
\]
The mixing weights of *normalized* uniform balls are proportional to
\(V_x(\epsilon)/\epsilon\) and \(V_x(s)ds/s^2\). Moving the center to \(y\)
changes these mixing probabilities in total variation by
\(O(\delta\epsilon^2)\), from the smooth small-ball volume expansion
\(V_x(s)=\omega_3s^3(1+O_{C^1(x)}(s^2))\).
The extra transport cost for matching this difference within a single
center's support is \(O(\delta\epsilon^3)\). Couple equal-radius balls
using the uniform-ball transport estimate of Ollivier. At leading order
the weighted mean of \(s^2\) in this mixture is
\((\epsilon^4+\epsilon^4/4)/(\epsilon^2+\epsilon^2/2)=5\epsilon^2/6\).
The ball coefficient \(1/[2(3+2)]\) therefore gives \(1/12\).
[Ollivier, Example 7 and §8](https://arxiv.org/abs/math/0701886).

For the opposite bound take \(f\) to be signed distance to the local
hypersurface \(\exp_x(v^\perp)\), oriented so \(f(y)-f(x)=\delta\). In a
small convex neighborhood \(f\) is 1-Lipschitz and extends as a
1-Lipschitz transport test. Its second fundamental form vanishes at \(x\).
The Riccati equation along the normal geodesic gives
\[
 \Delta f(y)-\Delta f(x)=-\delta\operatorname{Ric}_x(v,v)+O(\delta^2).
\]
In normal coordinates the radial law has per-coordinate variance
\(\epsilon^2/6+O(\epsilon^4)\).
Taylor expansion with angular odd moments canceled gives
\(m_z f=f(z)+\epsilon^2\Delta f(z)/12+O_{C^1(z)}(\epsilon^4)\).
Testing on \(f\) proves the matching lower bound. These estimates are
uniform over a bounded smooth family of metrics with positive lower
injectivity radius.

## From currents on finite graphs to a metric-force measurement

For each graph suppose the sampling points are representatives of equal
volume cells of diameter at most \(h\), with pair separation at least
\(c h\). Connect every pair within distance \(\epsilon\), assign true
geodesic lengths, and choose \(h=o(\epsilon^3)\). Constant-size
neighborhoods in combinatorial distance suffice to compute each cost,
although the vertex degree grows. The normalized transport observable obeys
\[
 \left|{12\kappa_{xy}\over\epsilon^2}-\operatorname{Ric}_x(v,v)\right|
 \le C\left(\epsilon+{h\over\epsilon^3}\right)
 \quad(c'\epsilon\le a_{xy}\le\epsilon).
 \tag{2}
\]

Indeed, first project the continuum measure onto cell representatives at
cost at most \(h\). In the ball interior and away from its center the
absolute error of the unnormalized reciprocal-length quadrature is bounded
by \(C h\int_{Ch}^\epsilon r^{-2}r^2dr=O(h\epsilon)\).
The boundary shell of width \(O(h)\) contributes \(O(h\epsilon)\);
the center cells, including the excluded self term, contribute \(O(h^2)\)
by separation. The normalizer has order \(\epsilon^2\). Redistributing
the remaining discrepancy across diameter \(O(\epsilon)\) costs \(O(h)\).
For endpoints in the two neighborhood clouds, graph length is at least
geodesic length and at most geodesic length plus \(C h\). Split their local
geodesic of length at most \(3\epsilon\) into at most six segments of
length \(\le\epsilon/2\), and round each interior point to its cell
representative. Thus the total \(W_1\) error is \(O(h)\). Divide by
\(\delta\epsilon^2\) and use (1). Trace in three orthonormal directions
gives scalar curvature. Rounding target axes to available neighbors changes
the directions by \(O(h/\epsilon)\) if nominal separations lie strictly
inside the cutoff, e.g. \(3\epsilon/4\).

For smooth \(N\), integrating that trace by equal-volume cells measures
\(F(b)=\int N R_{g(b)}\,dV_{g(b)}\) on any fixed smooth compact regular
one-parameter metric family. Let \(\widehat F\) denote the discrete
measurement. Its symmetric secant at parameter separation \(2t\) obeys
\[
 \left|
 {\widehat F(b+t)-\widehat F(b-t)\over2t}-F'(b)
 \right|\le C\left(t^2+{\epsilon+h/\epsilon^3\over t}\right).
\]
One can choose \(h=\epsilon^4,\ t=\epsilon^{1/3}\). This proof avoids
differentiating the optimal transport plan when its active constraints
change. If \(N\) is fixed, on a closed manifold the measured derivative is
\[
 F'(b)=\int
 [N(\operatorname{Ric}_{ij}-Rg_{ij}/2)
          +g_{ij}\Delta N-\nabla_i\nabla_jN]\,
 \partial_b g^{ij}\,dV.
\]
This is an independent readout of the signed spatial curvature force on
the prescribed family. It requires coherent readout, metric sampling,
metric cell volumes and the comparison of nearby geometries. An actual
Hamiltonian term on a dynamical geometry register needs a coupling to the
measurement. In particular, the native difference generator annihilates
the constant mode on every graph. The tree or the horizon quotient of
Ultrametrica supplies neither the three-dimensional sampling nor this
Hamiltonian coupling.

## An exact invisible curvature on the fixed cubic seed

The change of graph in (2) matters even if one knows every native
transition amplitude to arbitrary precision. On the periodic three-torus
put
\[
 g_b=dx^2+dy^2+dz^2+2f(z)\,dx\,dy,\qquad f(z)=b\sin z,\quad |b|<1 .
\]
Every coordinate line is a unit-speed geodesic. Indeed, \(g_{ii}=1\)
and \(\partial_i g_{i\ell}=0\), giving \(\Gamma^k_{ii}=0\) for each
coordinate direction separately. On a cubic grid below the injectivity
radius all nearest-neighbor geodesic lengths are exactly \(h\), regardless
of \(b\). The entire fixed adjacency Hamiltonian with inverse-length
couplings and geometry-independent on-site data is therefore identical
for each \(b\). This persists for any prescribed bond phases independent
of \(b\). All time-dependent current measurements, including the finite
transport program, have identical predictions for these curved metrics.

Write \(\gamma(z)\) for the \(2\times2\) horizontal block of \(g_b\), and
\(S=\gamma^{-1}\gamma'/2\). Its eigenvalues are
\(f'/[2(1+f)]\) and \(-f'/[2(1-f)]\); its slices are intrinsically flat.
The normal Gauss equation gives
\[
 R=-2\,\partial_z\operatorname{tr}S
          -(\operatorname{tr}S)^2-\operatorname{tr}(S^2).
\]
At \(z=0\), \(R=3b^2/2\). Also
\(\partial_z\sqrt{\det\gamma}=\sqrt{\det\gamma}\operatorname{tr}S\),
so integration by parts gives the closed-torus functional
\[
 \int R\,dV
 =\int [(\operatorname{tr}S)^2-\operatorname{tr}(S^2)]\,dV
 =-\tfrac12\int {f'(z)^2\over\sqrt{1-f(z)^2}}\,dx\,dy\,dz .
\]
This is strictly negative for \(0<|b|<1\), with strictly negative
\(b\)-derivative for \(b>0\). Thus the fixed cubic hopping stencil already
misses the constant-lapse force, in addition to failing to identify local
curvature. This example applies to a spin Hamiltonian whose spatial metric
enters solely through axial bond lengths. Microscopic shear-dependent
matrix elements or measurements along additional directions can distinguish
the family.

## Positive and negative curvature checks

On the round three-sphere and on hyperbolic three-space an exact optimal
transport for this radial profile follows from reflection in the totally
geodesic perpendicular bisector. Leave the common density in place and
reflect its positive excess to the opposite side. Monotonicity of the
radial density gives the correct sign of the excess. Signed distance to
the bisector attains the resulting cost, proving optimality.
The script integrates that equality and also solves both finite transport
linear programs on an irregular eight-site native hopping graph. With
\(\epsilon=.05\) and curvature radius 1.37 it obtains directional Ricci
\(+1.06564680\) and \(-1.06552694\), against \(\pm1.06558687\). The
round-sphere integrated response to varying its radius is 118.428591
against \(12\pi^2=118.435253\). These are continuum quadrature checks of
(1) and a separate finite current experiment. Equation (2) gives the
finite-to-continuum estimate.
[Executable check](scripts/tensor_ollivier_exchange_curvature.py).

## A local Hamiltonian for the transport ground energy

On each sampled edge \((x,y)\) make a finite patch encompassing the
neighborhoods and relevant shortest paths. A ball of radius
\(5\epsilon\) about \(x\) suffices in (2) for small \(h/\epsilon\).
Write \(E\) for its edge set and \(q=m_x-m_y\). Add bounded real
heights \(u_i\), with one reference height fixed to zero. A bound
\(|u_i|\le A=C\epsilon\) suffices since an optimal dual potential can
be clamped to the range of its values on the source and sink supports
and extended to the entire patch. Consider the diagonal energy
\[
 J(u)=\sum_{ij\in E}(|u_i-u_j|-a_{ij})_+ -\sum_i q_i u_i .
\]
Its minimum is exactly \(-W_1(m_x,m_y)\). A Kantorovich potential
attains this value. For the lower bound choose an optimal flow, remove
cycles, and decompose it into paths shipping total mass at most one.
Every edge flow has magnitude at most one. Pairing its divergence
with \(u\) then bounds \(\sum q_i u_i\) by the optimal transport cost
plus the displayed sum of positive parts. Thus all penalties have
unit coefficient independent of metric and graph size.

The continuous probabilities need no input register for normalized
weights. At a source choose any neighbor \(r\) as reference.
On a single-excitation label register with basis given by its neighbors,
take the local positive comparisons
\[
 K_x=\sum_{i\ne r}
 (|i\rangle-\sqrt{w_{xi}/w_{xr}}|r\rangle)
 (\langle i|-\sqrt{w_{xi}/w_{xr}}\langle r|).
\]
Its unique normalized zero vector is \(\sum_i\sqrt{m_x(i)}|i\rangle\).
Writing its difference rows as \(D\) gives
\(DD^\dagger=I+vv^\dagger\), \(v_i=\sqrt{w_{xi}/w_{xr}}\), hence its
gap is at least one whenever the excited space is nonempty.
Each comparison spans at most two graph edges. An identical register
at \(y\) prepares the opposite charge. Replace \(-q\cdot u\) by
\(\sum_i (n_i^y-n_i^x)u_i\) and add \(\Delta(K_x+K_y)\).
These are actual local occupation interactions. For each fixed \(u\)
the two source Hamiltonians separate. Projecting onto their two zero
vectors gives precisely \(-q\cdot u\). For one register write any
unit vector as its ground component plus its orthogonal component of
norm \(r\). The lost diagonal expectation relative to projection is
bounded by \(2Ar+2Ar^2\), while the excitation costs at least
\(\Delta r^2\). Minimizing that quadratic gives a lower error
\(-A^2/(\Delta-2A)\) per register; the upper bound follows from the
ground-state trial vector.

Give each height a finite grid of spacing \(\eta\) including zero,
and include the bounds in the grid (or leave one spare level). Nearest
rounding of the continuous optimum incurs at most
\((|E|+1)\eta\) in the penalty and the linear term combined. Thus the
*actual* local ground energy \(e_{xy}\) obeys
\[
 -{2A^2\over\Delta-2A}
 \ \le\ e_{xy}+W_1(m_x,m_y)\ \le\ (|E|+1)\eta .
\]
For (2) choose \(\Delta\epsilon\to\infty\) in the stated energy units
and \((|E|+1)\eta=o(\epsilon^3)\). No integer charge or source
commensurability enters. The constants setting the energy per unit
transport length have been absorbed in the units of this construction.

## A signed, autonomous force on a finite-dimensional geometry register

On a compact interval in shape \(b\), evaluate the component Hamiltonians
just constructed on a regular grid \(b_j=jt\), extending it past the
endpoints by two steps. Include the known identity contribution in
\(12(1+e_{xy}/\delta)/\epsilon^2\). Use the scalar trace and volume
quadrature above. For a given lapse the uniform error \(e\) of the
sampled integrated curvature is bounded by a constant times
\[
 \epsilon+{h\over\epsilon^3}
 + { \max_{xy}[(|E|+1)\eta+2A^2/(\Delta-2A)] \over\epsilon^3}.
\]
Bounded smooth lapses have uniform constants. For signed weights in a
ground-band construction keep the edge Hamiltonians on separate tensor
factors and perform the signed weighting as follows.

Let \(\omega_j(b)\) be translates at spacing \(t\) of the centered
cardinal cubic B-spline, rescaled in the argument only. At most four are
nonzero. Each is nonnegative, they sum to one, and their centered first
and second moments are \(0\) and \(t^2/3\). The third absolute moment
of their derivatives about \(b\) is \(O(t^2)\) and
\(\sum|\omega'_j|\le C/t\). Attach one independent copy of every edge
Hamiltonian at shape \(b_j\). Let its coefficient be a constant guard
\(c_{je}\) plus \(\omega_j(b)\) times its prescribed signed lapse,
volume and normalization factor. Choose the guard above the absolute
maximum of the second term on the bounded lapse family. All microscopic
coefficients of the nontrivial Hamiltonians are then positive.
Apply the known signed identity pieces as scalar potentials.
The independent guards contribute a single fixed ground energy
independent of both \(b\) and the evolving lapse, so their contribution
to the shape force vanishes exactly.

The product of the fixed-bank ground vectors is independent of \(b\).
In this invariant subspace the potential is exactly the spline of the
computed curvature samples, plus the guard constant. Even an added
canonical kinetic operator \(P_b^2/(2M)\), or another operator on the
shape register, preserves the subspace. No uniform excitation gap,
adiabatic projection or derivative of an optimizing transport plan is
needed for this claim. Taylor expansion and the stated spline moments give
\[
  \sup_b\left|E_{\rm eff}'(b)-{d\over db}
                    \int N R_{g(b)}\,dV_{g(b)}\right|
       \le C\left(t^2+{e\over t}\right).
\]
For example \(t=e^{1/3}\) balances the bounds. Tensor-product splines
give the corresponding componentwise statement for any fixed finite
number of shape coordinates, with dimension-dependent constants.
For a prescribed position-dependent lapse, weight each site at the
sampled geometry before taking the spline. The sign of the desired
Einstein potential can be chosen by the same guarded weighting.

This constructs an autonomous force on a *supplied* geometry coordinate.
It adds the bounded height variables, positive amplitude comparisons,
local voltage couplings, finite banks of nearby metric configurations
and their interpolation controls. The number of copies can grow rapidly
with the number of independent shape parameters. The construction supplies
no continuum-uniform resource or gap estimate for a full fluctuating
metric field, and an appropriate state must occupy the invariant sector.
It does not give the trace kinetic energy or the ADM brackets.

The executable example diagonalizes two finite source registers for every
height configuration on a metric triangle, including shape-dependent
nonintegral source weights. At spacing .0025 and gap 800 the ground energy
differs from the independent optimal transport cost with reversed sign by
0.000148. Four signed-transport shape samples give slope \(-0.015266\),
compared with \(-0.015562\) from the analytic transport solution.
