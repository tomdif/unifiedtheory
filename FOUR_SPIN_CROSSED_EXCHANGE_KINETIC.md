# Five equal spin exchanges and the gravitational kinetic form

Five ordinary antiferromagnetic bonds give the signed shear and trace
phases of the ADM kinetic energy in a four-spin cell. Their unitary
dynamics reproduces a proper-time Kasner sector under a specified
volume readout. The same dynamics has an obstruction already for two
independent commuting shears.

## Bond selection and the coherent reference

Write \(A=s_1+s_2,\ B=s_3+s_4\). The triplet-triplet singlet is
\(\Omega\), the pair-singlet product is \(\eta\). In Cartesian triplet
bases a symmetric \(3\times3\) amplitude splits into its trace
\(\Omega\) and the spin-two quintet. The compression of a crossed
transposition onto this six-dimensional space has eigenvalues
\(-1/2\) on \(\Omega\) and \(1\) on the quintet. The first follows from
\(\langle A\cdot B\rangle=-2\) and \(\mathrm{Swap}_{13}=2s_1\cdot s_3+I/2\).
The quintet is fully permutation symmetric. Rotations forbid any
mixing between the two irreducible representations. Its quadratic
form is \(\operatorname{tr}(P^\dagger P)-|\operatorname{tr}P|^2/2\).

For a freely rotating phase reference, include every edge of the
tetrahedron except 34 with identical strength \(J>0\). Then
\[
 H_5=\tfrac J2\left[(A+B)^2-B^2-\tfrac32 I\right].
\]
The unique vacuum is \(\Omega\) at \(-7J/4\) and \(\eta\) and the quintet
are at \(-3J/4,5J/4\). The degeneracy of \(\eta\) with some spin-one
states causes no mixing since the pair and total Casimirs are conserved.
The vacuum lines have gaps \(J,3J\). Relative to \(\eta\) the tensor
gaps are \(2JD\), \(D=\operatorname{diag}(-1/2,1,1,1,1,1)\).

The graph is unique up to interchange of the two pairs among unit
strength simple graphs having stationary \(\Omega,\eta\). If \(m,n\)
count the internal and crossed edges, the two expectation differences
relative to \(\eta\), in units of \(J\), are \(m-n/2\) and \(m+n/4\).
Ratio \(-1/2\) requires \(n=4m\). The only nonempty possibility uses
one internal and all four crossed edges. The original polynomial seed
puts \(\eta\) at a gap \(K>\mu\) above its vacuum with the quintet at
\(\mu\). Its two relevant gaps in the \(\eta\) frame have the same sign.
The five-bond graph is an additional microscopic choice.
[Original cell and hopping dynamics](MICROSCOPIC_SPIN_TWO_SEED.md)

## Proper-lapse dynamics for one shear

Use \(R\) independent cells in the pure state
\[
 (1-z^\dagger z)^{1/2}\eta+\sum_{a=0}^5 z_a|a\rangle,\qquad
 z_a=c q_a+i d p_a.
\]
Here \(|0\rangle=\Omega\) and the other five states are orthonormal
tensor directions. In the real-reference section the Berry form is
\(cd\sum_a(p_a\,dq_a-q_a\,dp_a)\). Energy above the reference is
\(2J z^\dagger Dz\). On \(t=(c/d)\tau/J\) the exact intensive
Hamiltonian in canonical units is
\(h=p^TDp+(c/d)^2 q^TDq\). The same equations follow from
\(z_a(t)=e^{-2iJD_at}z_a(0)\). Take \(d\to0,\ c/d\to0,\ Rc^2\to\infty\).
Every compact set of canonical data is then accessible. The reference
coherence has measured components proportional to
\((1-z^\dagger z)^{1/2}z_a\) and independent sample errors in the intensive
quadratures vanish. On bounded intervals of \(\tau\) the limiting motion
is \(\dot q=2Dp,\ \dot p=0\). The physical duration of this contraction
shrinks in units of one cell period.

With one shear let \(T=\sqrt2q_0,\ X=q_1,\ T>|X|\). Define
\(V=T^2-X^2,\ b=\sqrt{8/3}\operatorname{artanh}(X/T)\).
The cotangent change gives, everywhere on that patch,
\[
             p_X^2-p_T^2=\frac{8p_b^2}{3V}-4Vp_V^2 .
\]
This establishes the ratio and inverse volume of the proper-lapse
one-shear ADM kinetic energy up to a common factor. The coordinate
change needs no independent occupation proportional to \(V\).
For a unit traceless diagonal direction \(e_i\), read the proper
log-lengths as \((\log V)/3+b e_i\). Along a native expanding null
trajectory \(V\) is affine and \(db/d\log V=\pm\sqrt{2/3}\).
The powers \(1/3\pm\sqrt{2/3}\,e_i\) satisfy both Kasner equalities.
The null preparation, this rod identification, and calibration to
matter time are inputs. An exact 16-state evolution at \(\tau=0.71\)
and \(c/d=0.025\) gave \(V=4.0568880\) against \(4.0579000\), with
maximum log-length error \(0.00013\).

## Geometric obstruction for two shears

For two independent commuting homogeneous shears the proper-lapse
kinetic metric is, up to a constant, \(g=-dr^2+r^2(du_1^2+du_2^2)\),
where \(r=\sqrt V\). Its radial sectional curvatures are zero and its
tangential sectional curvature is \(1/r^2\), as follows from
\(\Gamma^r_{ij}=r\delta_{ij},\ \Gamma^i_{rj}=\delta^i_j/r\).

Consider *any* smooth isometric embedding of this patch into a flat
nondegenerate kinetic space in any finite dimension. Preservation of
the lifted configurations by unforced ambient histories for all null
initial data implies \(\mathrm{II}(w,w)=0\) for every null tangent
\(w\). Applying this to \(e_0\pm e_i\) and then
\(e_0+(e_i+e_j)/\sqrt2\) gives
\(\mathrm{II}(X,Y)=g(X,Y)H^\perp\) for a normal vector \(H^\perp\).
The flat ambient Gauss equation would then give the same curvature
\(\langle H^\perp,H^\perp\rangle\) on every nondegenerate tangent
plane. The two GR curvatures contradict this condition. The normal
acceleration test is unaffected by a change of parameter along each
null history. This result assumes a pointwise isometric proper-lapse
dictionary and unforced ambient motion.

For an explicit embedding take \(T=r(1+|u|^2/2), Z=r|u|^2/2, Y=ru\).
The metric induced from \(-dT^2+dZ^2+dY^2\) is exactly \(g\).
The surface satisfies \(F=2(T-Z)Z-|Y|^2=0\). Any straight ambient
trajectory initially tangent to it gives
\(F(\tau)=-r_0^2|\dot u_0|^2\tau^2\), including for a null tangent.
Analogously the complex two-copy relation at finite spin times
contains trace-shear and shear-shear monomials of frequencies \(J,4J\).
A generic initial point leaves its zero set before contraction.

## Transport test for the existing spatial exchange

The seed hopping bonds use \(b_a=|\Omega\rangle\langle\chi_a|\).
Each \(P_{\eta,x}\) is separately conserved by every such bond and by
\(H_5\). Consequently a single quintet excitation surrounded by
\(\eta\) is exactly localized, with relative gap \(2J+zg\) at
coordination \(z\) and bond strength \(g\). The trace gap stays \(-J\).

For independent product preparations with at most probability \(\rho\)
per site outside \(\eta\), condition on all the conserved interior
occupation projectors other than the two readout endpoints. Without an
active path between the endpoints the dynamics factorizes into
disconnected components and their single-site readouts commute.
There are at most \(z(z-1)^{\ell-1}\) simple paths of length \(\ell\),
each needing \(\ell-1\) active interior sites. Therefore at graph
distance \(r\ge1\) the absolute commutator expectation is bounded at
every time by
\[
 2\|O_x\|\|O_y\|\,z[(z-1)\rho]^{r-1}/[1-(z-1)\rho],
 \qquad (z-1)\rho<1 .
\]
The conditioning projectors commute with the endpoint readouts even
when these can change endpoint occupation. Here \(\rho=O(d^2)\) on
compact preparations. The coherent reference that gives the local
signed kinetic form therefore fails to transport the modes using
these spatial bonds. A direct three-site check gives transfer amplitude
zero across \(\eta\) and \(0.1324236\) across \(\Omega\) at the same time.
[Full microscopic and canonical checks](scripts/tensor_native_crossed_exchange.py)

## Smooth momentum-dependent encodings and the full homogeneous conformal class

The geometric test also applies to smooth canonical phase-space embeddings
which may use momenta to read the rods. Let \(i(q,p)=(X,P)\) intertwine
the homogeneous constrained histories with unconstrained straight
ambient histories on the embedded physical data, on an open patch reaching
the static section. Take the ambient kinetic form
\(P^TG^{-1}P/2\). An optional change of lapse is smooth, positive and
finite on the static section. Static histories require \(P(q,0)=0\).
Writing \(X_0(q)=X(q,0)\), the differential there has blocks
\(\left(\begin{smallmatrix}A&B\\0&C\end{smallmatrix}\right)\), with
\(A=dX_0\). Symplecticity gives \(A^TC=I\).
For arbitrarily small null momenta the intrinsic velocity is \(g^{-1}p\)
to first order and \(\dot p=O(p^2)\). The ambient velocity is \(G^{-1}Cp\).
The null cone spans the cotangent space, so these linear maps obey
\(A g^{-1}=f G^{-1}C\) for a common positive static lapse factor \(f(q)\).
Thus \(A^TG A=f g\). The induced metric is conformal to the physical one.

For initial covector \(\lambda p\), homogeneity of the kinetic Hamiltonian
gives \(q_\lambda(t)=q_1(\lambda t)\),
\(p_\lambda(t)=\lambda p_1(\lambda t)\).
Consequently the second time derivative of the ambient position is
\(\lambda^2(d^2/dt^2)X_0(q_1(t))|_0+O(\lambda^3)\). Its components
normal to the zero-section image must vanish, because the free ambient
curve is straight up to a scalar reparametrization. Derivatives of the
lapse only add a tangent term at this order. This proves the same
null-umbilic condition for \(X_0\) as for a point embedding. The argument
allows additional configuration and momentum slots in the ambient space.
It presumes that the embedded histories themselves are preserved, and
that the encoding remains smooth at zero momentum.

For two commuting shears a choice of lapse can flatten their cone
metric. All five homogeneous shears give a stronger invariant. The
physical kinetic metric is conformal to
\(-d(\log r)^2+h\), where
\(h=(3/32)\operatorname{tr}[(S^{-1}dS)^2]\) on positive symmetric
\(3\times3\) matrices \(S\) of unit determinant. The coefficient follows
by setting \(q=V^{2/3}S,\ r=\sqrt V\) in
\(V[\operatorname{tr}((q^{-1}dq)^2)-(\operatorname{tr}(q^{-1}dq))^2]/4\).
At the identity put \(c=3/32\). The Levi-Civita connection on positive
matrices is \(D_XY-\frac12(XS^{-1}Y+YS^{-1}X)\), as follows from the
metric derivatives. The determinant-one submanifold is totally geodesic because
its geodesic from the identity with traceless symmetric tangent \(X\)
is \(e^{tX}\). Substitution in the curvature formula gives
\(R(X,Y)Z=-[[X,Y],Z]/4\). For Frobenius-orthonormal diagonal traceless
\(X,Y\) the sectional curvature is zero. Replacing \(Y\) by an off-diagonal
shear in the \(2\times2\) block of
\(X=\operatorname{diag}(1,-1,0)/\sqrt2\) gives
\(-\|[X,Y]\|^2/(4c)=-16/3\).
The Ricci tensor is proportional to \(h\) by the irreducible
spin-two isotropy action. In the six-dimensional product with the
time line, the Ricci and scalar-curvature subtractions defining the
Weyl tensor have identical sectionals on these two spatial planes.
Their Weyl sectionals therefore differ by \(16/3\). The conformal
class cannot contain a constant-sectional-curvature metric. Such a
metric was necessary for the null-umbilic zero-section embedding by
the Gauss equation. This excludes a smooth canonical redefinition and
smooth positive lapse as a cure for the full homogeneous free dynamics.
The test script independently recovers the two sectionals from
\(c\|\log(e^{-\epsilon X/2}e^{\epsilon Y}e^{-\epsilon X/2})\|_F^2\).

## Mixing the two singlets on the spatial hopping graph

Prepare a product of \(\sqrt a\,\Omega+\sqrt{1-a}\,\eta\) at each
site. It precesses coherently in the singlet plane. Correlations of
\(b^\dagger\) and \(b\) preserve every \(P_{\eta,x}\), so the
relative phase drops out. Conditional on a Bernoulli open subset
\(\mathcal S\) with occupation probability \(a\), its exact
one-particle block relative to the singlet background in that sector is
\(\mu I+g(zI-A_{\mathcal S})\). This holds on a regular graph of
coordination \(z\) and \(A_{\mathcal S}\) is the restricted adjacency.
For the five-edge onsite model take \(\mu=3J\), its vacuum-to-quintet
gap. The full original hopping diagonal \(zg\) survives on each
active site, including beside closed sites.

On the infinite simple cubic lattice regularize the resolvent at its
clean threshold by \(\delta>0\) before sending \(\delta\downarrow0\).
Its Neumann expansion sums nonnegative walks, each retained only if
every site it visits belongs to \(\mathcal S\). A walk from \(x\)
to \(y\) visits at least \(|x-y|_1+1\) distinct sites. Thus the
annealed resolvent with closed endpoints assigned zero obeys
\[
 0\le {\mathbb E}\,G_{\mathcal S,xy}(\delta)
     \le a^{\,|x-y|_1+1}G_{\rm clean,xy}(\delta).
\]
In three dimensions the clean Green function at threshold is finite
and decreases as the inverse distance. At every fixed \(0<a<1\) the
diluted response is exponentially suppressed at large separation even
if the open sites percolate. This concerns the measured static
susceptibility at the spectral threshold. A bond gated on both
endpoints being active would remove the Dirichlet killing and give
a different spectral problem. An exact three-cell coherent time
correlation and enumeration of all open subsets on a grounded
eight-site interval check the sector reduction and the bound.

## Continuum clock dilution and an actual potential from spin motion

There is a nontrivial scaling of the singlet preparation. At spacing
\(h\) use physical bonds \(g/h^2\), and start the clean continuous-time
cubic walk at \(x\). There are on average \(6gt/h^2\) jumps by time
\(t\). For a homogeneous clock probability \(w_h=1-a_h\), the
annealed heat kernel differs from the clean kernel in operator norm by
at most \(w_h(1+6gt/h^2)\): conditional on the walk, apply the union
bound at all visited sites, then use symmetry and the row-sum bound
for the kernel. For \(h^3\ll w_h\ll h^2\) the perturbation vanishes
at fixed physical time while the number of clocks per fixed physical
voxel diverges with vanishing relative count noise.

At the threshold take \(w_h(x)=h^2\lambda(x)\) for bounded nonnegative
uniformly continuous \(\lambda\). Average over the coherent preparation
by the exact sector decomposition above. On the infinite cubic lattice,
for bounded continuous terminal \(f\), the relative heat motion
converges to
\[
  {\mathbb E}_x\!\left[f(B_t)
       e^{-6g\gamma\int_0^t\lambda(B_s)\,ds}\right],
  \qquad \gamma=\Pr_0(\text{never return})=0.659462\ldots ,
\]
where \(B\) has generator \(g\Delta\). Thus the threshold one-quintet
generator in this sense is \(-g\Delta+6g\gamma\lambda(x)\) relative
to its clean gap. The spatial potential comes from the original
microscopic hopping and the specified singlet preparation. There is
no fitted sink strength.

To see this, write \(R_n\) for the range (set of distinct sites) of
the cubic jump chain. Its first-visit indicators satisfy
\(|R_n|/n\to\gamma\) almost surely. Extend the independent steps into
the negative integers. From step \(k\) onward each indicator is between
two stationary ergodic indicators: no repeat from the infinite past
and no repeat among the previous \(k\) steps. Their means are
\(\gamma\) and the probability of avoiding return for \(k\) steps.
The ergodic theorem followed by \(k\to\infty\) gives the range law.
After Poissonizing the jumps, \(h^2|R_{N_t}|\to6g\gamma t\) uniformly
on compact times in probability, by monotonicity and convergence at
fixed times. The rescaled path tends to Brownian motion by the
invariance principle. Its joint limit with the first-visit clock
therefore has deterministic clock \(6g\gamma t\).
[Classical range results of Dvoretzky and Erdős](https://www.renyi.hu/~p_erdos/1951-14.pdf)

The logarithm of the retained-path probability is
\(\sum_{y\in R_{N_t}}\log(1-h^2\lambda(hy))\).
Its difference from the negative integral of \(\lambda\) along
the path against the rescaled first-visit clock goes to zero in
\(L^1\), bounded by a constant times \(h^4(1+{\mathbb E}N_t)\).
Integration against the increasing clocks converges by the preceding
joint limit, continuity, and boundedness. The bounded survival weights
then give the displayed formula. For constant \(\lambda\), translation
invariance even bounds the \(\ell^2\) operator-norm difference from
\(e^{-6g\gamma\lambda t}\) times the matching clean lattice kernel by
the mean absolute difference of the corresponding two walk weights,
which vanishes. The numerical check uses a nonconstant sinusoidal
clock density. The lattice estimate at spacing 0.023 was 0.27160
with sampling standard error 0.00191, against an independent continuum
Fourier calculation of 0.27537.

For a fixed start and bounded terminal observable the same conclusion
holds in a typical conserved sector. Write the second moment over
the spins using two independent walks in the same environment. The
difference between the joint survival probability and the product
of the two separate environment means is at most
\(h^2\|\lambda\|_\infty|R_n\cap\widetilde R_m|\): factor the common
survival probability and bound the chance of a hole in the overlap.
The expected overlap is bounded by the expected number of pairs of
matching visits. For \(n,m\le L\) independent cubic walks starting
at the same site this is
\(\sum_{i,j\le L}p_{i+j}(0)\le C\sqrt{L+1}\).
Here \(p_k(0)\le C(1+k)^{-3/2}\) follows by bounding the Fourier
integral near the two extrema of the cubic walk symbol, with exponential
decay on their complement. For Poisson step counts use
\(L=\max(N_t,\widetilde N_t)\) and Jensen's inequality. The quenched
variance is then bounded by \(C_{t,f,\lambda}h\). It vanishes as
\(h\to0\). On a dyadic sequence the fluctuations vanish almost surely
for any countable collection of these bounded readouts. This is a
pointwise semigroup statement, with no uniform-in-every-source
claim for a fixed disorder realization.

A single vacancy also changes an actual Ramsey phase under a weak
coherent quintet source. On a grounded finite graph with positive
one-particle inverse \(G\), deleting site \(x\) changes \(G\) to
\(G-G_{\cdot x}G_{x\cdot}/G_{xx}\), assigning zero at that site.
The leading virtual energy \(-\varepsilon^2 j^\dagger Gj\) of the
open branch therefore shifts upwards by
\(\varepsilon^2|(Gj)_x|^2/G_{xx}\) in the \(\eta\) branch. This is a
length-amplitude-squared response. The prepared concentrations are
conserved by the Hamiltonian, so their potential and this clock phase
alone do not implement a propagating volume degree of freedom.

## Which microscopic gain fixes the relative scalar and gravitational speeds?

At a homogeneous isotropic vacuum the physical rotation group acts
on the four-dimensional Clifford carrier as \(1\oplus\mathbf3\).
Its torsion source \(t\) lies in
\((1\oplus\mathbf3)\otimes\Lambda^2(1\oplus\mathbf3)\), with each
two-form component counted once. Since the exterior square contains
two copies of \(\mathbf3\), the source has exactly two rotation
singlets. In coordinates with spatial \(i,j,k=1,2,3\), their general
linear combination is
\[
 t_{i,0j}=u\delta_{ij},\qquad t_{i,jk}=w\epsilon_{ijk}.
\]
The first has squared norm \(3u^2\), contraction of squared norm
\(9u^2\), and zero exterior output. The second has squared norm
\(3w^2\), exterior output of squared norm \(9w^2\), and zero
contraction. In the ground-state Clifford detector below the
quadratic energy restricted to these two components is consequently
\(-3J u^2-3Jw^2/4\). No rotation-equivariant linear torsion source
for an independent scalar momentum has positive kinetic energy at
this vacuum. Mixing it with the metric trace leaves the restriction
negative definite. In the five-replica angular ground space the
metric \(XX^T/5\) also exhausts the local configuration coordinates.
At the isotropic point its only scalar tangent is the volume
direction, whose Gram kinetic coefficient is negative.

An added scalar port in the positive pin supplies the missing
positive singlet. At zero source it leaves the original reference
a ground state. The kernel of the combined Clifford contraction
and exterior maps is sixteen-dimensional. The fast pin gives each
of these sixteen inputs, and each added direct input, the same
quadratic response per unit source norm. This equality can coexist
with different physical speeds. In a scheme that realizes both
curvatures with the same torsion contact, write \(h>0\) for the
common response per unit squared input and
\(g_K,g_R,g_p,g_d\) for the gains of the metric momentum, spatial
torsion, scalar momentum and scalar gradient. The canonical
reduction \(K=2q\pi\), the torsion identity at constant lapse and
the conventional halves in the scalar Hamiltonian give
\[
 a=4h g_K^2,\qquad b=h g_R^2,\qquad
 u_\chi=2h g_p^2,\qquad v_\chi=2h g_d^2.
\]
Here \(a,b\) multiply the ADM kinetic density and \(-vR\), and
\(u_\chi,v_\chi\) multiply \(p_\chi^2/(2v)\) and
\(v|\nabla\chi|_q^2/2\). Thus a common cone requires precisely
\(|g_Kg_R|=|g_pg_d|\). A common port norm realizes this matching
when physical sources enter with unit gain. With the separate
spectral curvature detector, \(b\) instead comes from its vacuum
susceptibility.

Multiplying the two scalar port maps by a common positive \(\lambda\)
preserves the stated spatial and replica rotation symmetries and,
at zero scalar input, every pure-gravity detector Hamiltonian at
every source value. It scales \(u_\chi v_\chi\) by \(\lambda^4\).
A canonical rescaling of the scalar field rescales its conjugate
momentum inversely and preserves this product. A common time
rescaling preserves \(ab/(u_\chi v_\chi)\). Consequently pure-gravity
spectra, the vacuum gap and the symmetry of the fast response leave
a physical parameter to be measured by scalar propagation. A joint
microscopic symmetry acting on the actual canonically normalized
sources would have to fix that product. The argument concerns
linear local inputs at the isotropic vacuum; composite matter or
additional dynamical dimensions require their own analysis.
[Exact rotation fixed-space and susceptibility check](scripts/tensor_clifford_scalar_inertia.py)

### A geometric scalar with a locked speed from circle reduction

One way to supply a positive scalar with a fixed speed is to make
it the radius of an additional spatial circle. The change in the
circle's proper size is called the radion. Suppose a parent with four
spatial dimensions has a canonical metric \(Q\), conjugate density
\(\Pi\), and lapse generator
\[
 H_5[N_5]=\int d^3x\,dy\,N_5
 \left\{\frac{a_5}{\sqrt{\det Q}}
       \left[\operatorname{tr}((Q\Pi)^2)
               -\tfrac13(\operatorname{tr}Q\Pi)^2\right]
              -b_5\sqrt{\det Q}\,R[Q]\right\}
\]
with \(a_5,b_5>0\). Consider fields independent of \(y\), invariant
under \(y\mapsto-y\), a vanishing shift in the circle direction and
unit coordinate period. The reflection sets the metric and momentum
components with a single \(y\) index to zero. Use the four-dimensional
Einstein-frame lapse \(N\) and spatial metric \(q\),
\[
 Q=\operatorname{diag}(e^{-s}q,e^{2s}),\qquad N_5=e^{-s/2}N,
 \qquad v_4=\sqrt{\det Q}=e^{-s/2}v,\quad v=\sqrt{\det q}.
\]
The canonical one-form gives \(\pi^{ij}=e^{-s}\Pi^{ij}\) and
\(p_s=2k-t\), with \(k=Q_{yy}\Pi^{yy}\) and
\(t=\operatorname{tr}(q\pi)\). Thus the parent kinetic numerator is
\[
 \operatorname{tr}((q\pi)^2)+k^2-\tfrac13(t+k)^2
 =\operatorname{tr}((q\pi)^2)-\tfrac12t^2+\tfrac16p_s^2 .
\]
The lapse and inverse-volume factors multiply to \(N/v\).

To reduce the potential, write \(\bar q=e^{-s}q\). The circle
warp gives \(R[Q]=R[\bar q]-2e^{-s}\Delta_{\bar q}e^s\).
In three base dimensions
\(R[\bar q]=e^s(R[q]+2\Delta_qs-|\nabla s|_q^2/2)\) and
\(e^{-s}\Delta_{\bar q}e^s=e^s(\Delta_qs+|\nabla s|_q^2/2)\).
The Laplacians cancel pointwise, giving
\(N_5v_4 R[Q]=Nv(R[q]-3|\nabla s|_q^2/2)\) for spatially varying
lapse as well. The reduced scalar Hamiltonian is therefore
\[
 H_s[N]=\int N\left(\frac{a_5p_s^2}{6v}
                      +\frac{3b_5v}{2}|\nabla s|_q^2\right)d^3x .
\]
Its speed squared is \((a_5/3)(3b_5)=a_5b_5\), the gravitational
speed squared for **every** choice of the two parent coefficients.
For coordinate period \(L\), integrating the one-form multiplies
the reduced momenta by \(L\); the common coefficients become
\(a_5/L,Lb_5\) and their product is unchanged. The independent
Christoffel test in the script above compares the parent and reduced
curvatures using an off-diagonal metric with nonzero scalar gradient
and Hessian, in exact rational arithmetic.

This is the scalar sector of Kaluza–Klein circle reduction. It
identifies the precise spatial-curvature and inverse-trace inputs
under which a geometric scalar inherits the cone. Realizing the
extra radius and the four-spatial-dimensional kinetic form in a
spin Hamiltonian remains an additional physical requirement. The
construction fixes the speed of this radion only.
[Five-dimensional metric reduction in the Einstein frame](https://link.springer.com/article/10.1140/epjc/s10052-025-14560-9)

## A protected exterior-algebra shape and its signed exchange

Six orbitals in two triples admit the three-fermion Slater vector
\[
 u(S)=\bigwedge_{i=1}^3 \big(e_i+\sum_j S_{ji}f_j\big).
\]
Its four grades, in oriented minor bases, are \(1,S,\operatorname{cof}S,\det S\).
Thus the entries of the tensor, its adjugate and determinant can be
generated in one finite representation. For identical products of two
normalized three-fermion rays \(\psi\), let \(T=\sum_i a_i^\dagger b_i\) transfer
one fermion between replicas. The positive penalty \(TT^\dagger\) on
occupation \((3,3)\) is \(3I-\sum_{ij}a_i^\dagger a_j b_j^\dagger b_i\).
Its product expectation is \(3-\operatorname{tr}\gamma^2\) for the
one-particle density \(\gamma\), with \(0\le\gamma\le I\), \(\operatorname{tr}\gamma=3\).
Equality requires three occupied natural orbitals and hence a Slater
determinant. The exchange sum is the sum of nine elementary flavor swaps
between the two antisymmetrized triples. The finite linear kernel also
includes entangled states. On a symmetric positive Slater chart,
equal scalar endpoint amplitudes impose the determinant-one shape condition.

Let \(P\) exchange the two orbital triples and act by its third exterior
power on the physical three-fermion state. The exact overlap for real
symmetric shapes is \(\langle u(S),P u(T)\rangle=\det(S+T)\) by
Cauchy–Binet. After dividing by the geometric mean of the two diagonal
overlaps the logarithm for \(T=S+dS\) is
\(\operatorname{tr}[(S^{-1}dS)^2]/8+O(\|dS\|^3)\). This includes
noncommuting shear directions. More directly, the Hermitian bond
\((P\otimes P)(F-I)\) with full replica swap \(F\) has every identical
product in its zero eigenspace. Its exact expectation in normalized
\(u\otimes v\) is
\[
 |\langle u,Pv\rangle|^2-\langle u,Pu\rangle\langle v,Pv\rangle .
\]
It measures a spatial stiffness weighted by the two diagonal overlaps.
A single on-site pulse generated by \(P\) takes a generic Slater
determinant outside its coherent orbit. For \(S=\operatorname{diag}(2,3,1/6)\)
at time 0.3 the exact penalty expectation in the product of two copies
of the evolved state is 0.2601472. A one-body Hermitian Hamiltonian does
preserve the Slater orbit, but its Riccati vector field
\(i\dot S=c+dS-Sa-SbS\) cannot give a free kinetic generator stationary
at every positive real symmetric \(S\). Setting \(S=tI\) forces
\(c=b=0,d=a\), and the remaining commutant is scalar.

A radial spinor with amplitude ratio \(s>0\) can encode \(r=s^3\),
\(X=s^4 S\), \(Y=s^2\operatorname{cof}S\) for \(\det S=1\). The
powers are unsigned products of identical qubit amplitude ratios.
They give \(XY=r^2 I\), \(\det X=r^4\). The resulting flat ambient form
\(-\operatorname{tr}(dX\,dY)-8dr^2\) has signature \((6,7)\) and pullback
\(V\{\operatorname{tr}[(q^{-1}dq)^2]-(\operatorname{tr}q^{-1}dq)^2\}\)
for \(q=X,V=r^2\). This encodes the constrained configuration. The
exchange pulse calculation exhibits the extra dynamical condition on
its generator.

## Coframe charges and the kinetic energy of four equal cross bonds

A different realization gives the full homogeneous *densitized-lapse*
cometric as a shift of an actual eigenvalue. Let the three row vectors
of a real coframe \(E\) have conjugate momenta \(P\). Use
\(q=EE^T\), \(\det E>0\). The gauge group rotates the three internal
components simultaneously on the right. Its zero angular momentum
requires \(K=E^TP\) symmetric. The canonical one-form gives
\(P=2\pi E\), where \(\pi\) is conjugate to \(q\). In particular,
\[
 \operatorname{tr}(K^2)-\tfrac12(\operatorname{tr}K)^2
 =4\big\{\operatorname{tr}[(q\pi)^2]-\tfrac12(\operatorname{tr}q\pi)^2\big\}.
\]
This reduction gives all five shears and the signed trace on the
whole positive cone.

On a four-qubit cell put \(H_0=-J A\cdot B\), \(J>0\), with the same
pair totals as above. This uses four equal crossed ferromagnetic
bonds. The singlet-pair reference \(\eta\) has zero energy. Let
\(D_A=s_1-s_2,D_B=s_3-s_4\). The nine vectors
\(D_{A,i}D_{B,j}\eta\) are an orthonormal Cartesian triplet-pair basis.
In the even sector under simultaneous pair transpositions this basis
and \(\eta\) exhaust the states. The spin-zero, one and two excitation
energies are \(2J,J,-J\), respectively. Let the interaction be
\[
 W=\sum_{ij}K_{ij}D_{A,i}D_{B,j}.
\]
It is one invariant per row of the coframe, the Hermitian product of
\(E_a\cdot D_A\) and \(P_a\cdot D_B\), with Weyl ordering of the
canonical products. The scalar \(W\) preserves total internal angular
momentum. On a physical singlet the antisymmetric source annihilates
the initial state. Every \(D_A\) interchanges the singlet and triplet
of its pair, so \(W\) connects the reference only to the triplet pair.
For classical inputs the eigenvalue continued from the simple even
level at zero therefore satisfies
\[
 E_\eta(\epsilon)=\frac{\epsilon^2}{J}
 \big\{\operatorname{tr}(K^TK)-\tfrac12(\operatorname{tr}K)^2\big\}
 +O(\epsilon^4),\qquad K=K^T.
\]
Changing the sign of \(W\) by reversing a single pair gives equality of
the two spectra, which removes odd powers. In a bounded slow quantum
register the same Schur coefficient uses the ordered quadratic form
\(\sum_A D_{AA}\widehat K_A^\dagger\widehat K_A\) with weights
\((-1/2,1,1,1,1,1)\) on orthonormal trace and shear components.
Thus the force at this order comes from a varying body charge in a
canonical Hamiltonian. It does not require projection of free
straight-line dynamics onto a curved shape embedding.

The coframe, the excited reference and the rod–spin interaction are
additional microscopic choices. For small \(\epsilon\|W\|/J\) on a
fixed bounded range, the physical homogeneous kinetic coefficient
still needs the factor \(1/\det E\) necessary to convert a densitized
lapse to proper lapse. Generalizing the four crossed bonds to include
rung couplings gives another sharp check on a possible implementation
by two successive ordinary exchanges. If the rung gaps are
\(r_A,r_B\), the trace and quintet gaps shift together by \(r_A+r_B\).
The required inverse-gap ratio forces \(r_A+r_B=0\). When the two
individual rung gaps are nonzero, the denominators of the two
singlet-to-single-triplet paths consequently cancel for commuting
rod sources. A purely sequential two-rung mechanism of this kind
fails to generate the coframe drive. A separate invariant
rod–spin interaction, or a mediator giving that interaction,
is required for this construction.

The executable comparison tests the full 16-state spin matrices on twenty
coframes, including off-diagonal momenta. The worst error in the Schur
coefficient is \(8.6\,10^{-14}\). It separately checks the trace and
shear signs, the true eigenfrequency limit, the Grassmannian
occupation defect and the noncommuting signed metric.
[Finite exchange and coframe tests](scripts/tensor_plucker_coframe_exchange.py)

## An exterior-algebra hopping chain supplies the proper-volume denominator

A finite Hermitian extension generates \(1/v\), where \(v=\det E>0\),
from three couplings individually linear in the rods. It avoids evaluating
a determinant in a hopping amplitude. Let \(A,B,C\) be left exterior
multiplication by the three row vectors of \(E\) between consecutive
grades \(0,1,2,3\) of \(\bigwedge\mathbb C^3\). In the fixed orientation,
\(CBA=-v\). Let \(L=-J(s_1+s_2)\cdot(s_3+s_4)\) restricted to the
nine triplet-pair states. On the auxiliary chiral graph take
\[
 M=\begin{pmatrix}
 A&I&0&0\\
 0&B&I&0\\
 0&0&C&I\\
 0&0&0&L
 \end{pmatrix},\qquad
 H_f=\begin{pmatrix}0&M^\dagger\\ M&0\end{pmatrix}.
\]
The other entries act identically on the spin payload. Row dimensions
are \((3,3,1,1)\) and column dimensions \((1,3,3,1)\), in units of the
payload size. Solving \(Mx=(0,0,0,y)\) by successive elimination gives
\(x_0=(vL)^{-1}y\). The two same-end inverse blocks vanish by chirality.
For the equally weighted pair of end ports \(J_+=(J_l+J_r)/\sqrt2\)
one therefore obtains the exact compression
\[
 J_+^\dagger H_f^{-1}J_+=v^{-1}L^{-1}.
\]
This holds at every positive coframe, including arbitrary anisotropy.
For \(v\ne0\) the graph has no zero eigenvalues. Over a compact
nondegenerate coframe chart the inverse norm is uniformly bounded.

The source product \(E^TP\) can also be produced by hoppings separately
linear in the rods and momenta. Introduce a unit dimer for each row and
single-triplet component. Its left port receives the source
\(S=\bigoplus_a(P_a\cdot D_B)\eta\), and its partner is linked to the
two coframe-chain end ports by
\(J_+U\), where \(U(\xi_1,\xi_2,\xi_3)=\sum_a (E_a\cdot D_A)\xi_a\).
The full fast block on the exterior graph and these two buffer layers is
\[
 \mathcal F=\begin{pmatrix}
 H_f&0&J_+U\\0&0&I\\U^\dagger J_+^\dagger&I&0
 \end{pmatrix}.
\]
Solving its three row equations gives the left-buffer inverse compression
\(U^\dagger J_+^\dagger H_f^{-1}J_+U\).
Adding one zero-energy reference with weak coupling \(\epsilon S\)
therefore gives the actual eigenvalue continued from zero the coefficient
\[
 -S^\dagger U^\dagger (vL)^{-1}US
 =\frac{4}{Jv}\big\{\operatorname{tr}[(q\pi)^2]
                    -\tfrac12(\operatorname{tr}q\pi)^2\big\}.
\]
The remainder is \(O(\epsilon^4)\) after multiplying the coefficient by
\(\epsilon^2\). The reference is a middle band. The 163-state construction
uses finite hopping paths, oriented exterior creation and a specified
coframe phase space, all additional structure compared with the original
four-spin vacuum. With slow quantized rods the zero-energy Schur
quadratic form has ordered products \(S^\dagger U^\dagger(vL)^{-1}US\). Its classical principal symbol is the displayed expression. An operator
error bound uniformly in unbounded momenta or at degenerate volume
requires separate control. At a fixed cutoff and smooth nondegenerate
data the finite-matrix calculation tests the directly measured energy. Halving the source strength twice reduces the error in its quadratic
coefficient from .02176 to .00545 and then .00136.

## One spin susceptibility for kinetic and intrinsic spatial curvature

On a general real triplet-pair tensor the same response \(-J L^{-1}\)
has weights \((1,-1,-1/2)\) on its traceless symmetric, antisymmetric
and scalar components. Write \(e=E^T\) with rows now indexed by
internal components, and
\(B=(\operatorname{curl}e)e^T/v\). The native signed quadratic form is
precisely the three-dimensional teleparallel torsion scalar
\[
 (B,DB)=\|\mathcal P_2 B\|^2-\|\operatorname{skew}B\|^2
               -\tfrac16(\operatorname{tr}B)^2=T.
\]
The coframe identity of §96 gives
\(R(q)=-T+2 v^{-1}\partial_i(v V^i)\), with
\(V_b=-\epsilon_{bad} B_{ad}\) in the local frame.
The exterior-chain numerator is the polynomial
\((\operatorname{curl}e)e^T\). The denominator \(v\) comes from hopping.
Thus a second source arm with coframe circulation in place of physical
momentum gives \(-\int vR(q)\) at constant lapse up to boundary flux,
to all orders in smooth coframe amplitude.

A variable lapse can be tested by feeding different sources to the two
end ports. For a real left tensor \(X\) and right tensor \(Y\), each
with port normalization \(1/\sqrt2\), the endpoint cross term yields
\((X,DY)/(Jv)\) with no diagonal port contribution. Choose
\(X=vB\), \(Y=(\operatorname{curl}(N^2 e))e^T/N\), for \(N>0\).
On smooth data, \(Y=v(NB+2C)\), \(C_{ad}=\epsilon_{adi}e_i{}^k\partial_k N\),
where \(e_i{}^k\) denotes the dual frame. Then
\((B,DC)=V^k\partial_kN\) and the exchange energy integrates to
\[
 J^{-1}\int \{NvT+2vV^k\partial_kN\}
      =-J^{-1}\int NvR(q)
\]
on a torus. The equivalent linear formula \(v(NB+2C)\) also extends
to smearings with zeros. In an explicit nonconstant-lapse curved periodic
example, bare multiplication by \(N\) gives \(+0.005873757\) whereas the
paired ports and an independent Levi-Civita calculation both give
\(-0.092005467\). These coefficients follow from the four crossed spin
bonds. Selecting the curvature source, the ordering of the two lapse
powers, relative channel amplitudes and a common physical clock remains
a microscopic design choice. Their joint emergence from the original
vacuum requires dynamics fixing those choices.
[Exchange, volume and curvature verification](scripts/tensor_plucker_coframe_exchange.py)

The coefficient of the lapse-gradient port admits an independent
criterion within this first-derivative family. Retain the unit-lapse
coupling and let the right port be \(v(NB+kC)\). On the flat periodic
coframe \(e=R_x(x)R_y(y)\) with both angles of period \(2\pi\),
\(q=I\) and the torsion trace in coordinate components is
\(V=(0,-\sin y,0)\). This follows from
\(V_i=\sum_j(e^T\partial_j e)_{ji}\). Setting
\(N=1+\delta\cos y\), \(0<|\delta|<1\), gives mean residual
\((k-2)\delta/2\). Flat-frame orientation independence forces
\(k=2\). Equivalently, the chiral ports then couple to
\(B\) and \(N^{-1}\operatorname{curl}(N^2 e)e^T/v\).
The original seed has global spin covariance. A proof of independence
under separate local frame orientations in its physical evolution
would be an additional result.

This flat-frame calibration holds the inertial spin connection fixed
at zero while changing the coframe, and assumes that the spatial
energy is a functional of the coframe and lapse alone. If an independent
flat connection is jointly rotated, the covariant torsion, including
for the rotated flat rods, transforms homogeneously. The test then gives
zero for every gain and cannot select the coefficient.

## Measuring a clock gradient with Clifford multiplication

There is a direct virtual-transition test of the same gain that requires
no rotated-frame Ward identity. In four Euclidean internal dimensions
represent the torsion input by four two-forms \(t_a\) and define
\[
 A(t)=\sum_a\iota_a t_a,\qquad B(t)=\sum_a e_a\wedge t_a.
\]
These are the two outputs of a single Clifford multiplication.
They have grades one and three. Their adjoint images are orthogonal,
\(A A^\dagger=3I\), \(B B^\dagger=3I\).
Couple the zero-energy reference, with a common source amplitude,
to a direct copy \(t\) at energy \(-2J\) and to \(A(t)+B(t)\) in an
exterior Fock carrier with Hamiltonian \(J(1+\widehat n)\).
Here \(\widehat n\) counts the total exterior grade. On these two
outputs the measured energies are \(2J\) and \(4J\). With each
unordered pair counted once, the actual Schur coefficient is
\[
 \frac{1}{J}\left(\tfrac12\|t\|^2
                  -\tfrac12\|A(t)\|^2-\tfrac14\|B(t)\|^2\right).
\]
Its eigenweights are \(+1/2,-1,-1/4\) on the 16-component tensor
and the four-component vector and axial channels, respectively.
Twice this coefficient in units of \(J^{-1}\) equals the conventional
full-index torsion scalar
\(T_4=\tfrac14t_{abc}t_{abc}+\tfrac12t_{abc}t_{cba}-t_{aab}t_{ccb}\).
For the static temporal coframe \(e^0=N\,d\tau\) the added components
are \(t_{0i0}=w_i=e_i{}^k\partial_k\log N\) and \(t_{00i}=-w_i\).
The antisymmetric grade-three output is unchanged.
The total increment in \(T_4\) is exactly \(2 w_i V_i\) for the
spatial trace \(V_i=\sum_{a=1}^3 t_{aai}\). The direct and
grade-one transitions cancel the term proportional to \(\|w\|^2\).
Multiplication by the proper four-volume \(Nv\) gives precisely the
lapse-gradient contribution above. The 33-state numerical experiment
on the actual levels has gain 1.99997901 at source strength .001
and limiting gain 2. It also checks all 24 input components against
the full-index contraction, with maximum absolute error
\(5.1\,10^{-15}\) on eight independent inputs.

The direct branch, its signed gap, the unit offset of the grade
Hamiltonian and its normalization relative to the Clifford branch
are specific to this microscopic clock detector. Changing the offset
or the relative clock coupling changes the measured gain or produces
a nonzero pure-clock-gradient cost. The four-spin seed by itself
does not supply these additional levels. This calculation realizes
a positive-lapse *static* time-leg measurement. It does not establish
an autonomous Lorentzian many-cell time evolution or derive the proper
four-volume weighting for the clock detector from that seed.

A second implementation uses the true gapped ground as the reference
for the Clifford detector. On a blank and a direct tensor port apply
two positive pins of strength \(J\) toward the blank and toward
\(z=(|0\rangle+\epsilon|t\rangle)/\sqrt{1+\epsilon^2\|t\|^2}\).
Their ground shift starts at \(+J\epsilon^2\|t\|^2/2\). Couple the
same blank to the two Clifford outputs by the ordinary linear source
\(J\epsilon(|A(t)+B(t)\rangle\langle0|+\mathrm{h.c.})\), with their
positive energies \(J(1+\widehat n)\) as above. At zero source the
ground is unique with gap \(2J\). Second-order perturbation gives
the same signed response. The explicit ground eigenvalue in the
33-state test gives a clock gradient gain of 1.99998922 at strength
.001. The positive pin is nonlinear in the source. Its direct contact
term supplies the positive part of the response.

## A true vacuum density at a coframe contact

For three oscillator coordinates put \(b=x+q\nabla_x\), where
\(q=EE^T>0\), and \(H_E=\sum_i b_i^\dagger b_i\).
The Hamiltonian involves dot products of the coframe rows and polynomial
differential operators. Its unique normalized ground is
\[
 \psi_E(x)=\pi^{-3/4}v^{-1/2}\exp[-x^Tq^{-1}x/2],\qquad v=\det E,
\]
with gap \(2\lambda_{\min}(q)\). This follows by diagonalizing
the real positive \(q\) and scaling each oscillator coordinate.
Its ground position covariance is \(q/2\). A normalized isotropic
Gaussian contact \(c_a\) with exponent \(-|x|^2/(2a^2)\) has the
exact response
\[
 \frac{|\langle c_a,\psi_E\rangle|^2}{8a^3}
     =\frac{1}{v\det(I+a^2 q^{-1})}.
\]
The convergence to proper inverse volume is uniform on compact
positive charts. Put the preceding two pins on the span of the
contact orbital and the direct tensor, and couple the Clifford ports
to that same orbital. Every term of the true-ground second-order
response then acquires the same squared overlap. Excited oscillators
do not enter at this perturbative order because the linear source
takes the ground only into direct and Clifford detector ports.
A finite Hermite calculation retaining the exact ground contact
gives a volume factor of 0.76102309 at finite source against an exact
coefficient of 0.76106778. The positive real ground section has zero
Berry connection, while its quantum metric is
\(\tfrac18\operatorname{tr}[(q^{-1}dq)^2]\). Its gap stays open
for a slowly moving coframe bounded away from degeneracy. This
oscillator Hamiltonian still takes its coframe from an external slow
register.

## Five vector replicas give exact proper-volume weighting at finite contact width

Let \(X_{ia}\) be fifteen canonical coordinates, three physical vector
components and five identical replica labels. The unweighted positive
Hamiltonian
\[
 H_{\rm ang}=\Lambda\sum_{a<b}
     [\,X_a\cdot P_b-X_b\cdot P_a\,]^2
\]
is the angular Casimir for replica rotations. Its entire ground space
consists of square-integrable functions of the intrinsic Gram matrix
\(q=XX^T/5\). Indeed generators of the compact connected rotation
group annihilate each zero vector, and any two full-rank matrices with
the same Gram matrix differ by such a rotation on the right. The unused
two replica directions permit a determinant correction from \(O(5)\)
to \(SO(5)\). Rank-deficient points have measure zero in Lebesgue
space. The orthogonal ground projection is Haar averaging and carries
a uniform gap above the invariant sector for fixed \(\Lambda>0\)
through the compact-group Casimir. This vacuum code is degenerate in
the physical metric.

For fixed \(q>0\), the first replica position is \(\sqrt{5q}\) times
the first three coordinates of a uniform vector on \(S^4\). The latter
are uniform on the three-dimensional unit ball. This follows from
normalizing five independent standard Gaussians: the squared length
of the first three components has the \(\operatorname{Beta}(3/2,1)\)
law and the direction is independent and uniform. The conditional
position density is therefore constant throughout its ellipsoid,
\[
 p(y\mid q)=\frac{3}{4\pi\,5^{3/2}\sqrt{\det q}}\,
       {\bf1}_{\{y^Tq^{-1}y<5\}} .
\]
In particular, choose any nonnegative bounded unit-mass contact
\(\rho\) supported in a ball of radius \(a\). If
\(a^2<5\lambda_{\min}(q)\), ground compression of the physical
multiplier \(\rho(X_1)\) equals exactly
\(3/(4\pi5^{3/2}\sqrt{\det q})\). This is a finite-width identity
without a prescribed coframe, a delta-function limit or replacement
of the local determinant by its expectation. For other replica counts
\(R>3\), the angular density instead has the profile
\((1-y^Tq^{-1}y/R)^{(R-5)/2}\) inside its support.

The collective currents \(K_{ij}=\sum_a X_{ia}P_{ja}\) commute with
replica rotations. On the reduced cotangent space
\(P=2\pi X/5\), so \(K=2q\pi\), generally a nonsymmetric matrix.
For every real \(K\) the full spin response is
\[
 (K,DK)=\operatorname{tr}(K^2)-\tfrac12(\operatorname{tr}K)^2.
\]
The spin-one sector gives the required negative square of the
antisymmetric component. Equivalently, in the passive Clifford
detector supply only spatial two-forms
\(t_{a,bc}=\epsilon_{bcd}K_{ad}\). Its direct tensor norm is
\(\|K\|^2\), its contraction norm is
\(2\|\operatorname{skew}K\|^2\), and its exterior cube has
norm squared \((\operatorname{tr}K)^2\). Thus the true-ground
coefficient from the two pins and the grade ladder is \(J(K,DK)/2\).

To implement the finite contact, multiply each direct pin input and
each linear detector source by \(\sqrt{\rho(X_1)}\), with the rod
current acting first. Take the blank sector energy to be
\(H_{\rm ang}\), and the fast detector branches to have their
stated fixed positive gaps. At leading order the source maps into
these fixed branches. All normal angular excitations in the blank
have zero direct matrix element. Ground compression then puts exactly
the angular average of \(\rho\) between the two currents. The real
principal Hamiltonian on every compact regular metric chart inside
the support condition is therefore proportional to
\[
 \frac{4}{\sqrt{\det q}}
   [\operatorname{tr}((q\pi)^2)-\tfrac12(\operatorname{tr}q\pi)^2] .
\]
Ordered quantum currents act on the Gram wave functions with the
Jacobian inherited from the fifteen coordinate variables. Statement
of the principal symbol does not fix all subprincipal orderings.
On smooth bounded source cutoffs ordinary degenerate perturbation
theory with the angular and detector gaps controls this coefficient.

The same contact also measures both scalar terms. For any spatial
covector \(g\), ordinary Cauchy–Binet gives the pointwise identity
\[
 5^{-2}\sum_{a<b} [g\cdot(X_a\times X_b)]^2
       =g^T\operatorname{cof}(q)g.
\]
The scalar momentum and these ten oriented flux components may be
put into the *direct* pin port with the same unit strength. Their
compressed coefficient is proportional to
\([p_\chi^2+g^T\operatorname{cof}(q)g]/\sqrt{\det q}\).
Thus a common oscillator contact yields the kinetic and spatial
metric weights of a minimally coupled scalar without programming a
separate function of volume. Equal pin strengths, the choice of
the scalar derivative port and the protected ground representation
are still microscopic inputs. The local angular code does not
supply a rule transporting replica orientations between neighboring
cells, a full constraint algebra, or a proof that the original
four-spin vacuum realizes these added interactions.

For operator sources the positive pins can be defined by the
orthogonal projection onto the graph of the bounded cutoff map
\(\epsilon W:\mathcal H_{\rm blank}\to\mathcal H_{\rm direct}\).
Its expansion contains the contact \(\epsilon^2W^\dagger W\).
The bare positive vacuum is gapped above the degenerate Gram sector.
Turning on the signed effective kinetic energy can favor large
trace momenta. Stability of a gravitational ground state after
constraint reduction and removal of momentum cutoffs is separate.

The finite-contact test samples the indicated Haar orbit directly.
For a nonspherical Gram matrix, two distinct nonzero contact radii
give normalized densities 1.00072 and 0.99947. An independent test
of the ten-flux scalar cofactor identity gives error
\(1.1\,10^{-16}\).

### The continuum lapse bracket on the fifteen replica coordinates

Promote the five \(X_{ia}\) to spatial covector fields on a closed
three-manifold, with conjugate vector densities \(P^{ia}\) of weight
one and the canonical Poisson bracket. Compactly supported smearings
also suffice. Let \(K=XP^T,\ q=XX^T/5>0,\ v=\sqrt{\det q}\). Consider
the leading Hamiltonian after matching its kinetic and curvature
coefficients in ADM units,
\[
 H[N]=\int N\left\{\frac{\operatorname{tr}(K^2)
                  -(\operatorname{tr}K)^2/2}{4v}-vR[q]\right\}.
\]
These continuum transformation laws, the local curvature term and
the relative normalization are assumptions of this calculation. The
factor of four gives the usual ADM kinetic term on \(P=2\pi X/5\).
The Hamiltonian displayed here gives a specific invariant extension
of the compressed symbol to unrestricted \(P\).

Write \(\xi^i=q^{ij}(N\partial_j M-M\partial_j N)\). On the **full**
phase space, including nonzero replica angular momentum,
\[
 \{H[N],H[M]\}=D_{\rm hor}[\xi]
       =\int P:(B_\xi X),\qquad
 B_\xi=\tfrac12(\mathcal L_\xi q)q^{-1}.
\]
The colon sums the spatial and replica indices. To derive this,
differentiate the kinetic density with respect to \(P\), obtaining
\((2K-\operatorname{tr}(K)I)X/(4v)\). Variation of
\(-\int NvR\) with respect to \(q_{ij}\) gives
\(v[NG^{ij}+q^{ij}\Delta N-\nabla^i\nabla^jN]\). Its \(X\)
gradient multiplies this symmetric matrix by \(2X/5\). The two
kinetic terms have zero antisymmetrized bracket by ultralocality.
The Einstein tensors and the Hessian trace terms cancel between the
mixed terms, leaving
\(B_{\xi\,i}{}^j=(N\nabla_i\nabla_k M-M\nabla_i\nabla_k N)q^{kj}\).
The symmetric gradient of \(\xi_i\) gives the stated Lie derivative.
The resulting velocity of \(q\) is exactly \(\mathcal L_\xi q\).

A genuine spatial shift acts on \(X\) through
\(D_X[\xi]=\int P:\mathcal L_\xi X\). The difference has an explicit
local replica generator. Set \(X^+=X^T(XX^T)^{-1},\ \Pi=X^+X\),
\(V=\mathcal L_\xi X-B_\xi X,\ U=X^+V\). Since
\(VX^T+XV^T=0\), \(U\Pi\) is skew and \(\Pi U=U\). Consequently
\[
 A_\xi=U-(I-\Pi)U^T,\qquad A_\xi^T=-A_\xi,\qquad XA_\xi=V.
\]
With \(G[A]=\int P:XA\), the exact bracket is
\(D_X[\xi]-G[A_\xi]\). The matrices \(q,K\) are invariant under
arbitrary pointwise right \(SO(5)\) rotations, so \(G[A]\) for
independently smeared \(A\) commutes with \(H[N]\). Independently
smeared \(D_X\) generates the usual tensor and density Lie
derivatives. Together with the rotation algebra these identities
give a first-class continuum set \(H,D_X,G\). A minimally coupled
canonical scalar with matched speed adds its own spatial shift to
the bracket. The mixed gravity–scalar terms proportional to \(NM\)
cancel. For the field-dependent smearings on the right of the
lapse bracket, varying the momenta under the bracket also
differentiates those smearings with respect to \(X\).

The difference can be measured on the replica plane. Every lapse
velocity of \(X\) is left multiplication by a \(3\times3\) matrix,
which leaves \(\Pi\) fixed at each point. A spatial shift advects
\(\Pi\) by \(\xi^i\partial_i\Pi\). For example, take \(q=I\) and a
smoothly rotating replica plane, realized by rotating a row of
\(\sqrt5(I_3\ \ 0)\) into an unused replica direction as \(x^1\)
changes. Take \(N=1,\ M=x^1\) locally. The lapse bracket gives zero
velocity of \(X\) there while the spatial shift translates the plane.
The local angular constraints generate the missing motion even at
\(P=0\). Their squared Casimir has vanishing Hamiltonian vector field
on their common zero set. Thus the finite angular gap selects the
invariant code, while gauge transport of the underlying vectors
requires the individual generators. Full-rank frames have an
\(SO(2)\) stabilizer and nine independent fibre directions.

The [canonical differentiation test](scripts/tensor_replica_lapse_bracket.py)
uses curved periodic metrics, including off-diagonal components.
It independently differentiates the kinetic polynomial and the
integral of scalar curvature built from Christoffel symbols.
Across three unrestricted and three reduced momentum fields the
maximum bracket discrepancy was \(4.0\,10^{-15}\). The spatial shift
gave a replica projector speed of \(0.282\) in the same coordinates.
This tests the normalized continuum Hamiltonian. A particular finite
lattice still needs a construction of local lapse dynamics and
control of its higher spatial derivative terms.

## A frame-independent curvature measurement from the scalar spectrum

A scalar whose two contact energies were just derived has spatial
squared-frequency operator proportional to \(A=-\Delta_q\) on
\(L^2(v\,d^3x)\), with the usual choice of symmetric nearest-neighbor
flux difference in a lattice realization. It carries no local
replica orientation. An additional microscopic fermion pair can
measure its curvature without putting a curvature contraction into
a link. On a finite graph take a mobile and an immobile mode per
site, with positive one-particle Hamiltonians
\((A+M^2)^2-\delta I\) and \(\delta I\) for \(0<\delta<M^4\).
A weak local pair-creation coupling and its adjoint have amplitude
\(g\sqrt{N_x}\) at site \(x\) and \(N>0\) is the clock weight being
tested. At zero coupling the empty Fock vacuum is the unique ground.
To second order the shift is exactly
\[
  -g^2\,\operatorname{Tr}\big[N(A+M^2)^{-2}\big].
\]
The immobile fermion tags its source site in the virtual pair, so
only diagonal spatial matrix elements contribute. A particle–hole
basis gives the same energy as a sum of occupied levels of a local
quadratic Hamiltonian. Squaring the stiffness operator doubles its
lattice hopping range.

On a closed smooth three-manifold the trace exists at fixed \(M>0\).
Use \((A+M^2)^{-2}=\int_0^\infty t\exp[-t(A+M^2)]\,dt\).
The scalar heat kernel has diagonal coefficients 1 and \(R/6\) in
units of \((4\pi t)^{-3/2}\). Termwise Laplace integration gives
\[
 \operatorname{Tr}[N(A+M^2)^{-2}]
 =\frac{1}{8\pi M}\int Nv
  +\frac{1}{96\pi M^3}\int NvR+O(M^{-5}).
\]
There is no lapse-gradient convention in this derivation: the external
proper-time test multiplies an actual local transition probability.
The sign of the curvature energy is fixed by a virtual transition out
of a true ground. The local scalar kinetic and flux characteristic
must hold through the detector wavelengths, well above the lattice
spacing and well below the curvature radius. At fixed \(M\) a
consistent uniformly elliptic periodic finite-difference or finite-element
discretization has convergent traces if its fixed modes converge to
those of \(A\). Indeed comparison with the periodic lattice Laplacian
by min–max gives the trace tail bound
\(C\sum_{j>k}(1+j^{2/3})^{-2}=O(k^{-1/3})\) uniformly in the mesh. Multiplication by bounded \(N\) preserves this bound. This explains
the ordered continuum and subsequently large-\(M\) limits. Conditions
for a specific underlying mesh or spin continuum require proof for
that implementation.
[Primary heat-kernel treatment of induced gravitational interactions](https://repozytorium.uni.lodz.pl/bitstream/handle/11089/5231/1-s2.0-S0370269309002494-main.pdf?isAllowed=y&sequence=1)

On the round three-sphere of radius \(r\), eigenvalues
\((k^2-1)/r^2\) have multiplicities \(k^2\), \(k\ge1\).
For constant unit lapse and \(Mr>1\), summing the resolvent gives
\[
 \frac{\pi r^4}{4}\left(\frac{\coth(\pi b)}{b}
                       -\pi\operatorname{csch}^2(\pi b)\right),
 \qquad b^2=M^2r^2-1 .
\]
After subtracting the leading volume term, the exact normalized
curvature coefficient at \(Mr=34\) is 1.00064926. The finite-fermion
test also checks an inhomogeneous clock multiplier that does not
commute with its spatial matrix.

This detector generates a volume energy twelve times \(M^2\) times the
curvature coefficient, and further higher-derivative terms. Its mass
scale and pair amplitude are free. The microscopic model would still
have to tie its curvature normalization to the Gram kinetic response
and the scalar clock speed. A spatial spectrum by itself does not
guarantee Lorentzian time evolution or off-shell refoliation invariance.
[Finite matrix and scalar spectrum tests](scripts/tensor_plucker_coframe_exchange.py)

### The finite-mass vacuum fails a transverse two-lapse test

Take the actual spatial response \(F_m[N]=\operatorname{Tr}
N(A+m^2)^{-2}\) above, where \(A=-\Delta_q\). Work first on flat
three-space, in Fourier coefficients per unit volume (equivalently
after the large-box limit). Subtract the volume term. Rotational
symmetry and spatial covariance force the remaining first variation
in \(q_{ij}\) to be transverse: the volume-subtracted functional
vanishes on the flat background for every \(N\), so its variation
under a simultaneous coordinate transformation of \(q,N\) has no
contribution from varying \(N\). Its full first metric derivative is
\[
 \frac{1}{96\pi m^3}(\partial_i\partial_j-\delta_{ij}\Delta)
       f(\sqrt{-\Delta}/(2m))N,\qquad
 f(x)=\frac{3}{2x^2}
       \left(\frac{\arctan x}{x}-\frac{1}{1+x^2}\right).
\]
This sign uses variation with respect to the covariant metric.
For an independent derivation take \(q=e^{2\sigma}I\) on spatial
half-densities. The first vertex of \(A\) connects \(p,p+k\) with
coefficient \(-[p^2+(p+k)^2+k^2/2]\sigma_k\).
Write \(G_p=(p^2+m^2)^{-1}\). The resolvent derivative uses
\(G_pG_{p+k}(G_p+G_{p+k})\). Combining the two denominators with
a Feynman parameter gives
\(\int G_pG_{p+k}d^3p/(2\pi)^3=\arctan(|k|/(2m))/(4\pi|k|)\).
The conformal response minus its value at \(k=0\) is therefore
\((\arctan(x)/x-1/(1+x^2))/(4\pi m)\), fixing the multiplier.
In particular
\[
   f(x)=\frac32\int_0^1 \frac{1-t^2}{(1+x^2)(1+x^2t^2)}dt,
   \qquad f(0)=1,\quad f(x)=1-\tfrac65 x^2+O(x^4).
\]
It decreases strictly to zero. A positive mixture of finite masses
with finite matched curvature coefficient retains the strict decrease.

This is a failure of the shift algebra itself at finite \(m\), even
if the normalization of the long-wavelength kinetic term is matched.
Combine the detector with the ultralocal Gram kinetic above. At
flat \(q\), take two lapse waves of noncollinear momenta \(k,l\).
After trace reversal by the kinetic term, the coefficient paired
with a transverse traceless momentum at \(k+l\) is proportional to
\[
 E^{ij}\big[k_i k_j f(|k|/(2m))-l_i l_j f(|l|/(2m))\big].
\]
One can use real cosines, or equivalently test the complex Fourier
coefficient and its conjugate. Every spatial shift has zero pairing
with this divergence-free momentum. For \(k=(1,0,0),l=(0,2,0)\),
let \(e=(2,-1,0)/\sqrt5,\ z=(0,0,1)\), \(E=ee^T-zz^T\).
Then \(Ekk=Ell=4/5\); at \(m=1\) the displayed coefficient is
\(0.268539250\). It cannot be absorbed in a redefinition of the shift
vector. Equivalently the commutator acting on the flat metric has
a transverse strain. This is a test of the leading pair susceptibility
and ultralocal kinetic together. Extra momentum or detector terms
are independent physical changes.

### An equal-dispersion pair suppresses the vacuum response to a lapse gradient

There is a local alternative with the same curvature energy at
unit lapse and a different dynamical response to changing the lapse.
Set \(B=A+m^2,\ d=B^2\). Give each of two fermions dispersion \(d/2\)
and couple them by real on-site pair creation of strength \(g\) and
its adjoint. This doubles the hopping range of \(A\) and adds no
long-range link if \(A\) has finite range. Compare this with the
previous choice of dispersions \(d-\delta,\delta\). In the
particle–hole basis the two one-body Hamiltonians are
\[
 K=c(d)I+\tfrac12d\,\sigma_z+g\sigma_x,\qquad
 c(d)=d/2-\delta\ \text{or}\ c(d)=0 .
\]
Use a real scalar \(A\) in a spatial half-density basis. For both
choices, assign a lapse to each one-body matrix by \(K[N]=\{N,K\}/2\),
the average of the two endpoint clock rates; include the same
localization of the normal-ordering constant from transforming
the second fermion into a hole. This specific microscopic clock
placement is part of the construction. The exact filled ground of
the uniform Hamiltonian has local energy response
\[
  \langle H_{\rm fast}[N]\rangle_\Omega
     =\operatorname{Tr}N\,\frac{d-\sqrt{d^2+4g^2}}{2}
\]
in either case, by diagonalizing \(K\) in each eigenspace of \(A\).
It is the projected *energy density* of the uniform vacuum; allowing
the vacuum to relax in a changed lapse is a further experiment.

**A controlled curvature limit.** Choose \(g^2=96\pi b\,m^3\),
\(b>0\), in the continuum units of the detector. Its gap grows
faster than \(g\). For a fixed smooth closed spatial geometry the
difference between this exact response and \(-g^2F_m[N]\) is
bounded by \(g^4\|N\|\operatorname{Tr}B^{-6}=O(m^{-3})\).
The same order holds for each smooth first metric variation:
\(\|B^{-1/2}(\delta A)B^{-1/2}\|\) is bounded on compact regular
families, and Schatten Hölder bounds the differentiated trace of
\(NB^{-j}\) by \(j\|N\|\|B^{-1/2}\delta A B^{-1/2}\|
\operatorname{Tr}B^{-j}\). The convergent square-root expansion has
ratio bounded by \(4g^2/m^8\). The smooth heat-kernel expansion then
gives for the exact answer
\[
 -12bm^2\int Nv-b\int NvR+O(m^{-2}),\qquad v=\sqrt{\det q},
\]
including its variation along fixed smooth metric directions.
The mass limit follows the spatial continuum limit. Keeping a fixed
finite volume coefficient requires a cosmological volume subtraction
or a separately matched bare cosmological term. Taking the Poisson
bracket with the derived regular Gram kinetic only evaluates these
first variations along its two smooth velocities. Thus after the
volume adjustment and relative kinetic calibration the two-lapse
bracket tends to the continuum ADM shift, modulo replica rotations,
with error \(O(m^{-2})\) on fixed smooth classical fields. This
estimate gives neither uniformity over mesh-scale shears nor a
quantum field limit for the slow metric.

The fast ground also decouples from any fixed finite set of smooth
metric directions in norm in a fixed physical box. Its mixing angle
is \(\theta(A)=\tfrac12\arctan(2g B^{-2})\), up to an orientation
sign. The mean number of pairs is at most
\(g^2\operatorname{Tr}B^{-4}=O(m^{-2})\).
For a fixed smooth variation, applying the product rule to the two
resolvent factors of \(B^{-2}\) gives
\(\|\delta B^{-2}\|_{\rm HS}\le
2\|B^{-1/2}\delta A B^{-1/2}\|(\operatorname{Tr}B^{-4})^{1/2}\).
The divided differences of the arctangent bound the
Hilbert–Schmidt norm of \(\delta\theta\) by \(g\|\delta B^{-2}\|_{\rm HS}\).
The norm of the differentiated occupied projector and the
ground-state quantum metric follow from these same mixing angles.
In particular the squared norm of the orthogonal ground derivative
is \(O(m^{-2})\) in each such direction. Summing over a growing
number of metric degrees of freedom would require another estimate.

**A test that separates the two local Hamiltonians.** On flat
three-space change the lapse to \(1+s n(x)\). Write the second-order
energy shift per volume as \(-s^2\sum_k |n_k|^2 \mathcal S_m(k)\),
with a spatial Fourier density in the infinite-volume notation.
With \(q=p+k,\ d_p=(p^2+m^2)^2,\ s_p=\sqrt{d_p^2/4+g^2}\),
\(e_\pm(p)=c(d_p)\pm s_p\), and
\(\theta_p=\tfrac12\arctan(2g/d_p)\), ordinary perturbation theory
of the *filled* ground gives exactly
\[
 \mathcal S_m(k)=\int\frac{d^3p}{(2\pi)^3}
 \frac{[e_+(q)+e_-(p)]^2}{4[e_+(q)-e_-(p)]}
      \sin^2(\theta_q-\theta_p).
\]
The energy **sum** comes from the endpoint average in \(K[N]\).
The energy **difference** is the virtual excitation gap. The
normal-ordering constant is linear in the lapse. For fixed \(k\),
the calibrated large-mass limits are
\[
 \begin{aligned}
 c(d)=d/2-\eta m^4:\quad
 &\mathcal S_m(k)\longrightarrow
 b|k|^2(2-3\eta/2+9\eta^2/16),\quad 0<\eta<1,\\
 c(d)=0:\quad
 &m^2\mathcal S_m(k)\longrightarrow 9b |k|^4/10 .
 \end{aligned}
\]
For the first result the leading integrand is
\(g^2(d_p-2\delta)^2(k\cdot\nabla d_p)^2/(4d_p^5)\).
With equal dispersions, particle–hole symmetry supplies a second
energy difference in the numerator; the leading integrand becomes
\(g^2(k\cdot\nabla d_p)^4/(16d_p^5)\).
Rescale \(p=m u\), use the isotropic second and fourth moments
\(1/3,1/5\), and integrate the resulting powers of \(1+u^2\).
For bounded \(k/m\), the scaled Taylor remainders are dominated
by integrable rational tails, directly from
\(1+|u+k/m|^2\asymp1+u^2\) and positivity of the gaps.
The dispersion split therefore decides whether an order-one
\(\int|\nabla n|^2\) survives in the relaxed flat vacuum. Both
choices gave exactly the same uniform-lapse curvature response.
Equal dispersion removes this particular obstruction using local
microscopic hopping. It does not fix the coefficient \(b\) or
establish closure of the unprojected quantum generators.
[Independent quadrature, tensor bracket and filled-level checks](scripts/tensor_spectral_lapse_response.py)

The split is selected uniquely within this two-band dispersion ansatz
if one requires zero coefficient of \(|\nabla n|^2\) for the relaxed
flat vacuum at fixed mass. For a smooth radial center \(c(d_p)\) with
opposite-sign separated bands, replace \(k\) by \(t k\) in the last
integral and divide by \(t^2\). The limit is
\(\int c(d_p)^2(k\cdot\nabla\theta_p)^2/(2s_p)\,d^3p/(2\pi)^3\).
For \(g\ne0\), \(\theta_p\) has a nonzero radial derivative for
\(|p|>0\). Hence the coefficient vanishes only for \(c(d)=0\)
on the dispersion spectrum. The test supplies the selection
criterion; uniform-lapse ground energies alone leave the split open.

**Does this same vacuum supply the gravitational kinetic term?**
There is a direct independent test, using the uniform microscopic
Hamiltonian with a spatially homogeneous, slowly varying metric.
At \(q=I\) a velocity \(h=\dot q\) changes \(A_p\) by \(-p^T h p\).
The reactive, quadratic-in-velocity term per coordinate volume in
the adiabatic effective Lagrangian is
\[
 \int\frac{d^3p}{(2\pi)^3}
       \frac{4g^2(p^2+m^2)^2\, (p^T h p)^2}
            {[(p^2+m^2)^4+4g^2]^{5/2}}
 =\frac{b}{64m^6}\big[(\operatorname{tr}h)^2+
                    2\operatorname{tr}(h^2)\big]\,[1+O(m^{-5})].
\]
To derive it, the change of the occupied state has transition
amplitude \(\dot\theta_p\); eliminating the excited component gives
\(|\dot\theta_p|^2/(2s_p)\). Equivalently, for a unit static strain
vertex \(V_{+-}\) the change in its Euclidean quadratic response,
divided by the squared external frequency \(\nu^2\), is
\(|V_{+-}|^2/[(2s_p)((2s_p)^2+\nu^2)]\) in the quadratic-action
normalization. Its zero-frequency limit is the same coefficient.
The local metric-contact term cancels in this frequency difference.
Use \(\int p^4/(p^2+m^2)^8\,d^3p/(2\pi)^3
=5/(8192\pi m^9)\) for the asymptotic value. The transition gap
and angle are independent of \(c(d)\).

Thus the pair vacuum on its own has a finite matched *spatial*
curvature response but a vanishing temporal stiffness in this
scaling. At any finite mass its temporal response is positive on
both pure trace and shear, whereas the ADM kinetic form has
opposite signs on these two metric directions. No overall
normalization reconciles those signatures. This excludes obtaining
both Einstein terms merely by reusing this detector with the stated
homogeneous metric coupling. The separate microscopic Gram kinetic
used in the lapse calculation supplies essential physics.
[Independent finite-frequency response calculation](scripts/tensor_spectral_lapse_response.py)

The sign test extends beyond this particular dispersion. Let a
microscopic Hamiltonian depend on instantaneous parameters \(q\),
with a differentiable isolated nondegenerate ground and no explicit
slow-velocity terms. If the adiabatic susceptibility converges,
its symmetric inertia on a real direction \(h\) is
\[
 \langle Q\,\partial_h\Omega,\,
       (H-E_0)^{-1}_{\mathrm{exc}}\,Q\,\partial_h\Omega\rangle\ge0,
 \qquad Q=I-|\Omega\rangle\langle\Omega|.
\]
The inverse acts only on excited states. This follows directly
from second-order elimination, and positive sums and finite limits
preserve the inequality. A Berry term is first order in velocity.
Consequently an off-shell ADM conformal kinetic direction cannot
arise by this mechanism alone under a real change of slow coordinates.
The test concerns a fixed lapse before imposing the gravitational
constraints. Velocity contact interactions, an independent canonical
kinetic sector, or a subtraction of a divergent susceptibility
are outside its hypotheses.

### The force missed by freezing the vacuum, and a short clock pulse

Computing a bracket of two *projected* energies can give the wrong
instantaneous microscopic bracket even in the calibrated mass limit.
Let \(P(A)\) be the occupied one-body projector, and vary the slow
metric in a direction \(h\). The vacuum changes when \(A\) changes.
The difference between differentiating the ground energy density
and taking its derivative in the original fixed state is
\(\operatorname{Tr}[(\delta P)K[N]]\). The normal-ordering constant
cancels from this difference. For an inhomogeneous Fourier
component at flat \(q\) its integral has kernel
\[
 -\frac{s_p-s_r}{p^2-r^2}\sin^2(\theta_p-\theta_r)
             (\delta A)_{pr}N_{rp},\qquad r=p+k .
\]
Indeed \(P_p=(I-\mathbf n_p\cdot\sigma)/2\) with the two unit band
vectors at angle \(2(\theta_p-\theta_r)\). Trace
\((P_p-P_r)(K_p+K_r)/[2(p^2-r^2)]\) over the two bands. The
center \(c\) drops out exactly. The half-density metric vertex is
\((\delta A)_{pr}=-p_i h_{ij} r_j-|k|^2\operatorname{tr}(h)/4\).

At fixed \(k\) and \(g^2=96\pi b\,m^3\), the resulting coefficient
paired with \(h\) tends to
\[
             b\big[|k|^2\operatorname{tr}h+2k_i h_{ij}k_j\big] .
\]
The leading contracted integral is \(16g^2\int
(p^Thp)(p\cdot k)^2/(p^2+m^2)^5\,d^3p/(2\pi)^3\).
Rotational averaging uses
\(\int p^4/(p^2+m^2)^5\,d^3p/(2\pi)^3=5/(512\pi m^3)\).
The same rescaling and integrable-tail estimate as for the static
response controls the limit. The adiabatic curvature force was
\(b(kk^T-|k|^2 I)\) after the volume subtraction. The instantaneous
fixed-state force is instead \(-b(kk^T+2|k|^2 I)\). Its DeWitt
trace reverse is \(b(3|k|^2 I/2-kk^T)\). For \(N=1\) and a lapse
varying only in the \(y\) direction, its \(xx\) entry is nonzero.
It pairs with a divergence-free test momentum \(\pi^{xx}=\cos ky\)
to which every flat spatial shift gives zero. This distinguishes
the actual instantaneous mixed force in the principal slow bracket
from the adiabatic bracket, even when the fast vacuum has vanishing
excited-pair number in the limit.

There is a resolution of this test using the detector's *own* unitary
time evolution at fixed geometry. Smear its microscopic lapse
operator with a normalized real even Gaussian of width \(\tau\):
\[
 K_\tau[N]=\int w_\tau(t)e^{itK}K[N]e^{-itK}\,dt .
\]
Uniform evolution \(K_\tau[1]=K\) and the compressed energy density
are exactly preserved. In the equal-dispersion model the undesired
interband force kernel acquires the factor
\(\exp[-\tau^2(s_p+s_r)^2/2]\). With
\(\tau=m^{-7/2}\) in the fixed detector units it vanishes faster
than any inverse power of \(m\), although the duration of the pulse
tends to zero. The pulse is long compared with the inverse
interband gap. At \(|k|=b=1,\ m=64\), direct integration gives the
two force errors \(1.000165,\ 3.000091\) before smearing and less
than \(4\times10^{-20}\) after smearing. These errors are the term
from freezing the vacuum only; the finite spatial mass correction
to the adiabatic response remains.

The suppression also controls outgoing fast states on any fixed
smooth compact regular geometry. For the balanced bands an
interband gap is \(\Delta=s_p+s_r\), and the pre-smearing energy
sum in the vertex has magnitude at most \(\Delta\).
Using \(\sum_r|N_{pr}|^2\le\|N\|^2\), \(s_r\ge m^4/2\), and the
three-dimensional eigenvalue count of \(A\) gives
\[
 \|(1-P)K_\tau[N]P\|_{\rm HS}^2
 \le C\|N\|^2\,\tau^{-2}(1+\tau^{-3/4})e^{-c\tau^2m^8}.
\]
This is also the squared norm of the many-body particle–hole
leakage when the normal generator acts on the filled vacuum.
It follows by bounding \(\Delta^2 e^{-\tau^2\Delta^2}\) by a
constant times \(\tau^{-2}e^{-\tau^2\Delta^2/2}\), and summing
\(\exp(-c\tau^2s_p^2)\) over \(p\). Cauchy–Schwarz with the
Hilbert–Schmidt norm of \(\delta P\) then controls the missed
force on each smooth metric direction. An ideal projection onto
the diagonal band blocks would also cancel the term exactly.
The short pulse has an operational definition that avoids requiring
the exact spectral projector as an input.

For example, fix finitely many smooth slow metric coordinates on a
compact regular chart and take smooth, compactly supported slow test
wave functions. Suppose their kinetic operator is the second-order
Gram operator with bounded smooth coefficients there. On this
truncation the off-vacuum norm of an application of that kinetic
operator to \(\psi(q)\Omega(q)\) is \(O_\psi(m^{-1})\).
One can differentiate \(B^{-2}\) a second time using
\(\delta B^{-1}=-B^{-1}\delta A B^{-1}\); the two first perturbations
or the single second perturbation are bounded between the same
two \(B^{-1/2}\) factors as above. Schatten Hölder again bounds
each term by \(C(\operatorname{Tr}B^{-4})^{1/2}\).
The convergent arctangent power series then gives
\(\|\partial^\alpha\theta\|_{\rm HS}=O(m^{-1})\) for
\(1\le|\alpha|\le2\). Differentiating the fermionic rotation of the
bare vacuum creates a one-pair vector at first order; at second
order the two-pair and scalar terms are bounded by products of
these Hilbert–Schmidt norms. A real vacuum section has zero Berry
connection. This proves the estimate on the kinetic columns.
Together with the fast leakage bound it lets one compare brackets
by inner products: the difference between the matrix element of
the full two-generator commutator and the commutator of the
vacuum compressions consists of two products of off-vacuum columns
and tends to zero. The volume subtraction is diagonal in the fast
sector and does not affect this comparison.

This last statement controls compression on each *fixed* smooth
slow truncation. Such a truncation need not represent spatial
diffeomorphisms, and the estimate is not uniform as the number of
slow geometry modes increases. The effective Gram kinetic, choice
of lapse pulse at frozen geometry, matched coupling, and the
ordering of limits are inputs. Deriving them from one microscopic
vacuum with spatial locality and controlling the full joint quantum
constraint algebra are further requirements.
[Filled-projector difference, metric force and pulse checks](scripts/tensor_spectral_lapse_response.py)

### A finite-range lapse assignment with vanishing physical radius

There is also a spatial implementation of the same band-selection
test. Assume a fixed physical box with lattice spacing \(a\), a
uniformly finite hopping range for \(A\), \(0\le A\le L I\) with
\(L=O(a^{-2})\), and \(1\ll m\ll a^{-1}\). Use the balanced
Hamiltonian above. Its exact sign is
\(\Gamma=(B^2\sigma_z+2g\sigma_x)(B^4+4g^2)^{-1/2}\).
Choose a real degree-\(j\) polynomial \(p_j\) on \([0,L]\)
approximating \(z\mapsto((z+m^2)^4+4g^2)^{-1/2}\), set
\(G_j=(B^2\sigma_z+2g\sigma_x)p_j(A)\), and read the lapse by
\[
   K_j[N]=K[N]-\tfrac14[G_j,[G_j,K[N]]].
\]
Every term is a finite-range hopping operator, linear in the
applied lapse. Since \(G_j\) commutes with \(K\) exactly,
\(K_j[1]=K\) and the occupied expectation is exactly the same as
for \(K[N]\) for **every** \(j\). With \(\Gamma\) in place of \(G_j\)
the formula deletes precisely the two interband blocks. An operator
error \(\|G_j-\Gamma\|\le\epsilon\) gives interband error
\(O(\epsilon)\|K\|\|N\|\). On a box of fixed volume the
many-body vacuum column has the additional Hilbert–Schmidt factor
at most \(O(a^{-3/2})\). Thus taking, for example,
\(\epsilon=o(a^{11/2})\) suffices when \(\|K\|=O(a^{-4})\).

The required range can be controlled constructively. Use the
Chebyshev expansion on \([0,L]\). For \(m\ll\sqrt L\) a Bernstein
ellipse of log parameter \(c m/\sqrt L\), with fixed sufficiently
small \(c>0\), has \(\operatorname{Re}(z+m^2)>m^2/2\) throughout.
For large \(m\), \(g^2=96\pi b m^3\) makes the chosen analytic
inverse square root bounded there by \(C/m^4\). The geometric
Chebyshev tail bound, multiplied by \(\|B^2\sigma_z+2g\sigma_x\|\),
therefore reaches \(\epsilon=a^s\) for any prescribed \(s>0\)
at \(j=O_s((am)^{-1}\log(1/a))\). Its physical hopping radius
is \(O_s(\log(1/a)/m)\), tending to zero for polynomial relations
between \(a^{-1}\) and \(m\). On a \(56^3\) mesh the interband
vacuum norm for a nonconstant lapse, divided by its bare value,
is \(0.0694,\ 5.73\times10^{-5},\ 4.47\times10^{-9}\) at
degrees \(12,24,48\). The construction specifies a new way to
read local energy. It preserves the uniform microscopic Hamiltonian
and the static curvature coefficient.

For the flat-background two-lapse tests one can remove the spatial
and detector cutoffs on a single explicit sequence. For example use
\(a^{-1}=m^4\) in fixed units and the local scalar stiffness
\[
 A_a=v^{-1/2}\sum_{ij}D_i^\dagger(v q^{ij})D_j\,v^{-1/2},
 \qquad D_j(e^{ipx})=d_j(p)e^{ipx},\quad
 d_j(p)=(e^{iap_j}-1)/a .
\]
At the flat point \(\lambda(p)=\sum|d_j(p)|^2\asymp |p|^2\)
on the Brillouin zone. For \(r=p+k\) and a fixed Fourier metric
variation \(h\), its exact vertex is
\[
 -\overline{d_i(p)} h_{ij} d_j(r)
 +\operatorname{tr}h\left[\tfrac12\sum_i\overline{d_i(p)}d_i(r)
                              -\tfrac14(\lambda(p)+\lambda(r))\right].
\]
For fixed \(k\) this differs from the continuum half-density
vertex by at most \(C_{k,h}a(1+|p|)^3\). Also
\(|\lambda(p)-p^2|\le C a^2 |p|^4\) on the zone, with the same
estimate for \(r\) up to a fixed change of the constant. Multiply
by the differentiated resolvents
\(G_p G_r(G_p+G_r)\), \(G_p=(\lambda(p)+m^2)^{-1}\).
After multiplication by \(g^2\), the vertex error integrates to
\(O_{k,h}(m^3 a[1+\log(1/(am))])\). Denominator errors and the
omitted continuum tail are each \(O_{k,h}(m^3a)\), by the same
radial power count. These bounds apply per volume on the infinite
lattice; on fixed flat tori one may use the corresponding momentum
sums and the finite-volume massive continuum coefficients. All
three errors vanish on the stated sequence, without assuming that
the finite lattice preserves continuum coordinate invariance.
The finite-strength remainder is still \(O(m^{-3})\) by comparison
of the lattice eigenvalues with the flat continuum dispersion
on the zone. With \(s>11/2\) the finite-range normal operation
therefore passes the static and missed-force tests at fixed
wavelength with a vanishing physical radius. This gives explicit
scales for the flat tests. A growing quantum metric sector on
general backgrounds is a separate limit.
[Three-dimensional finite-range pulse check](scripts/tensor_spectral_lapse_response.py)

### How many independent slow metric modes the flat vacuum can follow

At the flat metric the ground-state quantum metric can be calculated for
every spatial wave vector. This determines the diagonal Born–Huang term
of the compressed metric kinetic energy for a growing set of modes.
Use the coordinate half-density identification above, fixed filling, one
balanced detector, \(g^2=96\pi b m^3\), and \(b>0\) fixed. Take a
Frobenius-orthonormal basis of symmetric metric perturbations consisting
of five traceless matrices and \(I/\sqrt3\). We report the contraction
with \(\|T\|_F^2-|\operatorname{tr}T|^2/2\). The Gram cometric below
multiplies this convention by four at the identity, in addition to its
overall kinetic coefficient and \(\hbar^2\). A real sine-cosine pair
counts as the two Fourier modes \(k,-k\). Integrals below use density
\(d^3k/(2\pi)^3\) per unit spatial volume.

For \(r=p+k\), put \(B_p=p^2+m^2\), \(\rho_p=(B_p^4+4g^2)^{1/2}\),
and \(\theta_p=\tfrac12\arctan(2g/B_p^2)\). The metric in a unit
Fourier tensor direction \(h\) is exactly
\[
 G_m(k;h)=\int\frac{d^3p}{(2\pi)^3}\,L_{pr}|h:T|^2,\qquad
 L_{pr}=\left[\frac{g(B_p+B_r)}
 {\rho_p\rho_r\cos(\theta_p-\theta_r)}\right]^2,\qquad
 T=tt^T+(k^2I-kk^T)/4,\quad t=p+k/2 .
\]
Indeed the real part of the Slater ground-line metric is
\(\tfrac12\|\delta P_-\|_{\rm HS}^2\) for a real perturbation. The
divided difference of the two-band projector contributes
\(\sqrt{L_{pr}}=\sin(\theta_p-\theta_r)/(r^2-p^2)\), continuously
extended across equal energies. The half-density Laplacian variation
gives \(-h:T\). The trace metric uses
\((\operatorname{tr}T)^2/3=(t^2+k^2/2)^2/3\), whereas the signed
contraction uses \(\big[(t^2)^2-(k\cdot t)^2\big]/2\).

With \(z=k^2/m^2\), the signed contraction and the positive unit-trace
metric are respectively \(b/m^2\) times
\[
 F(z)=\frac{288-52z-9z^2}{32(z+4)^2},\qquad
 C(z)=\frac{27z^4+532z^3+5232z^2+7616z+4608}{48(z+4)^4},
\]
up to a uniform additive \(O_b(m^{-5})\) inside the parentheses.
Here are details of the integration. Replacing \(\sqrt{L_{pr}}\) by
\(gG_pG_r(G_p+G_r)\), \(G_p=1/B_p\), costs relative \(O_b(m^{-5})\)
uniformly. On \(p^2\le r^2\), \(\|T\|\le C_0B_r\), so the absolute
contracted integrands are bounded by \(C_1g^2G_p^4\); interchange the
two ends on the remaining half. This controls the error even where \(F\)
crosses zero. Rescale by \(m\). Combining the three denominator products
in \(G_p^2G_r^2(G_p+G_r)^2\) with a Feynman parameter \(x\in[0,1]\)
gives the symmetric weight \(20u(1+u)\), \(u=x(1-x)\), and common
denominator \((l^2+1+uz)^6\), with \(t/m=l+(x-\tfrac12)k/m\).
The radial integrals with numerators \(1,l^2,l^4\) are respectively
\((7,3,3)_j(1+uz)^{j-9/2}/(1024\pi)\), \(j=0,1,2\). Angular averaging
and the substitution \(y=(2x-1)/\sqrt{1+uz}\) leave polynomial
integrals on \([-1,1]\), giving the two functions above.

At \(k=0\) each traceless direction gives \(3b/(20m^2)\) to leading
order, and the trace direction gives \(3b/(8m^2)\). The signed total is
\(9b/(16m^2)\). For a ball of independently quantized slow modes
\(|k|\le K\) with \(K/m\to0\), its diagonal term per volume is
\(3b K^3/(32\pi^2m^2)(1+o(1))\) in the given normalization. Thus
\(K=o(m^{2/3})\) is sharp for this unsubtracted term to vanish in the
soft regime. It extends the fixed-mode bound to a growing set. For
\(K/m=X\) held fixed, the leading signed integral is
\[
 \frac{bm}{2\pi^2}\left[
 -\frac{3X^3}{32}+\frac{5X}{8}
 -\frac{11X}{2X^2+8}+\frac32\arctan(X/2)\right].
\]
It crosses zero at \(X\simeq 2.62365167\). This cancellation depends on
the spherical cutoff. The sum of the five *positive* shear metrics is
\(b[F(z)+C(z)/2]/m^2\) at leading order, with
\(F+C/2=(5z^3+138z^2+376z+576)/(3(z+4)^4)>0\).

The hard end is purely conformal at leading order. For \(|k|/m\to\infty\)
and \(p/m\) bounded, \(T/r^2\to I/4\) and
\(L_{pr}r^4\to\sin^2\theta_p\) at fixed mass. The opposite end
contributes the same amount. In the large-mass scaling this gives
\(F(\infty)=-9/32\) and \(C(\infty)=9/16\). The result persists
on the full forward-difference Brillouin zone above when \(am\to0\)
and \(m\to\infty\). For \(\lambda_p\le\lambda_r\) the exact lattice
vertex is bounded by \(C_2(m^2+\lambda_r)\); also
\(\big|\sqrt{\lambda_r}-\sqrt{\lambda_k}\big|\le\sqrt{\lambda_p}\)
by the triangle inequality for differences of unit phases. Thus for
\(p=O(m)\) and \(\sqrt{\lambda_k}\gg m\) the vertex divided by
\(\lambda_r\) tends to \(-\operatorname{tr}h/4\), uniformly in the
hard direction. The same \(g^2(m^2+\lambda_p)^{-4}\) bound controls
the rescaled tail. For each fixed \(J\) the fraction of the zone
with \(\sqrt{\lambda_k}\le Jm\) is \(O_J((am)^3)\).
The full signed term per volume is therefore
\(-9b/(32a^3m^2)(1+o(1))\). In particular \(a^{-1}=m^4\) gives a
term of order \(-m^{10}\) when every lattice metric mode is retained.

These estimates concern a multiplication term in a specific compression
and a specified identification of fast states across metrics. The
negative contribution comes from the trace eigenvalue of the gravitational
cometric; the fast quantum metric is positive. A flat vacuum-energy
subtraction can remove a constant. Determining its response on varying
geometry, the effect of off-diagonal transitions, or a criterion for
the actual coupled dynamics requires additional information.
[Projector, mode integral and Brillouin-zone checks](scripts/tensor_spectral_lapse_mode_metric.py)

### Quantum ordering of the five-replica currents

For Weyl-ordered collective sources, the Gram Hamiltonian predicts
a specific quantum ordering on the regular cone. The pushforward of
Lebesgue measure \(dX\) has density \(v\,dq\). In fact \(X\mapsto AX\)
has Jacobian \(|\det A|^5\), whereas \(q\mapsto A q A^T\) on symmetric
three-tensors has Jacobian \(|\det A|^4\). Congruence transitivity
then forces precisely one power of \(v\).
The currents restricted to Gram wave functions are
\[
 K_{ij}=-i\hbar(D_{ij}+5\delta_{ij}/2),\qquad
 D_{ij}q_{mn}=\delta_{mj}q_{in}+\delta_{nj}q_{im}.
\]
In units removing the common contact constant, the ordered operator is
\(\sum_{ij}K_{ji}v^{-1}K_{ij}
 -\tfrac12(\sum_iK_{ii})v^{-1}(\sum_jK_{jj})\).
The natural metric density of its DeWitt principal cometric is
\(dq/v\). For example, the covariant metric is
\(v\{\operatorname{tr}[(q^{-1}dq)^2]-(\operatorname{tr}q^{-1}dq)^2\}/4\).
Its determinant absolute square root scales as \(v^{-1}\) in six
symmetric coordinates by the same congruence Jacobian.

Multiplication by \(v\) is unitary between these two metric measures.
It changes each current shift from \(5/2\) to \(3/2\), since
\(D_{ij}\log v=\delta_{ij}\). The transformed second-order operator
is real, formally symmetric and has the stated cometric. Its
difference from the corresponding Laplace–Beltrami operator is
therefore multiplication by a function. Evaluation on the constant
function, using \(D_{ij}v^{-1}=-\delta_{ij}/v\), gives
\[
 U H_{\rm Gram}U^{-1}=-\hbar^2\Delta_{\rm DW}
                         +\frac{9\hbar^2}{8v}.
\]
This identity is on smooth compactly supported functions away from
degenerate metrics. Boundary domains and alternative microscopic
orderings of the two observables are distinct physical choices.

### The full-mesh quantum bracket and a smooth-field domain test

Keep all six independent metric entries at every site of a finite spatial mesh. Use a compactly supported smooth test function in the regular Gram cone. Write the product measure as \(\rho(q)dq\), and normalize the kinetic symbol as \(G_N^{AB}\pi_A\pi_B/2\). The kinetic operator from the preceding ordering is
\[
 T_N=-\frac{\hbar^2}{2}\operatorname{div}_\rho(G_N d)+U_N .
\]
Here \(N\) weights independent site operators, including their local ordering potentials. For any smooth real measured multiplication energy \(V_N(q)\), including the finite scalar resolvent response, the exact quantum identity is
\[
 \frac{[T_N+V_N,T_M+V_M]}{i\hbar}
   =-i\hbar\left(X\cdot d+\tfrac12\operatorname{div}_\rho X\right),\qquad
 X=G_M dV_N-G_N dV_M .
\]
Indeed the site kinetic operators commute in this antisymmetrization, and the product rule gives both terms on the right. A unitary change of measure conjugates the half-density transport. When \(X\) is the intended spatial velocity this gives its half-density Lie derivative, including the derivative of a field-dependent shift. If a finite-mass or mesh defect changes \(X\), the commutator transports along that changed field. Applying both sides to coordinate observables alone misses the divergence term on wavefunctions.

On the undeformed regular replica space the finite-site right \(SO(5)\) generators preserve the kinetic and potential for field-independent rotations. An equivariant vector field projecting to the metric cone has divergence constant along a compact orbit. Integration by parts against invariant test functions identifies it with divergence in the pushforward measure \(v\,dq\). In particular an equivariant vertical contribution has zero divergence. For an arbitrary field-dependent vertical vector \(a^jG_j\), its symmetrized action on invariant wavefunctions contains \((\sum_j G_j a^j)/2\). This term has zero orbit average but can be nonzero pointwise. Projection to invariant states or an equivariant lift must be specified when using a field-dependent Gauss term.

There is a weak comparison that avoids tracing an increasing number of metric Hessians. The matrix element of the differential expression \(X\cdot d+\operatorname{div}_\rho X/2\) is
\[
 \frac12\int \rho\,X\cdot(\bar\chi\,d\psi-\psi\,d\bar\chi)\,dq .
\]
Use flat half-density coordinates for a split into measured coordinates and spectators. Multiply both test functions by an identical real spectator envelope normalized conditionally at each measured coordinate. Its derivatives cancel pointwise in this formula, even for correlated or squeezed widths. What remains is the conditional mean of the measured components of \(X\). Strong operator control would also require the outgoing spectator components. A numerical check used an eight-site three-dimensional mesh, all 48 independent metric coordinates, the scalar energy \(-\operatorname{Tr} N(A+1.4I)^{-2}\), and two independent lapses. Direct differentiation of the full kinetic/multiplication commutator agreed to \(2.8\times10^{-16}\). The half-divergence contributed \(4.42\times10^{-4}\) on the test wavefunction. This checks the structural identity at finite mesh, without replacing a finite-mass detector by its Einstein limit.

One explicit continuum-domain test uses the periodic transverse shape \(h(x)\) of \(q=\operatorname{diag}(e^{2u},e^h,e^{-h})\). For the spatial vector \(\xi=\sin x\,\partial_x\) its pullback variation is \(\delta h=\sin x\,h'\). This vector is realized at \(u=0\) by \(N=1,M=-\cos x\) and the metric shift law. We test the fixed spatial subgroup here. Its action on \(h\) stays within the sine sector. With \(K\) sine modes the orthogonal Galerkin matrix has \(A_{n+1,n}=n/2\), \(A_{n,n+1}=-(n+1)/2\). Take a Gaussian probability law for these coordinates with covariance \(C=\operatorname{diag}(c_n)\), and let \(\Omega_K\) be the square root of its density. For the generator in units of \(-i\hbar\), direct differentiation and the Gaussian fourth moment give
\[
 \|\mathcal L_A^{1/2}\Omega_K\|^2
 =\tfrac18\operatorname{tr}[(C^{-1/2}AC^{1/2}+C^{1/2}A^TC^{-1/2})^2]
 =\tfrac14\sum_{n=1}^{K-1}
 \left[\frac{n\sqrt{c_n/c_{n+1}}-(n+1)\sqrt{c_{n+1}/c_n}}{2}\right]^2.
\]
For \(c_n=n^{-2s}\) this grows as \(K(s-1/2)^2/4\) when \(s\ne1/2\). The covariance \(c_n=1/n\) cancels it identically on this odd sector. For \(c_n=e^{-2\sqrt n}\) the fields are almost surely smooth, but the norm squared grows as \(K^2/32\). The adjacent two-mode Gaussian excitations are mutually orthogonal; their individual coefficients are fixed once those two modes are retained. Bessel's inequality consequently excludes a Hilbert-space vector with this action on the smooth Gaussian vacuum in the fixed-coordinate product reference. The divergence is a quantum domain issue already for a spatial shift. It does not establish a central term or failure of all continuum representations.

A different reference gives a positive result on this same subgroup. Let \(\phi_t\) be the circle flow of \(\sin x\,\partial_x\), fixing zero. Choose \(q_{11}=(\phi_t')^2\) and expand \(h(x)=\sum_n z_n\sin(n\phi_t(x))\) with the same smooth Gaussian coefficient law. The moving basis uses normalized proper distance from zero. Pullback by \(\phi_s\) acts as \((t,z)\mapsto(t+s,z)\) by flow composition. In \(L^2(dt\,d\mathbb P(z))\) this is translation with generator \(-i\hbar\partial_t\) up to the orientation convention. Its norm on a compactly supported smooth longitudinal packet times a normalized transverse test is independent of the number of modes. This construction ties the reference to the metric and confines the longitudinal geometry to one orbit. Controlling all lapses and dynamical longitudinal configurations in one quantum domain is still required. [Full-mesh and growing-mode checks](scripts/tensor_gram_half_density_domain.py)

### A curvature susceptibility of the propagating scalar itself

The already propagating real scalar offers a separate measurement.
At a finite cutoff its true oscillator vacuum energy on a static
geometry is \(E_0(x,u)=\operatorname{Tr}(A+x+uF)^{1/2}/2\) in
units of its calibrated wave speed, where \(x=M^2>0\) and \(F\) is
a bounded spatial modulation of its squared mass. Differentiating
under a finite-dimensional trace does not require \(F\) to commute
with \(A\) and yields
\[
 \partial_x^2\partial_u E_0(x,0)
      =\tfrac3{16}\operatorname{Tr}[F(A+M^2)^{-5/2}].
\]
In three dimensions this quantity has an ultraviolet-finite
continuum limit. Its first two large-mass terms are
\[
 \frac{1}{32\pi^2}\left[
   \frac{1}{M^2}\int Fv + \frac{1}{6M^4}\int FvR
 \right]+O(M^{-6}).
\]
It probes local intrinsic curvature without adding the mobile and
immobile fermions. It is a response to mass changes, and converting
it into an autonomous energy needs a physical coupling.

A corresponding four-dimensional measurement is available on a
smooth positive Euclidean background when the scalar's derived
kinetic and gradient terms hold for a prescribed space- and
time-dependent metric and clock. Eliminating its canonical momentum
in the Gaussian functional integral gives the operator
\(L=-\Box_{\mathrm{diag}(N^2,q)}\). Mass-independent factors in the
measure drop out of the same mixed derivative. The derivative of
\(\operatorname{Tr}\log(L+x+uF)/2\) equals
\(\operatorname{Tr}[F(L+M^2)^{-3}]\). Its first two coefficients are
again \(1/(32\pi^2M^2)\) and \(1/(192\pi^2M^4)\), now multiplying
the four-volume and four-dimensional curvature with weight \(F\).
The temporal and spatial curvature coefficients in this observable
follow from the scalar spectrum and agree for a single common
four-metric. Deriving that metric's own Lorentzian time evolution and
constraint algebra from the unaugmented vacuum remains necessary.

### A relative scalar vacuum phase with the Einstein kinetic coefficient

Can the time and space coefficients be measured independently using the
same matter Hamiltonian? Use units in which its wave speed and \(\hbar\)
are one. Compare two coherent branches of four massive, minimally
coupled real scalars each. Assign their squared masses \(x_j=x+j d\)
with \(x,d>0\). The two branch multiplicities differ by
\(w=(1,-3,3,-1)\). Both branches can be prepared and read out at a
common reference Hamiltonian by returning their controlled masses
adiabatically. The following formulas refer to the vacuum phase on
the prescribed history, with identical preparation/readout phases
removed. This choice of masses and comparison is an additional
microscopic prescription.

Write \(W(t)=\sum_j w_j e^{-x_jt}=e^{-xt}(1-e^{-dt})^3\).
At each scalar oscillator the two incidence signs enter through the
interferometer. The factor \(O(t^3)\) gives an ultraviolet-convergent
relative determinant in four dimensions on a closed smooth Euclidean
metric. Eliminating the scalar momentum gives the minimally coupled
Laplacian; the mass-independent measure factors cancel. On a static
slice the corresponding energy is \(\sum_j w_j\operatorname{Tr}
\sqrt{-\Delta_q+x_j}/2\). The scalar heat kernel gives
\[
 E_{\rm rel}=e_0\int v-b\int vR^{(3)}+\cdots,\qquad
 e_0=-\frac1{32\pi^2}\int_0^\infty \frac{W(t)}{t^3}\,dt,\qquad
 b=\frac1{192\pi^2}\int_0^\infty \frac{W(t)}{t^2}\,dt>0 .
\]
Integration by parts gives \(192\pi^2 b=\sum_j w_j x_j\log(x_j/x)\).
In four dimensions the first two terms of the Euclidean effective
action have the same coefficients with \(R^{(4)}\). This is a
relative observable in the induced-gravity tradition.
[Sakharov's original proposal](https://www.mathnet.ru/eng/dan33444)

There is a real-time microscopic derivation of the time coefficient
that does not use the four-dimensional heat coefficient. For a
homogeneous \(q\) and fixed canonical variables, mode \(p\) has
Hamiltonian \((\pi^2/v+v\omega^2\chi^2)/2\),
\(\omega^2=q^{ij}p_i p_j+x_j\). At \(q=I,\ \dot q=h\), its Gaussian
width obeys \(2\partial_h\log(v\omega)=\operatorname{tr}h-
p^Thp/\omega^2\). The change of vacuum has squared amplitude
\((\partial_h\log(v\omega))^2/8\) in the two-quantum state. Dividing
by its excitation gap \(2\omega\) gives the coefficient in the
adiabatic Lagrangian. With \(\int_p=\int d^3p/(2\pi)^3\) it gives
\[
 I_{\rm rel}(h)=\frac1{64}\int_p\sum_j\frac{w_j}{\omega_j}
  \left(\operatorname{tr}h-\frac{p^Thp}{\omega_j^2}\right)^2
 =\frac b4\left(\operatorname{tr}(h^2)-(\operatorname{tr}h)^2\right).
\]
Indeed let \(J=\int_p\sum w_j/\omega_j=24b\). Integrating total
momentum derivatives after the mass sum gives
\(\int_p\sum w_j p_i p_k/\omega_j^3=\delta_{ik}J\) and
\(\int_p\sum w_j p_i p_k p_l p_s/\omega_j^5
=(\delta_{ik}\delta_{ls}+\delta_{il}\delta_{ks}+
\delta_{is}\delta_{kl})J/3\). The cubic mass difference makes
both boundary terms zero. Substitution yields the signed kinetic
form above. In lapse-one coordinates \(K_{ij}=\dot q_{ij}/2\),
so the gravitational kinetic and curvature terms in this readout
have exactly the same \(b\) in the scalar's clock units. The trace
response is negative even though each oscillator inertia is positive.

An additional mass comparison removes both the volume term and every
term from the integrated curvature-squared heat coefficient. Let
\(D W(t)=W(2t)\), implemented by doubling each squared mass. Apply
\(P(D)=-4+5D-D^2\) to the relative phase. The moments multiplying
the volume, Einstein and curvature-squared terms scale under \(D\)
by \(4,2,1\), respectively. Thus \(P(4)=P(1)=0,\ P(2)=2\);
the measured Einstein coefficient becomes \(2b\). This cancellation
is exact for these heat coefficients on any closed smooth
four-metric. It leaves a finite-mass remainder. For example, take
\(x=m^2\) and \(d^3/m^4=\alpha>0\) fixed as \(m\) grows. Rescaling
\(t=u/m^2\) gives \(b\to\alpha/(192\pi^2)\). The first surviving
higher-derivative heat term contains \(\int W(t)\,dt=O(m^{-4})\);
the asymptotic remainder after the Einstein term with its exact
finite-mass coefficient is \(O(m^{-4})\) on each fixed smooth
closed Euclidean background. Uniformity over singular backgrounds
would require additional estimates.

For \(x=d=1\), direct integration gives \(I_{\rm rel}/b=1/2\) on
\(h=\operatorname{diag}(1,-1,0)\) and \(-3/2\) on \(h=I\). Summing
the independent round-three-sphere oscillator spectrum after the
mass dilations gives a curvature coefficient \(0.99984298\) of
its limiting value at radius 6 and \(0.99999020\) at radius 12.
[Oscillator, sphere, dilation and force checks](scripts/tensor_scalar_relative_inertia.py)

**What force reaches a quantum geometry?** Denote the branch vacuum
phases on a geometry history by \(S_A[q]\) and \(S_B[q]\). At
unit visibility the off-diagonal flag readout on the same geometry
measures \(S_A[q]-S_B[q]\). For a block-controlled device with
flag populations \(p_A,p_B\), the influence on two histories of the
geometry after tracing the flag is instead
\[
 {\cal F}[q_+,q_-]=\sum_{s=A,B}p_s
       e^{i(S_s[q_+]-S_s[q_-])}.
\]
This expression is for branches returned to their initial states;
the first derivative on the diagonal also follows from the
finite-system identity for a controlled unitary. Its phase derivative
there is \(\sum p_s\,\delta S_s\). An arbitrary final unitary on the
discarded flag leaves the trace invariant. Consequently the passive
branch comparison by itself does not place the finite relative force
in the Hamiltonian of the geometry. The phase measurement and the
backreaction are distinguishable even at finite cutoff.

**A prepared reference that produces the force.** There is an explicit
alternative to tracing a flag. At finite lattice and occupation cutoff
place the two sets of modes in a tensor product and couple the geometry
to \(H_{\rm fast}(q)=H_A(q)\otimes 1-1\otimes H_B(q)^*\), where
the star here is entrywise conjugation in a fixed canonical basis.
Prepare the product of the ordinary \(A\) vacuum and the conjugate of
the ordinary \(B\) vacuum. This is an autonomous Hamiltonian coupling
when \(q\) is a coordinate of the slow system. For every pair of
geometry histories, time ordering and the Schrödinger equation give
\[
 U_{\rm fast}[q]=U_A[q]\otimes U_B[q]^*,\qquad
 {\cal F}_{\rm fast}[q_+,q_-]
   ={\cal F}_A[q_+,q_-]\overline{{\cal F}_B[q_+,q_-]} .
\]
Thus the forces subtract *after tracing both matter sectors*, whereas
their losses of visibility multiply. This holds for noncommuting
Hamiltonians at different times, and supplies an actual signed force
on the geometry in this prepared system. For example, at the flat
free reference the connected force of each scalar creates two quanta.
Its symmetrized noise spectrum at spatial momentum \(k\) has support
only at \(|\nu|\ge\sqrt{4x_j+|k|^2}\), by minimizing
\(\omega_p+\omega_{k-p}\). Inverting a sector reverses its transition
frequencies and preserves this threshold. At quadratic order the
force noises of the two independent sectors add and have no support
below the lowest pair threshold. This statement is local to the flat
reference and to linear response.

The conjugate of the \(B\) vacuum is at the **top** of the inverted
reference spectrum. At finite cutoff one can add a constant to bound
the energy below uniformly on compact charts of \(q\); this leaves
the reference state at the top. Removing its occupation cutoff makes
the inverted scalar energy unbounded below. Interactions with a
quantum geometry can also transfer energy between the sectors. An
invariant positive-energy sector in which the prepared reference
were a genuine ground would again obey the positive-inertia bound
above for instantaneous coordinate couplings. These facts delimit
the prepared-state construction as a solution to the force readout
problem and leave the physical-vacuum selection problem open.

**A resonant channel survives the heavy-mass scaling.** Couple one
ordinary slow harmonic geometry coordinate \(Y\), of inertia
\(M_g>0\) and frequency \(\Omega>0\), through \(q=\exp(\lambda Y h)\)
on a spatial torus of period \(2\pi\). For a real scalar normal mode,
the vacuum-to-two-quanta matrix element of the strain vertex is
\[
 g_j=\frac{\omega_j}{2\sqrt2}
     \left[\operatorname{tr}h-p_j^Thp_j/\omega_j^2\right].
\]
Select one ordinary and one inverted mode with the same frequency
\(\omega\). The initial state and the state with both pairs excited,
with the slow oscillator in its ground state in both, have equal
unperturbed energy. Exactly two intermediate states join them at
second order: one slow quantum together with either the ordinary or
the inverted pair. Their energies relative to the initial state are
\(\Omega+2\omega\) and \(\Omega-2\omega\). The quadratic contact
from expanding \(H_{\rm fast}(q)\) acts on only one scalar species
at a time, so its matrix element between these states is zero.
Using \(|Y_{10}|^2=1/(2M_g\Omega)\) gives the off-diagonal resonant
coefficient of \(\lambda^2\)
\[
 \frac{g_Ag_B}{2M_g\Omega}\!
 \left(\frac1{\Omega+2\omega}+\frac1{\Omega-2\omega}\right)
 =\frac{g_Ag_B}{M_g(\Omega^2-4\omega^2)} .
\]
The phases of the real oscillator excited states are set by positive
position matrix elements. The magnitude is independent of that choice.
For squared masses \(1,2\), momenta \((1,0,0),0\), \(h=I\),
\(M_g=1,\ \Omega=0.8\), a direct reduced-resolvent matrix calculation
gives \(-0.2547554348\).

The channel also exists for a traceless shear in exactly the limit
with finite Einstein coefficient. For integer \(n\ge2\) take
\(m=n^3,\ d=n^4\), so \(d^3/m^4=1\). Choose scalar squared masses
\(m^2,m^2+d\), allowed momenta \(p_A=(n^2,n^3,0)\),
\(p_B=(0,n^3,0)\), and \(h=\operatorname{diag}(-1,1,0)\).
Then \(\omega_A^2=\omega_B^2=2m^2+d\). The coefficient tends to
\(-1/(128M_g)\) as \(n\to\infty\) at fixed slow frequency. The
momentum cutoff here must resolve the selected modes. Other
independent species in the mass comparison cannot connect these
two specified states at this order. This is a nonvanishing
perturbative mixing element between degenerate states in the
prepared model. It establishes neither a decay rate at finite
coupling nor an obstruction to theories with different constraints.

One can test the prescription of transporting the fast vacuum exactly
as the slow coordinate moves. On an interval in \(Y\) at finite cutoff
choose a smooth unitary \(U(Y)\) taking fixed oscillator eigenvectors
to the instantaneous product eigenbasis. Define
\(A_Y=i(\partial_Y U)U^\dagger\) and replace the slow kinetic energy
by \((P_Y+A_Y)^2/(2M_g)\), with \(P_Y=-i\partial_Y\). On its natural
conjugated domain this kinetic energy is \(U P_Y^2 U^\dagger/(2M_g)\).
Hence in the fixed basis the full Hamiltonian is exactly
\[
 P_Y^2/(2M_g)+U^\dagger H_{\rm fast}(Y)U .
\]
Each fixed occupation sector is invariant, including the reference.
Its slow Hamiltonian contains the bare kinetic energy and the relative
static vacuum energy. The virtual pair transitions that supplied
\(I_{\rm rel}\) have disappeared. Exact transport of this kind resolves
the resonant mixing but simultaneously removes the measured Einstein
kinetic term as a dynamical response. This conclusion uses the
specified kinetic coupling; adding an independent metric kinetic
interaction changes the model.

There is also a spatial locality test for an interaction intended to
isolate this reference energy. Suppose an infinite lattice admits an
ordinary and an inverted excitation cluster with overlapping absolute
energy bands. Assume each cluster has normalized wave packets of
size \(L\) with energy errors tending to zero at one matched energy
\(\Delta>0\). Assume the joint generator approaches the sum of the
two cluster generators on widely separated packets. This last
hypothesis holds, for example, for a tensor sum of finite-range hopping
Hamiltonians plus a bounded interaction supported where the two
clusters are within a fixed distance. Put the packets at separation
much greater than \(L\) and send their centers to infinity. The
product states are normalized, converge weakly to zero and obey
\[
 \|(H-E_{\rm ref})\Psi_L\|
 \le \|(H_A-\Delta)\psi_{A,L}\|
   +\|(H_{\bar B}+\Delta)\psi_{\bar B,L}\|+o(1)\to0 ,
\]
where the cluster generators use their respective reference energies
as zeros. By Weyl's criterion \(E_{\rm ref}\) belongs to the essential
spectrum. Under these assumptions even an arbitrarily strong
finite-range interaction between the two clusters cannot open a
gap around the reference. This spectral statement alone gives no
transition rate. Confinement or a constraint excluding one of the
separated clusters would change its hypotheses.

The role of locality can be checked algebraically. Let
\(L_s=H_s-E_s\ge0\), \(P_A\) be the *global* ordinary vacuum
projector, and \(Q_A=1-P_A\). Add the positive interaction
\(2Q_A\otimes L_B^*\) to the conjugate-reference Hamiltonian.
Relative to \(E_A-E_B\), the resulting fast operator restricts to
\(-L_B^*\) on \(P_A\) and to \(L_A+L_B^*\) on \(Q_A\).
If each branch has a unique gapped ground, the product reference is
now an isolated eigenstate with gap at least the smaller branch
gap. Differentiating the reference creates excitations on only one
side at a time. Their energies and the signed adiabatic inertia
are exactly unchanged. This exhibits an isolated fast band retaining
the desired coefficient, with two explicit costs: the interaction
detects an excitation anywhere in the entire ordinary sector, and
the energy spectrum still extends below the chosen reference. It
does not supply a local microscopic ground-state theory.

### A passive scalar ground matching both physical shear speeds along one axis

The trace-sign obstruction leaves open whether a single Gaussian ground can
give the Einstein ratio on physical transverse-traceless waves. One local
spatial stencil and a positive transfer operator give such a ratio along
their symmetry axis. The transfer step is a microscopic parameter of the
Hamiltonian. It is selected by the matching test.

Use unit lattice spacing along \(z\), with equilateral triangular layers
of unit spacing in \(x,y\). Let \(u_r\) be the unit bond vectors at angles
\(0,\pi/3,2\pi/3\). For a plane traceless shear \(h(z)\) use positive
transverse bond weights \(e^{-2u_r^Thu_r}\). At homogeneous shear the
scalar stiffness is
\[
 A_h(p)=m^2+2(1-\cos p_z)+\frac43\sum_r
 e^{-2u_r^Th u_r}(1-\cos(p_\perp\cdot u_r)),\qquad m>0.
\]
The long-wave flat symbol is \(m^2+p^2+O(p^4)\); its first shear
variation along \(s\) is \(-p_\perp^T s p_\perp+O(p^4)\), by the
second and fourth angular moments of the three bonds. Thus the low-energy
TT vertex has the minimal scalar normalization. Sixfold rotations act
by twice their angle on the two normalized TT polarizations. Their
symmetric quadratic response is proportional to the identity in this
plane. This equality holds independently for the temporal and axial
spatial coefficients.

Set \(V_h=X^TA_hX/2\) and use the positive transfer and its actual
continuous-time generator
\[
 T_\delta(h)=e^{-\delta P^TP/4}\,e^{-\delta V_h}\,
             e^{-\delta P^TP/4},\qquad H_\delta(h)=-\log T_\delta(h)/\delta .
\]
At finite volume \(T_\delta\) is a positive contraction with a unique
Gaussian ground for \(H_\delta\). Diagonalizing \(A_h\) reduces the
transfer to individual oscillators. For stiffness \(\lambda=\omega^2\)
their frequencies and ground-state widths are
\[
 E_\delta=\frac2\delta\operatorname{arsinh}(\delta\omega/2),\qquad
 w_\delta=\frac{\omega}{\sqrt{1+\delta^2\omega^2/4}}.
\]
For example the classical Gaussian transfer matrix has equal diagonal
entries \(1+\delta^2\omega^2/2\) and off-diagonal entries
\(\delta(1+\delta^2\omega^2/4)\), \(\delta\omega^2\), giving both
formulas. The transfer uses local quadratic factors. The coefficients
of its logarithm are functions of \(A_h\) and generally extend beyond
nearest neighbors. The one-particle dispersion has
\[
 E_\delta(p)^2=E_\delta(0)^2+c_{\rm sc}^2p^2+O(p^4),\qquad
 c_{\rm sc}^2=\frac{\operatorname{arsinh}(\delta m/2)}
 {(\delta m/2)\sqrt{1+\delta^2m^2/4}}.
\]

Write \(W(p_\perp)=\partial_s A_h(p)|_0\), \(f(\lambda)=
\operatorname{arsinh}(\delta\sqrt\lambda/2)/\delta=E_\delta/2\),
and use normalized Brillouin averages per primitive cell. The true
vacuum gives coefficients \(I_\delta,S_\delta\) of \(\dot s^2\) and
\((\partial_zs)^2\) in the Euclidean low-frequency expansion:
\[
 I_\delta=\left\langle\frac{W^2}
 {64\omega^4(1+\delta^2\omega^2/4)^2E_\delta}\right\rangle,\qquad
 S_\delta=\frac1{12}\left\langle W^2\cos(p_z) f'''(\lambda)\right\rangle .
\]
For \(I_\delta\), the normalized width derivative has squared overlap
\((\partial_s\log w_\delta)^2/8\) with the two-quanta state; its gap
is \(2E_\delta\). For \(S_\delta\), differentiate the actual static
ground energy \(\operatorname{Tr} f(A_h)\). Its momentum-dependent
quadratic coefficient is half the average of \(W^2\) times the divided
difference of \(f'\) at \(p_z\pm k/2\). Expanding through \(k^2\) and
integrating by parts on the periodic zone gives the displayed
\(S_\delta\). The quadratic contact from the bond weights is local in
\(z\) and independent of \(k\).

There is a strict comparison at both ends of \(0\le\delta\le1\).
At \(\delta=0\) the spatial integrand is the temporal integrand
multiplied by \(\cos p_z\), so \(S_0<I_0\) and \(c_{\rm sc}=1\).
At \(\delta=1\) the Euclidean scalar path integral on the transfer
slices is invariant under exchange of \(z\) and the time-slice index,
also for the two shear insertions. This gives \(S_1=I_{\rm sample}\),
where \(I_{\rm sample}\) is measured by varying the rate on *discrete*
time slices. To compare it to the real-time adiabatic response,
let \(r=e^{-\delta\Delta}\) at a ground-to-excited energy gap \(\Delta\).
Differentiating \(e^{-\delta H}\) gives
\(T'_{n0}/T_{00}=-(1-r)H'_{n0}/\Delta\). Separated slices at distance
\(j\ge1\) contribute \(r^{j-1}|T'_{n0}/T_{00}|^2\) to the connected
response. Summing \(j^2r^{j-1}\) gives
\[
 I_{\rm sample}=\sum_{n>0}\frac{|H'_{n0}|^2}{\Delta_n^3}
 \frac{\delta\Delta_n}{2}\coth(\delta\Delta_n/2)> I_\delta .
\]
The same-slice term drops out of this frequency difference.
In particular \(S_1/I_1>1\ge c_{\rm sc}^2\). Continuity through
the gapped interval proves the existence of an intermediate
\(\delta_*\) at which \(S_{\delta_*}=c_{\rm sc}^2 I_{\delta_*}\)
for both TT polarizations. A common normalization of their coupling
multiplies their spatial and temporal coefficients together.

For \(m=0.4\) the crossing is \(\delta_*=0.66419947\) on both
\(40^3\) and \(64^3\) grids. The per-cell coefficients are
\(I=0.000258693,\ S=0.000255692\), with \(S/I=c_{\rm sc}^2=0.9883993\).
The corresponding endpoint values of \(S/I\) are \(0.4410118\) and
\(1.8179601\). At the same matching point the homogeneous shear energy
has positive Hessian \(\langle f''W^2+f'\partial_s^2 A\rangle
=0.28081098\) per cell. A dynamical shear with that restoring term
would be massive. Propagation in other directions and the
gravitational constraints also remain to be established. The covariant relative determinant above fixes its
Einstein ratio by symmetry; in this single-ground-state construction
the ratio depends on the microscopic transfer.
[Positive-transfer, oscillator and TT stiffness checks](scripts/tensor_passive_scalar_tt.py)

### Induced curvature with ordinary scalar, spinor and vector ground states

There is a way to remove every inverted reference excitation from the
static curvature experiment. Use positive-energy relativistic matter
coupled to the same metric. A filled negative-frequency Dirac band
has positive excitation energies for both particles and holes.
Consider the following specialization of the induced-gravity vector
models of Frolov and Fursaev. It assumes minimal covariant matter
couplings on a smooth spin spacetime and specifies the fields and their
masses. It can be compared with the actual oscillator response in a
fixed microscopic basis. [Frolov and Fursaev, section 2](https://arxiv.org/abs/hep-th/9806078)

Let \(A\) consist of four real scalars and one four-component Dirac
field. Let \(B\) consist of four massive Proca fields and three Dirac
fields. Use one \(A\) at squared mass \(X-d\), two \(B\)'s at \(X\),
and one \(A\) at \(X+d\), with \(0<d<X\). On any constant flat
metric the bosonic and fermionic zero-point energies cancel at each
mass and each common spatial momentum, including finite volume with
matched boundary conditions. A uniform flat shear therefore has zero
restoring energy in this matter sector. The split configuration and
the degenerate configuration \(d=0\) are alternative parameter values
of a stable free system.

In the four-dimensional Euclidean determinant use half the scalar
trace log, minus half the squared Dirac trace log, and half the
one-form trace log minus half the scalar trace log for Proca. The
latter subtraction accounts for the Proca constraint. In units
of one real scalar's volume and Ricci heat coefficients the pairs of
weights for these three fields are \((1,1),(-4,2),(3,-3)\).
Indeed the Dirac square contains \(R/4\), the Hodge one-form
Laplacian contains the Ricci endomorphism, and the scalar Laplacian
is minimal. Consequently the volume coefficient vanishes and the
Ricci weights are \(+6,-12,+6\) at the three masses. With
\(w(t)=e^{-(X-d)t}(1-e^{-dt})^2\) the Einstein coefficient is
\[
 b=\frac1{32\pi^2}\int_0^\infty w(t)\,\frac{dt}{t^2}
  =\frac{(X-d)\log((X-d)/X)+(X+d)\log((X+d)/X)}{32\pi^2}>0 .
\]
The matter action at two derivatives is \(-b\int\sqrt g R\) in
Euclidean signature. Here the cosmological term cancels exactly in
the one-loop volume coefficient. This is not a calculation of the
observed cosmological constant. At \(X=m^2,\ d=\sigma m\) and fixed
\(\sigma>0\), \(b\to\sigma^2/(32\pi^2)\). All constituent gaps grow.

The *absolute* determinant retains curvature-squared divergences.
For example, in the coefficient convention for the heat trace before
multiplication by \(-1/[2(4\pi)^2]\), the \(t^2\) coefficient at
zero proper time contains
\[
 \tfrac43 C_{\mu\nu\rho\sigma}^2-\tfrac53 E_4+\tfrac29 R^2
\]
up to a total derivative. The eight scalar contributions cancel the
eight scalar subtractions in Proca, leaving eight times the one-form
minus spinor coefficient. The difference per pair is
\(\operatorname{Ric}^2/2-R^2/8-\operatorname{Riem}^2/24\), using the
curvature of vector and spin parallel transport. In the change from
\(d=0\) to \(d>0\) the full heat trace of \(A\) carries the factor
\(w(t)=O(t^2)\); moreover \(A\)'s volume coefficient vanishes.
The change in the determinant is ultraviolet finite on smooth closed
four-geometries. Its first curvature-squared coefficient is
\(O(\sigma^2/m^2)\) in the stated limit.

**Canonical time response in the physical ground.** In a homogeneous
metric take \(q=\exp(yh)\) at \(y=0\); \(h\) is any real symmetric
matrix. Write \(\omega^2=|p|^2+x\), \(s=\operatorname{tr}h\),
\(a=p^Thp/\omega^2\), \(l=|hp|^2/\omega^2\), \(u=\operatorname{tr}h^2\).
For each species the adiabatic ground inertia per spatial mode,
multiplied by \(16\omega\), is
\[
 I_S:\ (s-a)^2/4,\qquad I_D:\ l-a^2,\qquad
 I_V:\ u-2l+a^2-(s-a)^2/4 .
\]
For the scalar use oscillator precision \(v\omega\). For the Dirac
field in canonical half-density variables the interband strain
vertex is \(-\boldsymbol\alpha\cdot hp/2\), with gap \(2\omega\).
For Proca eliminate its temporal component. The canonical momentum
matrix is \(U=(q+pp^T/x)/v\) and its product with the potential
matrix equals \(\omega(q)^2 I\). The three-oscillator ground
precision is \(Z=\omega(q)U^{-1}\), where
\(\omega(q)^2=p^Tq^{-1}p+x\). Its inertia is
\(\operatorname{tr}[(Z^{-1}\partial_y Z)^2]/(16\omega)\). The
longitudinal polarization is included. All three inertias are
nonnegative; their signs here do not come from statistical
determinant weights.

For a unit traceless \(h\) and spherical momentum cutoff \(\Lambda\),
angular integration and one integration by parts give an exact
division into a bulk term and a surface term. With
\(\int_p=\int d^3p/(2\pi)^3\), \(\omega_j^2=p^2+X+jd\), and
\(\Delta_d^2 f=f_{-1}-2f_0+f_1\),
\[
 I_{\Lambda}=
 \frac1{16}\int_{|p|\le\Lambda}\!\Delta_d^2(\omega^{-1})\,\frac{d^3p}{(2\pi)^3}
 +\frac{\Lambda^3}{96\pi^2}
    [-\omega_{-1}^{-1}+10\omega_0^{-1}-\omega_1^{-1}]_{|p|=\Lambda}.
\]
In fact \(16\omega I_A=s^2-2sa+l\) and
\(16\omega I_B=4u-5l-s^2+2sa\). For the angular average use
\(\operatorname{div}_p(p/\omega)=3/\omega-p^2/\omega^3\).
The bulk term tends to \(b/4\). The surface term grows as
\(\Lambda^2/(12\pi^2)\). A fixed microscopic mode cutoff therefore
requires a matching condition for the absolute time coefficient,
even for a physical traceless shear.

The mass change is different. The \(B\)'s stay at the same mass,
and the change of the surface term tends to zero. With an arbitrary
\(h\), convergence of the mass difference allows
\(\int_p\Delta_d^2(p_ip_j/\omega^3)=
\delta_{ij}\int_p\Delta_d^2(1/\omega)\). This proves directly from
the instantaneous *stable* Hamiltonians that
\[
  I(d;h)-I(0;h)\ \longrightarrow\
       \frac b4\,[\operatorname{tr}(h^2)-(\operatorname{tr}h)^2].
\]
The limit is taken on the difference at common cutoff. Transforming
momenta to an orthonormal frame extends the identity to any fixed
homogeneous positive metric with the proper volume factor. The
absolute cutoff-dependent shift is present even when \(d=0\)
and the covariant Einstein coefficient vanishes. If the splitting
is controlled by a physical slow field, its variation measures this
finite change in the *same* device. At constant flat metric the
ground energy remains independent of that field, leaving the
uniform splitting unselected by this free matter vacuum.

The force on a dynamical splitting coordinate is measurable in a
single ground state. To leading spatial derivative order it is
\(-\partial_d E=b'(d)\int vR\), with
\(b'(d)=\log[(X+d)/(X-d)]/(32\pi^2)\). At \(r=20,\ X=2,\ d=1\)
the full round-sphere spectrum below gives \(1.00048805\) times
this prediction. For a spacetime-dependent splitting, the additional
coordinate acquires its own kinetic energy. On flat Euclidean space
write the two endpoint masses as \(M_+=\sqrt{2X}\cos\theta\),
\(M_-=\sqrt{2X}\sin\theta\), \(d=X\cos(2\theta)\). The four scalar
determinants at an endpoint cancel the spin-independent part of
the Dirac determinant even when its mass is a function. Its
remaining vertex in the Dirac square is
\(-\gamma^\mu\partial_\mu M\). The quadratic trace-log term is
\[
  \sum_{\pm}(\partial M_\pm)^2
     \int\frac{d^4p}{(2\pi)^4}(p^2+M_\pm^2)^{-2}
\]
at two derivatives. The integral is positive and logarithmically
divergent. Its divergent coefficient in the angular coordinate is
\(2X(\partial\theta)^2/(16\pi^2)\) times the logarithm of the
squared cutoff in fixed mass units. Allowing this coordinate to move
therefore yields a scalar–metric coupling with a real curvature force
and a separate kinetic normalization.

**A nonlinear ground-energy test.** The actual physical ultrastatic
energies are \(T_0/2,-T_{\rm spin},T_1/2\) for the three species,
where \(T\) denotes the spatial trace of the square-root dispersion.
Here \(T_1\) uses the three-dimensional one-form Laplacian and
\(T_{\rm spin}\) the two-component spatial Dirac square. On a round
three-sphere a radius difference eliminates the local \(1/r\) term:
\(-[2rE(2r)-rE(r)]/(36\pi^2 r^2)\) approaches \(b\). A sum over
the scalar, vector and spinor heat spectra at \(X=2,\ d=1\) gives
\(0.99998011\,b\) at \(r=20\) with common proper-time lower cutoff
\(10^{-5}\).

For a test of the cubic, keep the three-volume fixed and use the
left-invariant sphere with principal radii
\((r e^s,r e^s,r e^{-2s})=(a,a,c)\). Its scalar curvature is
\((8e^{-2s}-2e^{-8s})/r^2\), with cubic coefficient \(160/r^2\).
The reference shear is transverse and traceless on the round
sphere. The mass change of the *actual* vacuum energy is
\(\Delta_d^2(2T_0-T_{\rm spin})\) since the middle masses are
unchanged. It can be evaluated without feeding curvature to the
mode sum. In spin \(j\) use
\[
 -\Delta_0=4[(J_1^2+J_2^2)/a^2+J_3^2/c^2],\qquad
 D_3=2(\sigma_1J_1+\sigma_2J_2)/a+2\sigma_3J_3/c+
           (2a^2+c^2)/(2a^2c)
\]
with orbital multiplicity \(2j+1\). This gives the ordinary Berger
spectrum. Taking the odd part in \(s\) and extrapolating from
\(s=0.05,0.025\) gives cubic coefficients \(0.98685,\ 0.99630,\
0.99868\) times \(-320\pi^2rb\) at \(r=12,24,48\) with the indicated
spectral truncation in the script. Thus an interaction odd in shear
is visible in positive-energy matter ground states. This is a
three-geometry response and does not establish a propagating
four-dimensional graviton.
[Berger sphere Dirac spectrum](https://www.math.uni-potsdam.de/professuren/geometrie/publikationen/ansicht/metrics-with-harmonic-spinors)
· [Physical band, surface term, round sphere and cubic checks](scripts/tensor_unitary_matter_induction.py)

### The full shear spectral response and a conserved-source test

The mass change also gives a finite calculation at arbitrary external
frequency. For a Frobenius-unit traceless shear in the rest frame,
the \(A\)-multiplet transition strengths per loop momentum, summed
over the intermediate states, equal \(|hp|^2/2\). This follows by
multiplying the inertia above by the cube of the pair energy gap
\(2\omega\). Integrating with \(\delta(\nu-2\omega)\) gives the
positive-frequency spectral density
\[
 \rho_2(\nu;x)=\frac{\nu(\nu^2-4x)_+^{3/2}}{384\pi^2}.
\]
For the splitting experiment the exact change is
\(\delta\rho_2=\Delta_d^2\rho_2\). It is nonnegative at every
frequency by convexity in \(x\). It is strictly positive above
the first threshold and tends to \(d^2/(32\pi^2)\) in the ultraviolet.
For a fixed homogeneous shear the Hamiltonian contact contributes
only to the static response, which vanishes for constant flat metrics.
The quadratic derivative kernel of the mass change, in the inertia
normalization above, is therefore \(zF_2(z)\), with
\[
 F_2(z)=\int_{s_0}^\infty \frac{d\mu(s)}{s+z},\qquad
 d\mu(s)=\frac{\delta\rho_2(\sqrt{s})}{2s}\,ds,\qquad
 s_0=4(X-d),\quad F_2(0)=b/4 .
\]
This follows by subtracting the zero-frequency susceptibility of
each pair before taking the mass difference. In the rest-frame
calculation \(z=\nu_E^2\). In the Lorentz-covariant relative
determinant the same spin-two form factor applies at Euclidean
four-momentum squared \(z\). Positivity gives the uniform bound
\(0\le 1-F_2(z)/F_2(0)\le z/(z+s_0)\) for \(z\ge0\).

This entire response admits a stable linear dynamical realization.
At any finite positive quadrature \((s_i,w_i)\) for \(d\mu\),
take local fields \(u_i\) and an auxiliary collective amplitude \(h\)
with Euclidean quadratic form proportional to
\[
    \sum_i w_i\left[(\partial u_i)^2/s_i+(u_i-h)^2\right] .
\]
Using a common wave speed is an input in this realization. Eliminating
\(u_i\) gives \(zF_{2,n}(z)\) for \(h\). Eliminating \(h\) instead
gives the positive stiffness \(\operatorname{diag}(w)-ww^T/\sum w\)
and kinetic matrix \(\operatorname{diag}(w_i/s_i)>0\). Their common
displacement has exactly zero stiffness and finite inertia \(F_{2,n}(0)\).
The remaining masses squared are at least \(s_0\) by rank-one
interlacing in kinetic-normalized coordinates. The inverse kernel for
\(h\) has a massless pole of residue \(1/F_{2,n}(0)\), a contact
\(1/\sum w_i\), and nonnegative residues on the massive poles. The
continuum version follows from positive quadratures converging in
the displayed integrals; \(1/\sum w_i\) tends to zero. The numerical
quadrature reproduces \(F_2(0)\) within \(1.3\times10^{-8}\) in
relative units. This realizes the linear response per shear
polarization. It does not explain why a microscopic displacement
would transform as helicity two or have the required nonlinear
matter coupling.

One cannot get this shear spectrum merely by choosing independent
real gains on the original species' minimal shear ports. In the
product vacuum their connected spectral densities add with the
*squares* of those gains. Each nonzero minimal shear port has a
strictly positive leading \(\nu^4\) density, as follows from the
canonical vertices above. The finite ultraviolet limit of
\(\delta\rho_2\) therefore distinguishes a new oscillator realization
from a relabeling of the original stress.

There is an independent obstruction to extending this construction
to *every* metric component by inverting the relative determinant.
Take the conserved source which in a timelike rest frame has
\(J^{0\mu}=0,\ J^{ij}=\delta^{ij}/\sqrt3\). This source isolates
the spin-zero projector. The same mode sum gives
\[
 \rho_0(\nu;x)=\frac{\nu(\nu^2+5x)\sqrt{(\nu^2-4x)_+}}{96\pi^2}.
\]
It is a positive spectral function for each physical mass. Its
**change** is positive just above the first threshold and strictly
negative for all \(\nu^2>4(X+d)\): the second \(x\)-derivative of
\((\nu^2+5x)\sqrt{\nu^2-4x}\) is
\((60x-24\nu^2)/(\nu^2-4x)^{3/2}<0\) there. It tends after the
mass difference and normalization to \(-d^2/(4\pi^2)\) at large
\(\nu\). Using the same dispersion integral yields \(F_0(0)=-b/2\)
as required by the Einstein kinetic form.

If the inverse \(1/[zF_0(z)]\) were used as an exact exchange
propagator, its cut density would be
\(\mu'_0(s)/(s|F_0(-s+i0)|^2)\) at regular points, with
\(\mu'_0(s)=\delta\rho_0(\sqrt{s})/(2s)\). This follows directly
from the imaginary part of the inverse. It would give negative
continuum weight for a *conserved* source at massive timelike
momenta. Longitudinal gauge terms vanish on this source, and real
local quadratic counterterms do not change the absorptive sign.
Consequently the isolated mass-change functional cannot be used as
the exact ultraviolet inverse propagator of a positive metric
exchange in all channels. The underlying unitary constituent
theories have positive spectra. The problematic threshold can be
moved out of a fixed low-energy interval by taking \(m\to\infty\).
[Shear and trace dispersion, massless residue and finite oscillator checks](scripts/tensor_unitary_matter_induction.py)

### Positive exchange for every conserved source in a six-mass comparison

The negative trace cut found above is specific to the minimal
constituents. A comparison of stable massive fields with fixed
nonminimal scalar couplings can have positive cuts in both channels,
the Einstein massless-pole numerator, and a finite Newton coefficient
as all massive thresholds tend to infinity. The following construction
concerns the quadratic inverse of the *difference* between two vacuum
functionals. The prescription for making that difference a microscopic
metric action is a separate dynamical issue.

Use a scalar operator \(-\Box+x+\xi R\) and write
\(\eta=3/2-6\xi\). At each squared mass \(x_i\) let \(w_i\) be the
signed change in the number of multiplets with four scalars and one
Dirac field. Define \(H_i,C_i\) to be the changes in the sums of
\(\eta,\eta^2\) over scalars at that mass, divided by four, and
\(D_i=w_i/4-H_i\). The comparison with the two \(B\) multiplets
above has \(w=(1,-2,1,0,0,0)\); those \(B\)'s stay at the same
mass in both settings. For a timelike invariant \(s=\nu^2\) set
\(v_i=(1-4x_i/s)_+^{1/2}\). The spectral changes are
\[
 \delta\rho_2=\frac{s^2}{384\pi^2}\sum_i w_i v_i^3,\qquad
 \delta\rho_0=\frac{s^2}{96\pi^2}\sum_i(C_i v_i+D_i v_i^3).
\]
For example the scalar trace amplitude contains
\(\eta-v_i^2/2\). Its square times the phase space \(v_i\)
contributes terms of degrees one, three and five. The Dirac trace
removes the residual degree-five term for each four-scalar multiplet.
The traceless shear vertex is independent of the improvement.
[Improved scalar vertex and independent convexity construction](INDUCED_TENSOR_DYNAMICS.md)

Here is an explicit choice, with masses in a common unit.

| \(x_i\) | 1 | 2 | 3 | 4 | 5 | 6 |
|---|---:|---:|---:|---:|---:|---:|
| \(w_i\) | 1 | −2 | 1 | 0 | 0 | 0 |
| \(C_i\) | 9 | −3 | −12 | −1 | 5 | 2 |
| \(D_i\) | −16 | 29 | 9 | −22 | −19 | 19 |

Each row has vanishing zeroth and first mass moments. The tensor
cut is nonnegative by convexity. The supplied checker gives an
exact rational certificate of the trace sign. Put \(t=4/s\).
On \(1/2\le t\le1\) the trace shape equals
\(\sqrt{1-t}\,[9-16(1-t)]\). On \(0\le t\le1/12\) divide out \(t^2\)
using consecutive second differences. For the neighboring square
roots \(a,b,c\) of three equally spaced open thresholds, the two
normalized differences are
\[
 -\frac2{(a+c)(a+b)(b+c)},\qquad
 \frac2{a+c}\left(1-\frac{b^2}{(a+b)(b+c)}\right).
\]
The coefficients of these differences are \((9,15,9,2)\) for the
roots and \((-16,-3,19,19)\) for their cubes. On the remaining
interval use the original sums. Integer square-root enclosures
and rational arithmetic give a strictly positive lower bound on
each of 447 closed panels; the first-threshold endpoint is zero.
The proof covers all \(s>4\), including the threshold cusps and
the ultraviolet tail.

To realize the table retain the mass changes of the minimally
coupled multiplets above. At each mass \(i<6\) let \(h_i,c_i\)
be the remaining required changes of \(H_i,C_i\) after subtracting
\(3w_i/2,9w_i/4\). Introduce two four-scalar multiplets, each with
one Dirac partner. Their scalar improvements are fixed by
\[
 \eta_{P_i}=(c_i/h_i+h_i)/2,\qquad
 \eta_{Q_i}=(c_i/h_i-h_i)/2.
\]
Exchange their squared masses \(i\) and 6 between the two settings.
Then the changes at \(i\) are \(h_i,c_i\), and the changes at 6 are
their negatives. The anchor receives exactly the required total.
All fields have positive masses and the same curvature coupling in
both settings. The Hamiltonians at a constant flat metric have a
passive vacuum. On curved backgrounds each scalar fluctuation
operator must remain positive.

For a row \(a\) write \(L[a]=\sum_i a_i x_i\log x_i/(32\pi^2)\).
The Einstein coefficient is \(b=2L[H]/3\), while \(b_m=L[w]\)
is the coefficient inferred from the minimally coupled tensor cut.
The trace inverse kernel uses the moment \(M_0=L[C/3+D]\).
These follow from the first heat coefficient and the integrals of
the two threshold powers, respectively. Their values include
\(b/b_m=1.1411663190\) and \(M_0=0.0107531174\).
The tensor contact \(c_2=(b-b_m)/4\) is positive; the checker
certifies its sign by comparing integer products after exponentiating
the finite sum of logarithms. It arises from scalar curvature
couplings with nonzero vacuum fluctuations. No independent pure
Einstein term was used in this comparison.

**Both conserved-source channels.** Write
\(d\mu_j(s)=\delta\rho_j(\sqrt{s})\,ds/(2s)\), where the densities
are evaluated at frequency \(\sqrt s\). Define \(B=b/2>0\). The
quadratic exchange functions are
\[
 G_2(z)=\frac1{z[c_2+\int d\mu_2(s)/(s+z)]},\qquad
 G_0(z)=-\frac1{z[B+zU(z)]},\qquad
 U(z)=\int\frac{d\mu_0(s)}{s(s+z)} .
\]
The local terms here are fixed at \(z=0\) by the Ricci coefficient.
Polynomial terms of higher degree are absent in this ultraviolet-finite
mass and coupling comparison; an independently added curvature-squared
counterterm would change the conclusion. In particular there is no
spacelike pole. The massless tensor residue is \(4/b\), and the trace
residue is \(-2/b\). They combine on conserved tensors into
\((4/b)[J_{\mu\nu}J'^{\mu\nu}-JJ'/2]/z\).
In a null frame with propagation along the third axis, conservation
reduces its diagonal residue divided by \(4/b\) to
\(\tfrac12|J_{11}-J_{22}|^2+2|J_{12}|^2\). Thus both physical
polarizations have positive norm on this pole.

The massive part of each channel is a positive spectral exchange.
For the tensor, the oscillator construction above now includes
a positive bare kinetic term \(c_2\). For the trace subtract the
massless contribution explicitly:
\[
 G_0(z)+\frac1{Bz}=\frac{U(z)}{B[B+zU(z)]}.
\]
For a positive quadrature \(U=v^T(S+zI)^{-1}v\), with \(S>0\)
diagonal, the right side equals
\(B^{-2}v^T[S+z(I+vv^T/B)]^{-1}v\). Both matrices are positive.
This gives positive residues for continuum and bound-state
contributions in the limit; the continuum follows by positive
quadrature convergence (or the spectral theorem for this rank-one
change of kinetic metric). The scalar bound-state mass squared
in the sample quadrature is \(0.76859\), below the first two-particle
threshold at 4. Thus positivity of the cuts and the local coefficients
has been tested together.

**A heavy limit with bounded curvature couplings.** A variant makes
the interacting-matter thresholds heavy while keeping the massless
residue fixed. Use units with one fixed mass scale and let
\(\lambda\ge1\) multiply the six squared masses in the table.
First use only spectator swaps: set \(w=0,\ H=-D\) and scale
all entries of \(H,C,D\) by \(1/\lambda\). For the swap at
\(i<6\), before scaling put \(h=-D_i,\ c=C_i\) and use
\(\eta_{P,Q}=c/(2h)\pm h/(2\lambda)\). The two couplings of each
pair approach one another as the masses grow, and remain bounded.
This choice gives exactly the positive trace shape already
certified, times the appropriate scaled weight. Its tensor cut
vanishes. Its Ricci coefficient \(b_s=-2L[D]/3=0.0016145060\)
is independent of \(\lambda\), since \(\sum x_iD_i=0\).

Next add an \(A\)-multiplet comparison centered at \(2\lambda\)
with squared-mass splitting \(d=\sqrt{\lambda}/2\). Give its four
scalars \(\eta=0\), i.e. \(\xi=1/4\). This contributes a positive
tensor cut and the *same* positive trace cut, no Ricci coefficient,
and a minimally coupled tensor moment \(b_m/4\). Now
\[
 0<b_m\le\frac{d^2}{32\pi^2(2\lambda-d)}
             \le\frac1{192\pi^2}<b_s .
\]
This follows from the second difference of \(x\log x\) and its
second derivative \(1/x\). Therefore \(c_2=(b_s-b_m)/4>0\)
throughout the limit. Both positive cut moments are bounded
uniformly and the first threshold is \(s_0=4\lambda\).
The inverse form factors differ from their Einstein values by at
most \(zM_j/(z+s_0)\) for Euclidean \(z\ge0\),
\(M_j=\int d\mu_j(s)/s\). The massive trace spectrum starts no
lower than \(s_0 B/(B+M_0)\), by the positive kinetic pencil,
and hence also moves to infinity. For every bounded momentum
window the massless Einstein exchange survives with finite residue
and the massive corrections vanish.

This convergence also gives a real-space experiment with traceful
matter. Take the conserved, separated dust and tangential light
planes of section 209 of the packet calculations. Let \(Z=4/b_s\)
and \(Y_2(r),Y_0(r)\) be the massive spectral weights of the two
exchange functions integrated against \(e^{-\sqrt s r}\) at plane
separation \(r>0\). Twice the dust–light and dust–dust pressures are
\(A=Z+Y_2\) and \(P=Z/2+2Y_2/3+Y_0/3\), respectively, for the
same probe normalization. Positivity, the spectral gaps and the
large-\(z\) limits of \(zG_j(z)\) give
\[
 0\le\frac{P}{A}-\frac12
 \le \frac{(1/c_2-Z)e^{-\sqrt{s_0}r}}{6Z}
 + \frac{M_0\,e^{-\sqrt{s_0B/(B+M_0)}r}}{3ZB(B+M_0)} .
\]
All prefactors are bounded uniformly in this heavy family. The
Einstein dust-to-light ratio therefore follows exponentially at
each fixed positive separation for the constructed exchange.

The nonlinear low-curvature expansion can be controlled for this
family on each fixed smooth closed Euclidean geometry. For the
spectator swaps each difference of heat coefficients at a single
mass is \(O(1/\lambda)\) since the paired \(\xi\)'s stay bounded and
differ by \(O(1/\lambda)\). The volume cancels, the Ricci coefficient
is exactly \(b_s\), and all mass-independent ultraviolet divergences
cancel between the two settings, since they have the same multiset
of fixed improvement couplings. The Ricci mass moments cancel as
above. The integrated curvature-squared coefficient is \(O(1/\lambda)\):
only logarithms of mass *ratios* remain. Higher heat terms carry
additional inverse powers of \(\lambda\). The narrow tensor comparison
has a vanishing volume and Ricci heat coefficient and its
curvature-squared term has the convergent moment
\(\int dt\,e^{-(2\lambda-d)t}(1-e^{-dt})^2/t=O(1/\lambda)\).
Thus the relative Euclidean effective action tends to the nonlinear
Einstein functional on each such prescribed geometry. Standard
heat-kernel remainder estimates apply for smooth fixed coefficients;
uniformity over rough quantum geometries is a separate question.
On a round three-sphere of fixed radius 6, direct sums of the
spectator scalar ground frequencies give energy divided by
\(-b_s\int vR\) equal to \(1.00250027\) at \(\lambda=16\) and
\(1.00074722\) at \(\lambda=64\). An independent test includes the
narrow tensor multiplets and the scalar spectators on the squashed
three-sphere of fixed radius 3. For opposite volume-preserving
shears \(s=\pm0.09\), the odd ground-energy changes divided by the
Einstein prediction are \(1.02231,1.01661,1.00711\) at
\(\lambda=4,16,64\), at a fixed angular cutoff in heavy-mass units.
Doubling that cutoff at the largest mass gives \(1.00431\).
Differentiating the full ground energy at \(s=0.09\), which tests
the anisotropic field equation on a curved metric, gives slopes
\(1.04300,1.01868,1.00576\) times the Einstein slope on the same
three scales at the original cutoff.

**First variations and the conditional field equation.** There is
a direct bound for the metric derivative of this relative action.
Write \(\delta\xi_i=\xi_{P_i}-\xi_{Q_i}=-h_i/(6\lambda)\) and
\(L_{\xi}=-\Box+\xi R\). Interpolation in \(\xi\) expresses the
spectator action exactly as
\[
 2\sum_{i<6}\delta\xi_i\int_0^1du\int_0^\infty dt\,
 (e^{-\lambda i t}-e^{-6\lambda t})\,
 \operatorname{Tr}\,[R e^{-tL_{\xi_{Q_i}+u\delta\xi_i}}].
\]
Take the sum before the small-\(t\) limit. This follows from the
trace derivative of a logarithm, and makes no commutation assumption
on \(R\) and \(L_\xi\). The leading insertion trace equals
\((4\pi t)^{-2}\int\sqrt gR\); its logarithmic divergence cancels
by the first mass moment. Its integrated finite term is precisely
\(-b_s\int\sqrt gR\). The insertion trace remainder is \(O(t^{-1})\).
On a compact smooth family of uniformly positive metrics on a
closed manifold, the same bound holds after any fixed finite number
of parameter differentiations. One can use the local heat
parametrix with the metric parameters included: its volume and
transport coefficients are smooth with bounded derivatives on the
compact family; take the expansion to sufficiently high order
before applying those derivatives to the heat remainder. The
large-\(t\) heat terms and their derivatives are exponentially
controlled by the common positive heavy mass. Each spectator
remainder is therefore bounded by a constant times
\(|\delta\xi_i|\log(6/i)\), using the integral of the exponential
difference divided by \(t\).

For the narrow comparison the scalar operator and the squared
Dirac operator both have endomorphism \(R/4\); the scalar
multiplicity is four. Their traced volume and Ricci coefficients
cancel pointwise, including their metric variations. The remaining
heat trace is \(O(1)\) at small \(t\). Its proper-time bound is
proportional to
\(\int_0^\infty e^{-(2\lambda-d)t}(1-e^{-dt})^2dt/t
\le d^2/(2\lambda-d)^2=O(1/\lambda)\).
In particular for each smooth inverse-metric variation,
\[
 \delta\Gamma_{\rm rel}
   =-b_s\int\sqrt g\,G_{\mu\nu}\,\delta g^{\mu\nu}
       +O(1/\lambda).
\]
The error here is uniform along fixed smooth compact test families.
If a sequence stationary for this relative functional converges
smoothly with such bounds, its limit is a vacuum Einstein metric.
The statement concerns Euclidean variational equations and does
not give existence of a physical ensemble of stationary metrics
or its Lorentzian quantum evolution.

These results fix a flaw in the minimally coupled response as a
candidate *linear* exchange theory. The construction uses explicit
\(\xi R\phi^2\) interactions, a common metric for the constituents,
and chosen mass assignments. At fixed finite cutoff, a quantum
geometry coupled passively to a single setting still feels that
setting's absolute vacuum force. Tracing a control that selects
the settings produces the average of the two forces. In particular,
the existence of a positive exchange representation for their
difference alone does not implement that difference as the native
gravitational Hamiltonian.
[Exact cut certificate, microscopic assignments, residue and heavy-limit tests](scripts/tensor_positive_conserved_exchange.py)

### A single Lorentz transport vacuum measures the first-order gravitational action

An absolute ground energy by itself misses the phase of a changing ground
state. The following example uses both parts of real-time evolution. It
gives a controlled Lorentzian vacuum phase, including its sign under a
commutator of two boosts, for prescribed coframe and connection histories.
The physical Hilbert space is positive, and both the coframe and connection
can be varied off shell. The clock, the two rod couplings and the transport
group are microscopic inputs here. Use dimensionless coordinates in fixed
reference units, set \(\hbar=1\), and take smooth fields on a finite spatial
torus and a fixed time interval.

**A packet that measures an oriented area.** Take
\(\mathcal H=\mathbb C\oplus L^2(M_2(\mathbb C),d^8Z)\). The left action
\(T(g)f(Z)=f(g^{-1}Z)\) of \(SL(2,\mathbb C)\) is unitary because its real
Jacobian on the two complex columns is one. It fixes the first summand.
For two real four-vectors \(u,v\), put
\[
 U=u^0 I+\mathbf u\cdot\sigma,\quad
 \widetilde V=v^0 I-\mathbf v\cdot\sigma,\quad P=i\widetilde V,\qquad
 f(Z)=\pi^{-2}\exp[-\|Z-U\|^2/2+i(P,Z)] ,
\]
where \((P,Z)=\operatorname{Re}\operatorname{tr}(P^\dagger Z)\).
The normalized tagged packet is
\(\Omega=(\sqrt{1-w},\sqrt w f)\), with \(w=a^2\), \(0<a<1\).
Moving the rods alone has zero Berry one-form because
\((dP,U)=0\). The expectation of a left transport generator is
\[
 i\langle f,dT(X)f\rangle=(P,XU)
 =\operatorname{Im}\operatorname{tr}(XU\widetilde V)
 =B(u,v;X)=-\tfrac12\epsilon_{IJKL}u^Iv^J X^{KL}.
\]
The integral of the differentiated real Gaussian is zero. For
\(X=(\mathbf k-i\mathbf j)\cdot\sigma/2\) the final expression equals
\(\mathbf j\cdot(u^0\mathbf v-v^0\mathbf u)
-\mathbf k\cdot(\mathbf u\times\mathbf v)\).
Indices are raised with \((-+++)\) and \(\epsilon_{0123}=1\). Both
rotations and boosts act on the same normalizable packet. In particular
\([K_1,K_2]=-J_3\) for these real Lie algebra basis elements.

**Two measurements in one product ground.** The spatial link along
direction \(i\) is \(g_i=1+a\omega_i+O(a^2)\). For each oriented pair
\(\rho<\sigma\) choose the complementary pair \(\mu<\nu\) and the rods
\(u=\epsilon^{\mu\nu\rho\sigma}_{\rm symbol}e_\mu,\ v=e_\nu\), where the
coordinate permutation symbol has \(0123\) entry \(+1\). For a spatial
plaquette use its ordered spin holonomy \(W=1+a^2F_{ij}+O(a^3)\).
The bounded Hamiltonian on one packet, with
\(\Pi=|\Omega\rangle\langle\Omega|\), is
\[
 H(W)=\Delta(1-\Pi)+
 \frac{T(W)\Pi-\Pi T(W)^\dagger}{2ia},\qquad \Delta=a^{-4}.
\]
This is a pin plus an oriented hopping from the pinned port and its
adjoint. The choice of hopping phase fixes the sign. At the identity
its exact ground energy is zero for every pair of rods. Write
\(c=\langle\Omega,T(W)\Omega\rangle\). In the space spanned by the port
and its transported image the two diagonal entries are
\(d=\operatorname{Im}c/a,\Delta\), and the squared off-diagonal entry
is \(h^2=(1-|c|^2)/(4a^2)\). The rest of the spectrum is \(\Delta\).
For small \(a\) the exact lower eigenvalue is
\[
 E=d-\frac{2h^2}{\Delta-d+\sqrt{(\Delta-d)^2+4h^2}}
   =-wa B(u,v;F_{ij})+O(wa^2)+O(a^8).
\]
Indeed \(\|(T(W)-1)\Omega\|=O(\sqrt w\,a^2)\) on smooth bounded
fields. This estimate uses derivatives of a Gaussian vector under the
unitary group and requires no operator-norm continuity of Lorentz boosts.
It and the expansion hold with one smooth variation of the data.

For \(F_{0i}\), an additional pin with ground \(T(g_i)\Omega\) and zero
ground energy has exact Berry rate \(w B(u,v;g_i^{-1}\dot g_i)\).
For a general temporal connection use the same bounded hopping on
\[
 W_{\rm side}=g_i^{-1}\exp[a\omega_0(x)]g_i
                   \exp[-a\omega_0(x+a\hat i)].
\]
Its logarithm to order \(a^2\) is
\(a^2([\omega_0,\omega_i]-\partial_i\omega_0)\). The Berry rate supplies
the complementary \(\partial_0\omega_i\). The temporal side port permits
off-shell variation of \(\omega_0\). It assumes access to temporal links.
The spatial and temporal gains have been matched in these units.

There are a fixed number of pins per spatial cell. The interacting port
ground differs from \(\Omega\) by \(O(a^6)\) including one smooth time
derivative, from the two-dimensional block above. Its Berry correction
vanishes after summing the cells. The total ground-state phase from
\(i\langle\psi,\dot\psi\rangle-E\) therefore tends, with its first
variation on smooth compact families, to
\[
 \int d^4x\sum_{\rho<\sigma} B(u,v;F_{\rho\sigma})
       =-\tfrac14\int\epsilon_{IJKL}e^I\wedge e^J\wedge F^{KL} .
\]
Forward plaquettes give a bulk error \(O(a)\). For fixed smooth histories
the actual evolution from the product ground tracks this phase as well.
In a parallel gauge each local ground has \(\|\dot\psi\|+
\|\ddot\psi\|=O(a)\). Its reduced resolvent \(S\) has
\(\|S\|+\|\dot S\|=O(\Delta^{-1})\), by the isolated gap and the
smooth finite-rank pin and hopping. Adding \(iS\dot\psi\) to the
instantaneous eigenvector in the dynamical phase leaves a Schrödinger
residual \(O(a/\Delta)\). The endpoints give an error of the same order.
Unitarity and the tensor-product telescoping bound give a total norm
error \(O(a^{-3}a/\Delta)=O(a^2)\) on a fixed time interval. This
argument tracks the evolution for each prescribed history. The
first-variation estimate above concerns the adiabatic phase functional.

If one now **postulates stationarity under variations of the controls**,
the connection equation is \(\epsilon_{IJKL}e^I\wedge D e^J=0\).
An invertible tetrad forces torsion to vanish, and the tetrad equation
then gives \(R_{\mu\nu}=0\). This is the ordinary first-order vacuum
Einstein variational principle. It determines neither a cosmological
constant nor the normalization relative to matter in this example.
The construction assumes a Lorentzian spin transport and spatial
locality. The fixed packet width selects a microscopic reference frame.
Local Lorentz invariance of the limiting functional follows from the
displayed contraction; exact local Lorentz constraints on a dynamical
finite-cutoff Hilbert space would require a separate construction.
[Barbero et al., on-shell equivalence of first-order gravity theories](https://arxiv.org/abs/2201.12141)

**What happens on promoting a link to a quantum rotor.** On a flat
background choose \(U=s I,\ P=-it\sigma_3\) and
\(g(\theta)=\exp(-i\theta\sigma_3/2)\). The link's Berry flux density
is \(wst\). Differentiating the normalized Gaussian gives the transverse
quantum metric
\[
 g_{\theta\theta}
 =\|(1-\Pi_\theta)\partial_\theta(T(g)\Omega)\|^2
 =\tfrac w4(s^2+t^2)+w(1-w)s^2t^2 .
\]
The rotation is orthogonal in the eight packet coordinates, so their
Gaussian variances give the first term. The second is the variance
of the mean charges between the active and inert branches. On the
ground band the bare rotor quadratic form
\(\|\partial_\theta(\chi\psi_\theta)\|^2/(2I)\) contains
\(g_{\theta\theta}|\chi|^2/(2I)\) in addition to the Berry covariant
derivative of \(\chi\). This extra potential varies with the tetrad even
at zero curvature. For one such rotor per \(a^3\), \(\theta=a\omega\)
and \(w=a^2\), the bare classical inertia per volume is \(I/a\), whereas
the potential density has order \(1/(aI)\). Sending \(I/a\) to zero
does not recover the prescribed-history functional in this ground-band
quantization.

The [executable Gaussian and lattice test](scripts/tensor_lorentz_packet_transport.py)
integrates the finite holonomy overlap in eight real dimensions and
uses the exact lower eigenvalue. At one generic jet with independent
torsion and temporal connection the target density is \(-0.91226812\)
and its directional variation is \(0.88195397\). At \(a=1/128\)
the measured values are \(-0.92341391\) and \(0.88238248\). The script
also checks two flat-rotor quantum metrics independently from overlap
moduli. These are tests of the constructed Hamiltonian.

### A dynamical quantum link, its classical limit, and a torsion instability

The positive extra scalar for the ordinary rotor can be removed by a
local change of the microscopic kinetic energy. For a smooth fast
ground projector \(\Pi(q)\) form its pin reflection \(R=2\Pi-1\).
For \(p=-i\partial_q\), take the coherent sum *before* squaring,
\[
 \bar p=\tfrac12(p+RpR)=\Pi p\Pi+(1-\Pi)p(1-\Pi).
\]
This self-adjoint differential operator on the usual smooth chart
domain (with periodic boundary conditions, or a smooth complete
extension) preserves the two subbundles. On a ground section
\(\psi(q)\chi(q)\) its action is exactly
\(\psi(-i\partial_q-A)\chi\), where \(A=i\langle\psi,\partial_q\psi\rangle\).
The ground-band restriction of \(\bar p^2\) has no transverse quantum
metric scalar. The pin reflection is determined by the microscopic
Hamiltonian. Averaging the two squared momenta gives a different
operator with the extra scalar. In the \(4\pi\)-periodic example
the exact energies are \((n/2-wst)^2/(2I)\), \(n\in\mathbb Z\).
A local phase convention cannot remove this global holonomy.

On a mesh in the angular coordinate the direct unitary between adjacent
projectors is
\[
 (\Pi'\Pi+(1-\Pi')(1-\Pi))[1-(\Pi'-\Pi)^2]^{-1/2}.
\]
For \(\|\Pi'-\Pi\|<1\) it intertwines the two pins. On their lines
it supplies precisely the normalized packet overlap. On a 19-point
circle the Gaussian test above built these operators from the packet
Gram matrix. The largest leakage was \(1.1\times10^{-15}\); the
restricted kinetic spectrum agreed with the circle spectrum at its
measured flux. Refining the circle recovers the continuum phase
\(4\pi wst\). [Kato, projector transport](https://doi.org/10.1143/JPSJ.5.435)

**Autonomous cutoff model.** At each mesh site promote the components
of \(e_\mu\) and the six coefficients of each \(\omega_\mu\) to
position coordinates. Interpret the connection coordinates as
logarithms of link transports divided by \(a\); edge midpoint data
give the same continuum expression. Work in a bounded smooth chart,
with a smooth extension outside the chart if necessary.
Use \(K\) independent copies of each packet pin and hopping. For a
coordinate \(q^\alpha\) successively apply the above momentum
construction for every local pin depending on that coordinate, using
the actual isolated lower projector of a hopping port. Different pins
act on distinct fast factors. Hence pinching one more preserves the
earlier commutators, and the resulting momentum commutes with every
ground projector. The support remains in the neighboring cells. Take
the slow energy \(\sum_\alpha\bar p_\alpha^2/(2K I_a)\) plus the
original fast Hamiltonians. This defines a lower-bounded local quantum
model at each finite cutoff. The product of all the fast ground bands
is an **exact invariant sector**. Its restriction, divided by \(K\),
in the normalized product section is
\[
 \sum_\alpha\frac{(-iK^{-1}\partial_\alpha-A_{a,\alpha})^2}{2I_a}
       +E_a(q).
\]
Here \(A_a,E_a\) are the sum over one copy of the pins. The effective
Planck constant is \(K^{-1}\) in the equation for this rescaled
Hamiltonian. No absolute value of a matter determinant enters.

At fixed \(a,I_a>0\), take \(K\) large first. A localized coherent
state follows the Hamiltonian flow on each compact time interval
where the classical trajectory stays in the chart. This is the
ordinary finite-dimensional semiclassical propagation theorem applied
after the exact restriction, with a smooth phase-space cutoff outside
the trajectory. Its constants may depend on the mesh.
[Bouzouina and Robert, semiclassical propagation](https://web.ma.utexas.edu/mp_arc-bin/mpa?yn=01-323)

The action of that autonomous flow is precisely
\[
 S_{a,I}=\int \left[
  \tfrac12 I_a\sum_\alpha|\dot q^\alpha|^2+
  \sum_\alpha A_{a,\alpha}\dot q^\alpha-E_a\right]dt .
\]
Choose \(I_a=a^4\) for the unscaled tetrad and connection coefficients.
The first variation of the bare inertia on any uniformly smooth bounded
family, tested against smooth variations vanishing at the endpoints,
is \(O(a)\) since the number of coordinates is \(O(a^{-3})\).
Consequently **every uniformly smooth convergent family of these
classical trajectories, with a nondegenerate limiting tetrad, has a
torsion-free Ricci-flat limit**. To see this, sample each arbitrary
smooth compactly supported test variation on the mesh. Stationarity
of the actual cutoff trajectory sets its action variation to zero.
The consistency estimates for the pins, the plaquettes and the inertia
let the variation pass to the limit. This gives both independent
Palatini equations, including variations of the temporal variables.
A sufficient meaning of smooth convergence here is convergence of
smooth interpolants in \(C^3\) with uniformly bounded higher
derivatives on the fixed spacetime region. This implication does not
prove those bounds for solutions with general initial data. The
replicated and pin-reflected slow dynamics is an added microscopic
choice. It has an external time and a prescribed Lorentz transport law.

**Failure of uniform linear stability.** On a flat, homogeneous
tetrad, set \(e_\mu^I=\delta_\mu^I,\ \omega_0=0\) and perturb only
the spatial rotations \(\omega_i=r_i J_i\) (no sum). Translation
invariance decouples zero spatial momentum in the linearized system.
The rotation of link \(i\) about its own axis lies in the kernel
of the temporal pin Berry curvature at the background. Its
\(B(e_j,e_k;J_i)\) and every first tetrad derivative of that rotation
moment vanish for complementary \(i,j,k\). Contracting its commutator
with another link generator against the axial boost moment also gives
zero. Spatial and temporal side loop holonomies have zero first
derivative on homogeneous connection variations at the origin. The
associated hopping ground eigenvectors there depend only on the rods,
whose bare Berry curvature vanishes.

The homogeneous rotation part of the quadratic action per volume is
\[
 L^{(2)}=\frac{\mu}{2}\sum_i\dot r_i^2+\sum_{i<j}r_i r_j,\qquad
 \mu=I_a/a^3=a .
\]
The signed quadratic term is exact at every sufficiently small fixed
mesh. It follows from \([J_i,J_j]=\epsilon_{ijk}J_k\) and the order-two
term in the group commutator. Mixing with a boost gives a boost,
whose spatial-port moment vanishes here. For general spatial rotation
coefficients \(r_i{}^j\) the potential is
\(-[(\operatorname{tr}r)^2-\operatorname{tr}(r^2)]/2\), so diagonal
rotations do not mix with off-diagonal ones. The other homogeneous
quadratic terms contain no cross terms with the axial trace.
Thus \(r_1=r_2=r_3\) grows at linear rate \(\sqrt{2/a}\). It creates
spatial torsion at first order on a background with zero torsion.
Flipping the overall geometric phase leaves a negative potential
eigenvalue in the traceless diagonal sector. This instability precludes
a mesh-uniform linear perturbation estimate for the original positive
inertia model about Minkowski space.

There is a microscopic way to remove this particular negative mode.
At a cell translate an isotropic real Gaussian around the two paths
of a rod parallelogram, transporting the second rod on each path.
The net displacement is
\[
 C_{ij}=e_i(x)+\Lambda(g_i)e_j(x+a\hat i)
               -e_j(x)-\Lambda(g_j)e_i(x+a\hat j),
\]
with \(\Lambda\) the Lorentz vector representation. A normalized
Gaussian of unit width has return amplitude
\(\exp[-|C_{ij}|^2/4]\), using the positive microscopic coordinate
norm. A positive port proportional to the squared difference of the
two returned states then adds energy per cell
\(4\lambda a \sum_{i<j}(1-e^{-|C_{ij}|^2/4})\).
One exact Hamiltonian realization sandwiches the squared difference
of the two translations between ground pins and adds a large gap on
the complement. In the smooth limit this adds
\(\lambda\sum_{i<j}|T_{ij}|^2\) to the energy density. Its first
variation vanishes on every torsion-free history. In the diagonal
rotation test its quadratic contribution is
\(\lambda\sum_{i<j}(r_i+r_j)^2\). The trace and traceless potential
eigenvalues are consequently \(-2+8\lambda\) and \(1+2\lambda\).
The measured pair changes from \((-2.000000,1.000000)\) to
\((0.400000,1.600000)\) at \(\lambda=0.3\). The threshold
\(\lambda>1/4\) applies to this sector. The original smooth-limit
implication above applies to the model without this extra energy.
For the modified model one must also exclude other stationary
branches and control the lapse, constraints and nonzero momenta.
[Independent spatial spin-link and varying-lapse test](WEYL_POLAR_SPIN_CONNECTION.md)

**Eliminating all 24 connection components after the repair.** There
is a choice of the rod measurement for which the connection equation
can be solved on every nondegenerate spacelike foliation. Take the sum
over orthonormal spatial pairs, use the internal positive norm
\(h_{n,IJ}=\eta_{IJ}+2n_I n_J\) of the future unit normal, and
weight the density by \(|\det e|\). This amounts to mixing the three
local displacement readings by the inverse spatial triad, choosing
the Gaussian width in the normal frame, and setting the rate by the
proper volume. These are additional couplings; at the reference tetrad
they coincide with the test above. Use the orientation and sign of the
Palatini action displayed above.

At fixed \(e\) write \(\omega=\omega(e)+C\) with \(\omega(e)\)
torsion-free. The term linear in \(C\) from Palatini is a boundary
term, and the closure density is already quadratic in \(C\). The
connection equation is therefore a pointwise linear system for the
24 components of \(C\). At any point take an oriented orthonormal
frame adapted to the slice. Let \(r_\mu,k_\mu\) denote the rotation
and boost three-vectors of \(C_\mu\). The temporal coefficients occur
linearly, as \(-\sum_i(r_0\times k_i+k_0\times r_i)_i\). Varying
them makes the spatial \(3\times3\) matrices \(r,k\) symmetric.
On these symmetric matrices the quadratic density reduces to
\[
 \tfrac12[(\operatorname{tr}r)^2-\|r\|^2]
 -\lambda[(\operatorname{tr}r)^2+\|r\|^2]
 -\tfrac12[(\operatorname{tr}k)^2-\|k\|^2].
\]
For the Euclidean norm on coefficients, its rotation Hessian has
eigenvalues \(2-8\lambda\) in the trace direction and \(-1-2\lambda\)
on the traceless subspace. The boost eigenvalues are \(-2\) and \(1\).
The three skew rotation and three skew boost variations then determine
the six temporal multipliers uniquely. Equivalently, the full
connection Hessian splits into eight three-by-three blocks, giving
the exact determinant
\[
 -256(1+2\lambda)^5(4\lambda-1)
\]
in the stated frame. This polynomial is checked symbolically by the
packet script. Thus for \(\lambda>1/4\) the only stationary connection
is \(\omega(e)\). Substitution gives precisely the Einstein action
with its existing normalization, because the squared-closure density
and its first variation vanish there. This resolves the possible
extra stationary connection branch for this normalized repair.

**An obstruction to obtaining the vacuum by minimizing this Hamiltonian.**
Even the normalized repair has a simple competing state. On flat rods
set \(g_1=\exp(\theta K_1),\,g_2=\exp(-\theta K_2),\,g_3=1\) everywhere
and \(g_0=1\). Each boost fixes both transverse spatial rods exactly.
Consequently every spatial displacement \(C_{ij}\) vanishes at **finite
spacing** for every \(\theta\). Yet the \(12\) plaquette has
\(\log W=+\theta^2J_3+O(\theta^3)\). For its complementary rods
\(e_0,e_3\) the normalized packet has \(\operatorname{Im}\langle
f,T(W)f\rangle=-\theta^2+O(\theta^3)\). Thus the pin trial vector
gives the exact variational bound \(E(W)\le -a\theta^2/2\) for fixed
sufficiently small \(\theta\). All other port ground energies vanish.
Choosing \(\theta=a b\) already beats the zero flat-connection energy
by a nonvanishing density tending to \(-b^2\), inside any chart
containing the corresponding fixed small \(b\). This is the
homogeneous boost data with principal extrinsic curvatures of opposite
sign. Its Hamiltonian constraint fails at quadratic order.

If the connection chart admits fixed small link angles independent
of \(a\), the same trial gives energy density at most
\(-\theta^2/(2a^2)\). Every uniformly smooth bounded continuum family
has finite energy density. For a fixed mesh the band kinetic term is
positive, and as \(K\to\infty\) coherent slow trial packets centered
at a chosen configuration with canonical momentum \(A_a\) attain
its port energy per copy to \(o(1)\). The absolute ground energy per
copy consequently approaches \(\inf E_a\). In the iterated limit
low-energy states cannot concentrate on a uniformly smooth family
when the fixed-angle configurations are admitted. For a compact
cutoff on the *unscaled* connection coefficients the divergent
estimate does not apply; the fixed-\(b\) comparison still does.
The obstruction concerns the unconstrained parent and persists
for any gain of the spatial closure measurement. The local normal
constraint would have to act on the physical states for the
Einstein vacuum interpretation.

Two tests sharpen this obstruction.

* Even with a uniform small bound on the connection coefficients,
  put \(N=1+\epsilon\cos(kx_1)\), \(e_i=\hat e_i\), and
  \(\omega_2=r\sin(kx_1)J_3\) on a \(2\pi\)-periodic torus, with
  \(\omega_0=\omega_1=\omega_3=0\). For each fixed integer \(k>0\)
  these are smooth bounded fields, \(0<\epsilon<1\).
  Only \(F_{12}\) contributes. The mean energy density including the
  normalized spatial closure is
  \(-\epsilon rk/2+\lambda r^2/2\). Taking the continuum limit at
  **each fixed \(k\)** and only then letting \(k\) grow gives
  \(\limsup_{a\to0}\inf E_a/\mathrm{Vol}=-\infty\). This needs only
  consistency on each smooth static test, even when the admissible
  amplitudes stay in a small chart around the flat fields. In the
  direct finite-mesh test \(N=1-\epsilon(-1)^{x_1/a}\) and
  \(g_2=\exp[ar(-1)^{x_1/a}J_3]\), the only curvature loop is the
  rotation of angle \(-2ar(-1)^{x_1/a}\). With \(\epsilon=r=a^{1/4}\),
  the density is asymptotic to \(-2/\sqrt a\). The proper-volume
  spatial rod cost is bounded by \(\lambda r^2\).
* Fixing unit lapse and imposing even **full** torsion freedom still
  leaves a smooth flat-vacuum competitor. Set
  \(ds^2=-dt^2+dx^2+e^{2u(x)}dy^2+e^{-2u(x)}dz^2\), use its own
  Levi–Civita connection and take \(u=A\sin x\). The spatial volume
  density is one. The curvature is \(R^{(3)}=-2(u')^2\), and the
  static energy density of this sign of the packet action averages
  to \(-A^2/2\). The Minkowski value is zero. The microscopic test
  exponentiates the spatial rotation links
  \(\omega_2=(e^u)'J_3,\ \omega_3=-(e^{-u})'J_2\); the small
  finite-spacing rod error vanishes on refinement. At \(A=0.24\)
  the measured energy including the normalized rod cost tends to
  \(-0.0288\). For unbounded connection coefficients \(u=A\sin(kx)\)
  gives arbitrarily negative energies while all continuum torsion
  terms vanish. Reversing the overall sign has its own negative
  family, since the conformal metric \(q=e^{2u}\delta\) on the
  torus satisfies \(\int\sqrt q\,R^{(3)}=2\int e^u|\nabla u|^2>0\).

These torus configurations violate the Einstein normal constraint.
They show why a low absolute energy criterion on unrestricted rods
and links cannot by itself select the physical vacuum. They leave
open a quantum construction that excludes the competing states
through its own constraints.

An elementary variational result limits a possible repair. Suppose
the microscopic lapse enters exactly as a rate,
\(H(N)=H(N_*)+\sum_x(N_x-N_{*,x})C_x\), with bounded self-adjoint
\(C_x\) and a ground eigenspace at an interior \(N_*\). If the
absolute ground energy has a local minimum with respect to all
the independent lapse rates at \(N_*\), **every** ground vector
there already obeys \(C_x\psi=0\) for every \(x\). For a normalized
ground vector, vary just \(N_x\) in the two directions. The
variational principle bounds the two new infima from above by
\(E_* \pm t\langle C_x\rangle_\psi\), while the minimum assumption
bounds each from below by \(E_*\). Thus \(\langle C_x\rangle_\psi=0\)
and the same vector attains both infima. Subtracting their two
eigenvector equations proves the assertion, including a degenerate
ground space. Conversely an isolated ground annihilated by all
the \(C_x\) stays at its original energy for sufficiently small
rate perturbations compared with its gap. In this gapped,
lapse-affine setting mere relaxation of the rates cannot manufacture
the normal constraint. One must identify a common physical sector
and establish the constraint commutators on it.

On the restricted homogeneous diagonal sector, fixing unit lapse and
preparing constraint-satisfying data does give a nonflat family of
autonomous trajectories converging to a Kasner spacetime.
[Finite-time proof and direct evolution](GRAVITY_FROM_CLOCK_CONSTRAINTS.md#15-autonomous-homogeneous-packet-flow-on-a-curved-kasner-trajectory)

### A local clock interaction that bounds the energy of unrestricted static data

The negative static energies above can be controlled by a comparison of
microscopic evolutions. Work in temporal connection gauge \(\omega_0=0\)
on a three-torus of fixed volume. Retain independent spatial coframes
and spin links. Denote the sum of the three spatial packet Hamiltonians
at \(x\), with the **same** time rod \(u\), by \(H_x(u)\), and its
lowest energy by \(E_x(u)\). The input \(u=0\) is a calibration arm of
the detector; the operating spacetime tetrad remains nondegenerate.
Use the operating time rod \(u_0=e_0\) and three further readings
\(u_i=e_0+\delta e_i\) with fixed \(\delta\ne0\). These span the four
time-rod directions at a regular tetrad. One can choose all four
readings future timelike on a compact chart about an orthogonal
operating frame.

**Clock and microscopic Hamiltonian.** Each comparison uses two
independent sets of local fast ports, a clock with \(M\) levels, and
its uniform state \(|+\rangle\). Each set starts in the inert summand
of its three packet spaces, a fixed vector \(v\) that is independent of
the geometry. For spacing \(a\) take
\[
 t_0=2\pi/\Delta=2\pi a^4,\quad T=M t_0,\qquad
 M=\operatorname{round}(a^{-7/4}/t_0).
\]
Conditional on clock level \(n=0,\ldots,M-1\), the local unitary
\(U\) applies \(\exp[-int_0(H_x(u)\otimes1-1\otimes H_x(0))]\).
This requires a coherent comparison with reversed reference evolution.
Put \(P=|+,v,v\rangle\langle+,v,v|\) and
\(P_c=|+\rangle\langle+|\otimes1\). The added local Hamiltonian is
\[
 2(1-P)+P U^\dagger(1-P_c)U P.
\]
The fixed vector is its unique ground, with energy \(L_x(u)\in[0,1]\).
It has no geometric Berry term. This coupling uses the original local
port Hamiltonians and clock operations. The coherent comparison, its
energy scale, the zero rod and the increasing clock resources are new
inputs. No solution of the Einstein equations or list of physical
geometries enters the definition.

Let \(d_x(u)=E_x(u)-E_x(0)\). The spectral theorem gives
\[
 L_x(u)=\mathbb E_{v,v} F_M(E-E'),\qquad
 F_M(d)=1-\left|M^{-1}\sum_{n=0}^{M-1}e^{-int_0d}\right|^2 .
\]
The expectation uses the full energy distributions of the two
microscopic ports. In particular it includes their joint lowest
energy with probability \(1-O(a^2)\), uniformly in **all** rods and
holonomies. Indeed the tagged reference differs from the inert
vector by \(O(a)\) and the isolated spectral projector changes by
\(O(a^3)\) under a hopping of norm at most \(1/a\) against
gap \(a^{-4}\). A fixed finite product obeys the same estimate.
The exact two-by-two port formula gives \(|E_x(u)|\le Ca\):
the ground diagonal is bounded by \(a\), and the squared off-diagonal
is bounded uniformly since \(1-|c|^2\le4a^2\). At zero rod the
Gaussian overlap is real for every spin loop, since the Gaussian
center and the linear phase's integration center are zero. Thus
\(-Ca^4\le E_x(0)\le0\) even on rough data.

**Uniform energy bound and weak constraints.** For \(|d|\le Ca\) one has
\[
 F_M(d)\ \ge\ c\min\{T^2d^2,1\}
\]
uniformly for small \(a\). For \(|M t_0d|\le4\), write the squared
sum as an average over two clock readings and restrict to differences
between \(M/8\) and \(M/4\). On these differences \(1-\cos y\ge c y^2\).
For \(|M t_0d|\ge4\), bound the geometric sum by
\(1/(M|\sin(t_0d/2)|)\le\pi/4\). The cell ground pair therefore
gives the same lower estimate on \(L_x\), up to a fixed factor.
For the operating rod,
\(d_x(u_0)+L_x(u_0)/2\ge-C T^{-2}\): complete a square for
\(|T d|\le1\) and use the constant lower bound outside. Summing,
the new absolute energy satisfies the quadratic-form bound
\[
 H_{\rm static,new}\ \ge\
 \tfrac12\sum_{x,\alpha} L_x(u_\alpha)
       -C\,\mathrm{Vol}\,(a+ a^{-3} T^{-2})
 =\tfrac12\sum_{x,\alpha} L_x(u_\alpha)-O(\sqrt a).
\]
This holds on the full fast space at fixed rods. It remains a form
bound if the rods and links become position operators and a positive
slow kinetic energy is added. It applies to the spatial part of the
packet parent in the stated temporal gauge. At flat static data the
original lowest levels and all four costs are exactly zero: all
nonzero pin eigenvalues are integer multiples of \(\Delta\), so
every clock reading returns. The previously unbounded negative
static ground-energy density is excluded even without a smoothness
or amplitude bound on the links.

There is a constraint estimate without any regularity of the state.
For any bounded smearing \(f\) and fixed reading \(\alpha\), separate
the cells with \(|T d_x|\le1\) from the others. Cauchy–Schwarz on the
first set and \(|d_x|\le Ca\) on the second give
\[
 \left|\sum_x f_x d_x(u_\alpha)\right|
 \le C\|f\|_\infty\left[
    a^{-3/2}T^{-1}\sqrt{\sum_x L_x(u_\alpha)}
             +a\sum_x L_x(u_\alpha)\right].
\]
For every family of states with uniformly bounded expected total
energy on the fixed torus, the expectation of this absolute value is
\(O(a^{1/4})\). Here \(d_x\) is the measurable difference of lowest
port energies at the rods and links. On arbitrary rough states this
is a statement about the detector outputs. Identifying their limit
with continuum curvature requires additional compactness. For a
time-independent Hamiltonian of the indicated form the same bound
holds throughout unitary evolution by conservation of the total
energy. It does not require repeated clock measurements.

**Which smooth geometries survive.** On fixed smooth fields, holding
the spatial connection independent while varying \(u\), the microscopic
port calculation gives \(d_x(u)=a^3{\cal C}_x(u)+O_{C^1}(a^4)\), with
\({\cal C}_x(u)\) linear in \(u\). It is the spatial curvature part of
the time-coframe equation, namely the contraction of
\(\epsilon_{IJKL}e^J\wedge F^{KL}\) on the slice against \(u^I\), with
the same overall sign/normalization as the port. On a torsion-free
slice its four components give the normal and three momentum constraints.
Here the unmodified spatial packet ports are used. An independent
positive spatial-torsion energy can be retained in the lower bound.
It vanishes with its first variation on continuum torsion-free data.

When \(T|d|\ll1\), \(F_M(d)=(1-M^{-2})T^2d^2/12+O(T^4d^4)\).
On smooth data all individual low energies are \(O(a^3)\). All upper
energies differ from \(\Delta\) by \(O(a^8)\), by the isolated two-level
formula. Sampling at \(t_0\) removes each integer multiple of \(\Delta\)
exactly; hence excited components of total probability \(O(a^2)\)
contribute only \(O(a^2 T^2a^6)\) per cell. The resulting limit is
\[
 \sqrt a\sum_{x,\alpha}L_x(u_\alpha)
       \ \longrightarrow\ \tfrac1{12}
                  \int d^3x\sum_{\alpha=0}^3 {\cal C}(u_\alpha)^2 .
\]
For smooth data satisfying all four constraints the **unscaled** cost
is \(O(a^{3/2})\), and its first variation under any fixed smooth
field variation is \(O(\sqrt a)\). For the ground pair use
\(d=O(a^4),\,\delta d=O(a^3)\). For the excited component one can
group the complement of the smooth product ground projector before
differentiating. On the inert input its norm and its first derivative
are \(O(a)\). After removing the gap phases the smooth local spectral
generator and its first derivative are \(O(a^3)\); the excited shift
can be written as a smooth scalar times the outer product of the
orthogonal hopping vector, also at a vanishing holonomy. The
clock-failure operator and its derivative on this group are then
\(O(T^2a^6)\) by the finite sum of squared unitary differences.
The exponent \(7/4\) lies strictly between \(3/2\) and \(2\), which
allows both rejection of smooth violations and a vanishing first
variation on smooth constrained data.

This implements approximate selection through an actual local energy,
while exact all-reading independence at a fixed spacing would remove
curved configurations. A pure spatial momentum violation illustrates
why four readings matter. At unit flat rods let the sole spatial
connection be \(\omega_y=b(x)K_y\). Its only curvature is
\(F_{xy}=b'(x)K_y\). The normal contraction vanishes identically;
the contraction with a time rod shifted in the \(x\) direction has
magnitude \(\delta|b'|\). The four-reading energy sees this violation.
For \(\delta=0.4,\ b'=0.85,\ a=0.04\) the measured normal charge
was zero to the displayed precision and the \(x\)-shifted charge
was \(-0.339999\), against \(-0.34\).

Nontrivial inhomogeneous vacuum data survive the same test. On a
unit flat spatial torus prescribe diagonal extrinsic curvature
\[
 k_2=S/2+m(x),\quad k_3=S/2-m(x),\quad k_1=-k_2k_3/S,\qquad S\ne0 .
\]
Then \(\sum_{i<j}k_i k_j=0\), and the only possible momentum
constraint is proportional to \(\partial_x(k_2+k_3)=0\).
For nonconstant \(m\) the transverse derivatives of \(K\) give
nonzero Codazzi curvature. Using \(S=0.7\) and
\(m=0.2\sin(2\pi x)\), the measured unscaled four-reading cost
on the whole torus fell from \(0.00126249\) at eight sites per
axis to \(0.00005738\) at 64. Shared spin links were used in
forming the plaquettes. In the promoted model one can localize
a slow coherent state about each such configuration at fixed mesh,
then take the copy number large as in the previous section. Setting
its canonical momentum to the measured Berry potential plus \(I_a\)
times a bounded initial velocity gives a bare kinetic cost \(O(a)\)
per volume in that limit. The combined static energy and the four
clock costs tend to zero. Together with the uniform lower bound this
gives low-energy trial states containing nonconstant curvature;
selecting a unique gravitational vacuum is a separate problem.

There are still rough configurations with vanishing limiting cost.
For example on an even periodic lattice use the alternating central
links \(g_1(x)=(-1)^{x_2/a}I,\ g_2=g_3=I\). All \(12\) spin loops
are \(-I\). This transport is self-adjoint, so the port ground
diagonal is zero for every rod; its other energy shifts are
\(O(a^4)\) from the nearest gap multiple. Thus the total clock cost
is \(O(a^{-3}T^2 a^8)=O(a^{3/2})\). This example is visible to spinor
transport; the vector representation identifies \(-I\) with \(I\).
The weak constraints do not establish a smooth limiting geometry, a
quantum constraint algebra, or nonperturbative graviton propagation.
In fact one can explicitly suppress *fixed-angle* defects without
gaining smooth compactness. Add one real Gaussian return reading
per spatial plaquette. Take the same unit-width active Gaussian
centered at \(I\), with zero phase momentum, and set
\(b(W)=1-\operatorname{Re}\langle f,T(W)f\rangle\). A fixed pin
and half the sandwiched squared difference \((1-T(W))^\dagger
(1-T(W))\) realize \(b(W)\) as a ground energy. This is an
additional coupling in a chosen microscopic Lorentz frame.
A smooth plaquette costs \(O(a^4)\) with its first variation, so
the total cost of a fixed smooth field is \(O(a)\). For arbitrary
links one has \(b(W)\ge c\min\{\|W-I\|^2,1\}\): equality at zero
cost forces the Gaussian center \(WI=I\); the quadratic term
there is positive definite since every nonzero tangent moves this
center. At infinity, writing the two singular values of \(W\)
as \(s,s^{-1}\), the overlap modulus is at most \(16/(s+s^{-1})^4\)
by the Gaussian determinant. Compactness on the intervening
annulus gives the bound. The two spin loops \(-I\) and
\(\exp(-0.61i\sigma_1)\) cost \(1-e^{-2}\) and
\(1-\exp(\cos(0.61)-1)\). The global energy lower bound gains
\(\sum b(W)\); low-energy states cannot contain a nonzero density
of such fixed-angle defects. If the normalized excess energy
tends to zero, the probability of even one fixed-angle defect
tends to zero.

What these local measurements cannot imply is a uniform bound on
continuum tidal curvature for the entire low-energy space. In the
smooth constrained initial data above take
\(m(x)=m_0\sin(2\pi kx)\). For each fixed \(k\), including the real
return cost still gives energy tending to zero. Choose a sequence
of meshes fine enough for the \(k\)-th energy to be less than
\(1/k\). Along that sequence the continuum Codazzi curvature of
the sampled data grows proportionally to \(k\). Thus controlling
all physical graviton states by a single smooth-field compactness
bound would require a different energy or a restriction of states.

In particular all \(d_x\) are commuting multipliers before symplectic
reduction. The nonzero spatial displacement in [the two-clock
calculation](GRAVITY_FROM_CLOCK_CONSTRAINTS.md#16-two-local-clocks-and-a-physical-plane-wave-in-the-lorentz-packet)
comes from the measured Berry symplectic form of the reduced variables.
One must still show how an adequate quantum reduction operates on
states of the full parent while retaining the constraints. The
clock Hamiltonian assumes exact control of a gap-period pulse and
a clock length increasing as \(a^{-23/4}\); a laboratory protocol
would also need to control motion of the rods during a long hold.
[Exact-all-readings obstruction](LORENTZ_PACKET_LAPSE_PROJECTION.md) ·
[Finite-port spectral calculation](scripts/tensor_packet_constraint_energy.py)

## A quantum band from the overlaps of the nine port grounds

At a flat homogeneous temporal-gauge cell, vary the symmetric spatial
coframe by \(h\) and the symmetric boost connection by \(k\), so that
\(e_i=(0,\mathbf e_i+h_i)\) and the spin link is
\(\exp(a k_i\cdot\sigma/2)\). These twelve variations describe the
six gauge-fixed canonical pairs before imposing a lapse. Let
\(\psi(h,k)\) be the product of all nine true ground states. The
coframe, the links and the fast pin Hamiltonians here are inputs.

Write \(g=\operatorname{Re}Q\), \(F=-2\operatorname{Im}Q\), where
\(Q_{ij}=\langle\partial_i\psi|(1-|\psi\rangle\langle\psi|)
|\partial_j\psi\rangle\). With \(w=a^2\), direct differentiation gives
\[
 g_{hh}=5w\|h\|_F^2,\qquad
 g_{kk}=wa^2\big[\tfrac32\|k\|_F^2+(1-w)\sum_i k_{ii}^2\big],
 \qquad g_{hk}=0,
\]
\[
 F(h,k)=-wa\big[(\operatorname{tr}h)(\operatorname{tr}k)
                      -\operatorname{tr}(hk)\big],\qquad F_{hh}=F_{kk}=0 .
\]
To obtain the norm, write the real Gaussian center and covector as
\(q,p\), and the infinitesimal left transport as \(X\) on \(\mathbb R^8\).
For a carried pin the active squared norm transverse to the ray is
\((|dq+Xq|^2+|dp-X^Tp|^2+\operatorname{tr}[(\operatorname{sym}X)^2])/2\).
This follows from the second and fourth moments of a Gaussian of covariance
\(I/2\). The tag multiplies this by \(w\) and adds
\(w(1-w)(dp\cdot q-p\cdot Xq)^2\). Each rod enters the time and side
pins twice and the spatial pins once. At the reference cell a spatial
loop is a commutator with zero first differential. Thus the derivative
of its true ground equals the derivative of the reference pin.
Differentiating the carried pin's Berry form gives the displayed \(F\).
In Frobenius-orthonormal trace, traceless-diagonal and off-diagonal bases,
the three positive strengths of \(g^{-1/2}F g^{-1/2}\) are
\[
 f_0=\frac{2}{\sqrt{5(5/2-w)}},\quad
 f_d=\frac{1}{\sqrt{5(5/2-w)}},\quad
 f_o=\frac{1}{\sqrt{15/2}}
\]
with respective multiplicities one, two and three (one value per canonical
plane). The script independently differentiates exact overlaps of both
terms of every static ground. At \(a=0.4\) the largest entry errors for
\(g,F\) were \(4.0\,10^{-7},3.8\,10^{-8}\).

### Selecting the same band for different observables

On finitely many slow labels \(x\), let \(P_f\) conditionally project
onto the true ground \(\psi_x^{\otimes n}\) and let \(P_+\) project the
label onto its uniform superposition, acting identically on the fast
system. The positive operator \(1-P_fP_+P_f\) gives the overlap matrix
\(\langle\psi_x|\psi_y\rangle^n\) divided by the label count as its
return operator on the fast ground space. The neutral return \(P_+\) and
its label measure are added microscopic couplings. The pin Hamiltonians
alone leave the label a classical control in this experiment.

Set \(x=X/\sqrt n\) at fixed \(a\). Choose the phase of each neighboring
ray to have positive overlap with the origin. Taylor expansion of the
normalized rays gives the limiting integral kernel, up to the common
normalization of label volume,
\[
 K(X,Y)=\exp[-g(X-Y,X-Y)/2-iF(X,Y)/2].
\]
The Taylor remainder in its logarithm is \(O(n^{-1/2})\) on bounded
sets. In one \(g\)-orthonormal magnetic plane the integral operator is
\[
 K_f=\frac{4\pi}{2+f}\sum_{m\ge0}r_f^m P_m,\qquad
 r_f=\frac{2-f}{2+f}.
\]
Indeed the \(m\)-th Landau projector has kernel
\(f/(2\pi)\exp[-f|X-Y|^2/4-iF(X,Y)/2]L_m(f|X-Y|^2/2)\).
Its Laguerre generating series gives the identity above. The product
over six planes has a common top band, the product of the six lowest
Landau levels. Relative to that band's eigenvalue its gap tends to
\(2f_d/(2+f_d)=0.2477986862\ldots\) as \(a\to0\). Projected linear
coordinates on the polynomial core have commutator \(i(F^{-1})_{ij}\).
The construction fixes the tangent projection from the measured overlaps
once the neutral coupling is chosen. The gap concerns this normalized
return operator. It supplies no graviton energy scale. Finite-window
quadrature and the tangent limit recover the kernel on bounded sets.
Increasing windows gives the full-plane operator on compact test
functions. This argument does not control the spectral gap of a global
nonlinear label space. [Landau-level projection formalism](https://journals.aps.org/prb/abstract/10.1103/PhysRevB.29.5617)

### A physical inner product for the homogeneous limiting lapse

For fixed copies in physical volume \(V\), write \(\nu=nV\) in lattice
units. The coframe and boost distinguishability metrics per volume at
fixed physical labels scale as \(a^{-1}\) and \(a\). At fixed \(\nu\)
the homogeneous overlap at two distinct finite boosts therefore tends
to unit modulus. The balanced labels \(h=\sqrt a\,s\),
\(k=b/\sqrt a\) have a regular limit. For each cell the active ground
changes by \(O(\sqrt a)\), and the active tag probability is \(a^2\).
The second cumulant is \(O(a^3)\) per cell and the third-order error
is \(O(a^{7/2})\). After removing individual ray phases, their product
over the fixed volume yields exactly the preceding Gaussian kernel
with \(g_{ss}=5\nu I\), \(g_{bb}=\nu\operatorname{diag}(5/2,5/2,5/2,
3/2,3/2,3/2)\), and \(F_{sb}=\nu\operatorname{diag}(-2,1,1,1,1,1)\).
This is a statement about fixed test labels and local kernels.
[Full fixed-copy derivation](GRAVITY_FROM_CLOCK_CONSTRAINTS.md#19-fixed-copy-quantum-fluctuations-of-the-nine-packet-grounds)

With positive orientation the actual static port density multiplied by
\(a\) tends to \(C(b)=b^TMb\),
\(M=\operatorname{diag}(1,-1/2,-1/2,-1/2,-1/2,-1/2)\). To see this, expand
each spin link as \(\exp(\sqrt a\,b_i\cdot\sigma/2)\). Its plaquette has
leading generator \(a[b_i\cdot\sigma/2,b_j\cdot\sigma/2]\), yielding
the sum of the three principal two-by-two minors of \(b\). This is
\(((\operatorname{tr}b)^2-\operatorname{tr}b^2)/2\) in matrix
coordinates. The rescaling is essential. The unscaled density usually
diverges. The other homogeneous, derivative-free momentum constraints
for a flat coframe and symmetric spatially constant extrinsic curvature
vanish at leading order.

Let \(P\) be the top projection of this limiting return. The six
compressed boost coordinates commute. In their joint Schrödinger
representation, projection of a function \(u(b)\) is multiplication by
\(\mathbb E[u(b+Z)]\) for a centered Gaussian with covariance
\[
 D=\nu^{-1}\operatorname{diag}(\sqrt2/4,\sqrt2/2,\sqrt2/2,
            \sqrt{10/3}/2,\sqrt{10/3}/2,\sqrt{10/3}/2).
\]
For example Fourier transforming the conjugate coordinate in a single
Landau-gauge lowest-level kernel gives a density in the boost variable
proportional to \(\exp[-f g_{bb}(b-b_c)^2]\) at each guiding center
\(b_c\). The six factors give the formula, which applies to polynomials
on a Schwartz core. Hence
\[
 PCP=C(b)+c,\quad c=\operatorname{tr}(MD)=-1.7228597844\ldots/\nu ,
\]
\[
 PC^2P-(PCP)^2=4 b^TMDM b+2\operatorname{tr}[(MD)^2]
                  \ \ge\ 2/\nu^2 .
\]
The order of the two measurements changes even the bottom of the
constraint penalty. The signed operator \(PCP\) has zero in its
continuous spectrum. Its zero set has ordinary Lebesgue measure zero,
so imposing it as a Hilbert-space eigenvalue discards all states.

There is a nonzero physical inner product for this one limiting
constraint. Write \(b=(b_0,\mathbf b)\) and
\(\omega(\mathbf b)=\sqrt{|\mathbf b|^2/2-c}>0\). On Schwartz tests,
group averaging gives
\[
 \int_{\mathbb R}\frac{dt}{2\pi}\langle\phi,e^{itPCP}\psi\rangle
 =\sum_{\pm}\int_{\mathbb R^5}
   \frac{\overline{\phi(\pm\omega,\mathbf b)}\,
              \psi(\pm\omega,\mathbf b)}{2\omega}\,d^5\mathbf b .
\]
This follows by the spectral delta function or a Gaussian cutoff in
the group integral. Restrictions of compactly supported smooth tests
are dense on both disjoint sheets, so completion gives two copies of
\(L^2(\mathbb R^5,d^5\mathbf b/(2\omega))\). Translation in the
variable Fourier-conjugate to \(b_0\) acts by the unit-modulus phases
\(e^{\pm i\omega\tau}\). At \(\nu=1\) the executable evaluates the norm
both by direct integration over the sheets and by the return amplitude
of a six-dimensional Gaussian. This uses ordinary full-plane label
measure, the added neutral return, and compression of a *signed*
reading. Squaring before compression gives the strictly positive floor
above. The result constructs states for one rescaled homogeneous lapse.
Spatially dependent constraints, their common physical inner product,
and convergence of the finite-mesh constrained evolution remain open.
[Exact overlaps and independent spectral checks](scripts/tensor_packet_intrinsic_band.py)

### First spatial derivative contribution to the quantum lapse bracket

The fixed-mode Gaussian also supplies a regular representation for spatially
varying linear combinations of the tangent fields. Normalize the spatial
integral and choose canonical variables
\(u=2s,\ p=((\operatorname{tr}b)I-b)/2\), with effective action quantum
\(\hbar_t\) in that normalization. The two measured continuum coefficients
at the flat base are
\[
 T[N]=\int N[(\operatorname{tr}p)^2-2p:p],\qquad
 L[N]=\tfrac12\int u:(\nabla\nabla N-I\Delta N).
\]
The first comes from the three boost commutators just evaluated. The
second is the first coframe variation of the rotational curvature
ports on the torsion-free branch. In the scaled density \(aH\), the
intrinsic curvature linear in \(s\) has coefficient \(a^{3/2}\).
Other terms of the expansion, including local coframe corrections,
are omitted in the following two-term test.

On a spatial torus keep a finite Fourier space containing the lapse
modes. Lowest-level projection sends \(T[N]\) to its Weyl operator
plus a scalar and preserves the linear \(L[N]\). In the joint momentum
representation, the former is multiplication and the latter is
\(i\hbar_t\) times differentiation along
\((\nabla\nabla N-I\Delta N)/2\). On Schwartz functions the exact identity is
\[
 \frac{[\widehat T[N]+d\widehat L[N],
        \widehat T[M]+d\widehat L[M]]}{i\hbar_t}
  = 2d\int p^{ij}(N\partial_i\partial_jM-M\partial_i\partial_jN)
  =d\int p^{ij}(\partial_i\xi_j+\partial_j\xi_i),
 \quad \xi=N\nabla M-M\nabla N.
\]
Here \(d\) is any real scalar. Both multiplication operators commute,
and both constant directional derivatives commute. In the mixed terms the
derivatives of the test function cancel and the trace parts of the two
matrix contractions cancel. Orthogonal Fourier projection of the kinetic
gradient has no effect paired with a retained curvature direction. This
identity holds on wavefunctions at nonzero \(\hbar_t\), before group
averaging. The homogeneous signed-constraint result alone had no
spatial displacement.

For a numerical check the six curvature directions for each lapse
(one per symmetric metric component at each point) were obtained from
the first derivatives of the actual packet energies in the torsion-free
chart. Applied to a complex Gaussian wavefunction at a nonconstant
momentum field, the six bracket values for four lapses had relative
errors \(0.04664,0.02441,0.01250,0.00632\) at link spacings
\(2\pi/(48,96,192,384)\) on a \(9^3\) quadrature. The reference was
the spatial Lie derivative, computed separately. This tests the cross
term of the indicated operators around the flat metric. The nonlinear
bracket includes the inverse dynamical metric, higher vertices, and the
effect of eliminating the connection. Its classical smooth-limit
calculation at a curved base is given in §18 of the clock derivation.
Controlling those terms as quantum operators on one common physical
space is open. [Wavefunction and port-gradient check](scripts/tensor_packet_linear_lapse_band.py)
· [Full classical bracket on curved data](GRAVITY_FROM_CLOCK_CONSTRAINTS.md#18-six-off-shell-clock-brackets-measured-on-a-three-torus)

### Two quantum polarizations for each nonzero standing mode

A spatial Fourier cutoff permits explicit group averaging of *all four
linearized* constraints around the flat time-symmetric datum. For a mode
\(k\ne0\) align axis 3 with \(k\), use symmetric matrices of unit
Frobenius norm, and put \(u_T=(u_{11}+u_{22})/\sqrt2\).
The scalar curvature reading is \(|k|^2u_T/\sqrt2\).
The three linear momentum readings act on the canonically normalized
\((\sqrt2 p_{13},\sqrt2 p_{23},p_{33})\) with coefficients
\((\sqrt2 |k|,\sqrt2 |k|,2|k|)\).
A spatial derivative exchanges the sine and cosine quadratures. The
corresponding exchange of the momentum smearings simply relabels the two
real constraints for each wave vector. All four then commute since the
transverse trace pairs with none of these three momenta.

In the mixed Schrödinger representation of the transverse trace,
the three longitudinal momenta and the two transverse-traceless
coordinates \(u_+=(u_{11}-u_{22})/\sqrt2,\ u_\times=\sqrt2u_{12}\),
the group average restricts the first four coordinates to zero.
With the Fourier delta normalization of the preceding subsection its
Jacobian factor is \(1/(2\sqrt2 |k|^5)\). The physical space for this
one real standing mode completes to \(L^2(\mathbb R^2,
du_+du_\times)\) up to that constant. This uses the signed commuting
linear constraints and the common tangent representation. The zero
mode, for which this rank calculation fails, and the higher-order
global constraint on a compact torus require separate treatment.

The flat, unit-lapse quadratic form on each transverse-traceless
polarization, in the balanced variables \(u,p\), has positive
energy magnitude
\[
 H^{\rm wave}_a=\frac{2}{a}p^2+\frac{a |k|^2}{8}u^2 .
\]
Here physical metric and momentum variations are \(\sqrt a\,u\) and
\(p/\sqrt a\), and we use the sign giving positive wave energy. The
kinetic and spatial terms follow respectively from the boost
commutator and the torsion-free spatial curvature Hessian. As a direct
check, the full four-by-four Hessian on both polarizations and momenta
was obtained by mixed differences of the actual static port ground
energies, including the time-side ports, at fixed unit lapse. For
\(k=(1,-1,1)\), both symplectic frequencies approached
\(|k|=\sqrt3=1.73205081\). At spacings \(2\pi/48,2\pi/96,2\pi/192\)
in the limiting canonical symplectic normalization the lower frequencies were \(1.726001,1.730510,1.731665\). At the finest
spacing the upper frequency was \(1.731665\) to the same precision.
This uses a prescribed torsion-free connection and the normal time at
the flat background. It describes the quadratic wave Hamiltonian on
the linearized physical modes. Higher-order compact-slice constraints
can couple these modes to the homogeneous geometry.

In original time the frequency is independent of \(a\) at this order.
In the balanced Schrödinger coordinates the normalized oscillator
ground has precision \(a|k|/(4\hbar_t)\), so its overlap with the
ground at another spacing \(a'\) is
\[
 |\langle 0_a|0_{a'}\rangle|
 =\left[\frac{2\sqrt{aa'}}{a+a'}\right]^{1/2}
\]
per real polarization. Along a geometric refinement sequence these
vacua are not norm-Cauchy in the balanced representation, already for
one mode. A dilation to the physical metric variables identifies the
quadratic oscillators at any fixed mode count. Establishing compatible
microscopic identifications under refinement in the interacting theory
would be needed for a continuum vacuum derivation.
[Four-constraint rank and microscopic two-polarization Hessian](scripts/tensor_packet_linear_lapse_band.py)

The physical rod variance in that single-mode vacuum is
\(\operatorname{Var}(\sqrt a\,u/2)=\hbar_t/(2|k|)\). Thus the
vacuum samples balanced labels of order \(a^{-1/2}\), outside the
uniform range of the bounded-label overlap estimate. At sixteenfold
refinement the one-mode overlap is \(0.68599434\).

There is an explicit compact-slice check at second order. Keep finitely
many Fourier modes, impose their four linear constraints as above, and
retain the quadratic **global** time and translation constraints. This
last step matters on a torus with background Killing fields.
[Linearization stability on the flat three-torus](https://www.cds.caltech.edu/~marsden/bib/1974/03-FiMa1974/FiMa1974.pdf)

Use the signed homogeneous reading already derived and ordinary
symmetric oscillator ordering on the reduced TT modes. This specifies
the ordering after the nonzero-mode reduction. In a traveling-wave
occupation basis with total wave energy
\(E_{\boldsymbol n}=\sum_{k,\lambda}\hbar_t |k|
(n_{k,\lambda}+1/2)\), translation averaging retains
\(\sum_{k,\lambda} k\,n_{k,\lambda}=0\). The signed, rescaled quadratic
unit-lapse operator in that sector is
\[
 b_0^2-\tfrac12|\mathbf b|^2+c-a E_{\boldsymbol n}.
\]
Cross terms between homogeneous and nonconstant modes integrate to
zero at quadratic order. On each retained occupation vector the same
time average now gives two sheets with measure
\(d^5\mathbf b/(2\omega_{\boldsymbol n})\), where
\(\omega_{\boldsymbol n}^2=|\mathbf b|^2/2-c+aE_{\boldsymbol n}\).
The finite-mode physical space for these truncated constraints is the
orthogonal sum over translation-neutral occupations of the two sheet
spaces. In particular a counterpropagating quantum pair at \(k,-k\)
raises the requisite homogeneous trace momentum squared by
\(2a\hbar_t |k|\) at fixed homogeneous shear. This change is independent
of an additive state-independent vacuum energy. At \(a=0.05\),
\(\hbar_t=1\), and \(|k|=\sqrt3\), the change was \(0.17320508\);
time averaging and shell integration give positive equal norms for each
of the vacuum and pair sectors by the two methods. This construction
retains the global quadratic constraints. The nonconstant nonlinear
constraints and uniform control of the physical cutoff limit are
separate requirements. [Wave-sector group average](scripts/tensor_packet_intrinsic_band.py)

## Refining a wavefunction of the physical coframe

The oscillator vacuum just studied leaves every bounded region of the
balanced tangent chart as the spacing shrinks. There is a different
encoding in the *same unsqueezed fast packets*, using a wavefunction
of the physical coframe. It gives a mesh isometry for any fixed finite
set of coframe modes. It also identifies an actual microscopic operation
that survives as a nonlinear operator on those wavefunctions.

### A collective coordinate in the fast ground states

Use a unit spatial torus and \(w=a^2\), one copy per site. First
take the connection zero. In a Hermitian and anti-Hermitian decomposition
of \(M_2(\mathbb C)\) the active center \(Q\) is Hermitian and the
active momentum \(P\) is anti-Hermitian. Fourier transform just the
anti-Hermitian coordinates. The result is an ordinary real Gaussian
whose eight position coordinates have center \(m=(Q,P)\) in these
orthogonal real subspaces and covariance \(I/2\) in the norm density.
There is no rod-dependent phase. At this reference connection all nine
fast ground states are the actual tagged pins.

Write a symmetric coframe field as \(e=I+\sum_{j=1}^d h_j S_j(x)\)
with fixed smooth independent shapes \(S_j\). In an active-tag
pattern \(\eta\), concatenate the observed coordinates as \(Y\).
The exact center is \(c_\eta+L_\eta h\). Each row block of this
matrix comes from the rods of one active port. If
\(G_\eta=L_\eta^T L_\eta>0\), the measured coframe coordinate and
the residual are
\[
 z_\eta=G_\eta^{-1}L_\eta^T(Y-c_\eta),\qquad
 r_\eta=Y-c_\eta-L_\eta z_\eta .
\]
The unitary change of Lebesgue variables includes the amplitude
factor \((\det G_\eta)^{1/4}\). It factors the tag-sector vacuum
exactly into a Gaussian centered at \(h\), of precision \(G_\eta\)
in its wavefunction exponent \(-\tfrac12(z-h)^TG_\eta(z-h)\), and
a normalized residual Gaussian independent of \(h\).

One may retain tag patterns in which the *unchanged temporal-side*
ports by themselves have Gram matrix at least \(cI/a\) and the full
Gram is at most \(CI/a\). They have probability \(1-O(e^{-c'/a})\)
for fixed \(d\) and sufficiently fine meshes. Indeed each Gram is
a sum of independent Bernoulli-weighted bounded positive matrices.
Multiplication by \(a\) gives a finite positive mean in the limit,
because every moving rod is sampled by the side ports and the shapes
are independent. Scalar Bernstein bounds on a fixed finite net of the
unit sphere give both tails. On these patterns replace the collective
Gaussian with the same normalized \(\psi(z_\eta)\) and keep the
normalized residual and original relative tag amplitudes. Denote
this isometry into the microscopic Hilbert space by \(J_a\).
It gives an exact refinement \(J_{a'}J_a^\dagger\) on its range.
Refinements compose. Multiplication by the measured \(z\) and the
unitary displacing all included rod centers by \(L_\eta d\) act on
this space exactly as position and translation of \(\psi\). This
specifies a preparation and an identification of states. It does not
assert that an unmodified Hamiltonian prepares an arbitrary \(\psi\).

There is also a preparation by superposing the original ground vectors.
Within each tag sector the map \(\psi\mapsto\int dh\,\psi(h)\Omega_{a,h}\)
is Gaussian convolution in \(z_\eta\), times an amplitude proportional
to \((\det G_\eta)^{-1/4}\). On typical patterns \(aG_\eta\) tends
in probability to its positive mean \(G_*\). After a common positive
normalization the convolution tends strongly to \(J_a\psi\) in the
sense that their norm difference tends to zero. This follows from
Gaussian approximate identities and dominated convergence on the retained
patterns. For compactly supported tests the discarded patterns have
exponentially small norm even after the polynomial normalization.
The procedure gives the fixed-physical-width oscillator vacua by density
in \(L^2(dh)\).

A nonlinear field coordinate also admits a local construction. Suppose
\(m_r(x,h)\), the center at port family \(r\), is a smooth embedding
of a compact parameter chart into the sampled rod fields with a uniformly
injective differential. Assume sufficiently fine sampling distinguishes
points on the chart, as for the analytic log-shape fields below. Set
\[
 g_{ij}(h)=\tfrac12\int d^3x\sum_r \partial_i m_r(x,h)\cdot
                                      \partial_j m_r(x,h).
\]
The exact unconditioned overlap is the product over sites and families
of \(1+w(\exp[-|m_r(h)-m_r(h')|^2/4]-1)\).
At \(h'=h+\sqrt a\,v\) it tends to
\(\exp(-v^Tg(h)v/2)\). Uniform immersion gives a Gaussian upper bound
near the diagonal. Compactness and injectivity give an exponentially
small bound away from it. Thus the map
\[
 S_a\psi=(2\pi a)^{-d/4}\int dh\,(\det g(h))^{1/4}
                           \psi(h)\Omega_{a,h}
\]
has \(S_a^\dagger S_a\to I\) strongly on the chart, first on
interior smooth tests and then by the uniform Schur bound and density.
Its polar isometry is exact on that chart: the all-active sector alone
is a continuum of translated ordinary Gaussians on the embedded
centers. A vanishing superposition there implies that the pushforward
of its coefficient measure has zero Fourier transform, hence is zero.
The polar isometry and \(S_a\) agree in the limit on fixed tests.
Compact exhaustion then treats any fixed square-integrable wavefunction
in the ordered limits. This result is kinematic and applies, for example,
to finite Fourier amplitudes in the exponential transverse metric chart.

### A microscopic boost becomes a nonlinear phase

Apply the actual left spin transport \(\exp(a b_i(x)\cdot\sigma/2)\)
to temporal pin \(i\), simultaneously on every site, writing \(B_a[b]\)
for their unitary product. For every fixed compact smooth family and
wavefunction as above one obtains
\[
 \|B_a[b]J_a\psi-J_a(e^{iF_b}\psi)\|\longrightarrow0,\qquad
 F_b(h)=\int d^3x\sum_{i\text{ cyclic}} b_i(x)\cdot(e_j(x)\times e_k(x)).
\]
For a nonlinear chart use its polar isometry in the same formula.
To prove the statement, sandwich the transport between two synthesized
physical wavefunctions. At \(h'=h+\sqrt a\,v\), each carried pin has
an additional logarithmic overlap \(i a^3 b_i\cdot(e_j\times e_k)
+O(a^{7/2}(1+|v|)+a^4)\) for bounded \(v\). This uses the measured
first moment of the active Gaussian. The side pins are untouched and
already localize both integrations at \(|h-h'|=O(\sqrt a)\). Their
overlaps supply an integrable majorant, so the product yields
\(e^{iF_b(h)}\) in the integral. The two diagonal norms and this mixed
matrix element give convergence in vector norm. Unitarity extends the
result by density. This argument never expands a physical coframe
wavefunction around a single rod value.

For symmetric coframes, translating the physical rods by \(tI\)
changes the exact area polynomial by
\[
 F_b(e+tI)-F_b(e)=\int [t((\operatorname{tr}b)(\operatorname{tr}e)
        -\operatorname{tr}(be))+t^2\operatorname{tr}b] .
\]
Since \(b\mapsto(\operatorname{tr}b)I-b\) is invertible, a finite
translation/boost/undo sequence yields any fixed linear Weyl modulation on
the included physical modes, up to a constant phase. A second
translation exposes the quadratic part by its central difference.
The intermediate translation is an available operation on the rods,
including their homogeneous trace.

An oblique result can be tested with two transverse modes.
Use \(\phi_i=\sqrt2\cos(2\pi x_i)\) and vary the coframe by
\(X\phi_1\operatorname{diag}(0,1,-1)/\sqrt2+
Y\phi_2\operatorname{diag}(1,0,-1)/\sqrt2\).
A single carried boost \(b_3^3=2\theta\phi_1\phi_2\) gives
\(F_b=\theta X Y\). The vacuum on each mode of the positive free
wave Hamiltonian has coframe variance \(1/(4\pi)\) at unit action
quantum. The pulse \(e^{i\theta XY}\) changes the reduced purity of
one mode to \((1+4\theta^2\operatorname{Var}X\operatorname{Var}Y)^{-1/2}\),
equal to \(1/\sqrt2\) at \(\theta=2\pi\). This is a driven nonlinear
phase; its strength is chosen by the applied boost.

For an actual superposition over isotropic physical coframes, the
relative boost-vector error at 16, 64, 256 and 1,024 cells per axis
was \(0.26438,0.13564,0.06825,0.03418\). Homogeneity allows exact
product powers for the cells. For the two crossed modes the measured
phase was \(-0.194873\) at 256 cells per axis against \(-0.194940\).
The executable also integrates the true cross overlaps on the curved
chart \(e=\operatorname{diag}(e^{h/(2\sqrt2)},e^{-h/(2\sqrt2)},1)\).
The construction does not identify an invariant spectral subspace of
the full dynamical parent. A proof for a growing number of interacting
modes would have to control the concentration, the projection and the
local constraint operators simultaneously.
[Physical coframe and boost checks](scripts/tensor_packet_physical_refinement.py)
· [Related work on refinement maps](https://arxiv.org/abs/1311.7565)

### Which microscopic comparison gives one light cone?

Using the coframe overlaps above *also* as the physical time transfer
makes a falsifiable prediction. A short symmetric kernel of width
\(\sqrt a\) with exponent \(-g_{ij}\delta h^i\delta h^j/(2a)\)
has a diffusion generator with principal symbol proportional to
\(g^{ij}p_i p_j\). A smooth positive change of sewing measure or
a scalar normalization changes lower-order terms once the kernel is
locally normalized; the conditional second moment fixes the principal
symbol. Fix the overall time unit by the flat linear wave. In the
determinant-one transverse metric \(Q=\exp(y_+E_++y_\times E_\times)\)
choose the symmetric coframe \(e=Q^{1/2}\) and let \(r=|y|\).
The time metric read by the original rods and the time metric required
by the measured torsion-free spatial stiffness are respectively
\[
 \begin{split}
 g_{\rm rod}&=4\operatorname{tr}(de^Tde)
   =\cosh(r/\sqrt2)\,dr^2+8\sinh^2(r/(2\sqrt2))\,d\theta^2,\\
 g_{\rm shape}&=\operatorname{tr}[(Q^{-1}dQ)^2]
   =dr^2+2\sinh^2(r/\sqrt2)\,d\theta^2 .
 \end{split}
\]
Both have unit radial coefficient at the origin. The first has
Gaussian curvature \(+1/8\) there. In fact the normalized immersion
is \(y\mapsto 2e(y)\) with second fundamental form
\(\delta_{ij}I/4\) at zero, and the Gauss equation gives \(1/8\).
The intrinsic shape curvature of the second is \(-1/2\).
A redefinition of the two wave amplitudes cannot reconcile the time
laws.

For a wave traveling along the third axis the background spatial metric
has \(q_{33}=1\). At \(r=\sqrt2\log 2\) its transverse eigenvalues
are \(2,1/2\), with zero background curvature. The squared speeds
predicted from the two Hessians are \(4/5\) and \(9/8\) for the
radial and angular polarizations. Direct differentiation of the tagged
rod overlap and the spatial Gaussian ground energies gave \(0.799839\)
and \(1.124774\) at spacing \(2\pi/256\). Thus uniform return of rod
centers, even though it encodes the physical wavefunctions, fails as
the nonlinear physical time law in this specified comparison.

There is a microscopic comparison with a different prediction.
Use a centered three-component real Gaussian with unit covariance up
to the fixed normalization in a local orthonormal rod frame. Express
it in common coordinates with precision \(Q\), where \(Q\) is any
symmetric positive unimodular three-metric. Concretely a wavefunction
is \(\pi^{-3/4}\exp(-Y^T QY/2)\). This frame-dependent coupling and the
use of its Born return for time are additional model choices. The
Lebesgue Jacobian is one, so all volume-preserving frame changes act
unitarily on the mark. A Gaussian integral gives
\[
 K(Q,H)=|\langle f_Q,f_H\rangle|^2
       =\det((Q+H)/2)^{-1}.
\]
This kernel is invariant under simultaneous congruence by any
\(L\in SL(3,\mathbb R)\). With \(H=Q^{1/2}e^U Q^{1/2}\), \(U\)
symmetric traceless, one has
\( -\log K=\sum_i\log\cosh(u_i/2)=\operatorname{tr}(U^2)/8+
 O(\|U\|^4)\), where the \(u_i\) are the eigenvalues of \(U\).
The time metric after flat normalization is exactly
\(\operatorname{tr}[(Q^{-1}dQ)^2]\) in all five shape directions.
The comparison generalizes the two-polarization construction of §41.
[Two-dimensional Gaussian return](TENSOR_PACKET_SELF_GRAVITY.md#41-time-evolution-from-vacuum-overlaps-and-a-clock-measurement-for-planar-waves)
· [Covariance geometry of centered Gaussian distributions](https://pmc.ncbi.nlm.nih.gov/articles/PMC7516881/)

The shape conclusion also has a seed-independent symmetry test. Suppose
the microscopic label states transform unitarily under *every*
volume-preserving change of spatial basis, their ray at the identity is
fixed by rotations, and the differentiable overlap metric there is
nonzero. A traceless symmetric tangent matrix transforms as spin two
under the stabilizing \(SO(3)\). Its invariant real inner product is
therefore a positive multiple of \(\operatorname{tr}(UV)\). Transporting
by congruence determines the overlap metric everywhere on the shape
space. Flat wave calibration fixes that single multiple. This only
requires a differentiable equivariant family of states. The explicit
Gaussian verifies existence and supplies the full return kernel.
Global spatial-basis covariance of the *time comparison* is a physical
hypothesis. The laboratory-frame rod overlaps provide an explicit check
of what changes when that hypothesis fails.

One can normalize the full transfer \(K^n\) on
\(SL(3,\mathbb R)/SO(3)\) with its invariant volume precisely for
\(n>2\). In the ordered eigenvalue chamber \(u_1\ge u_2\ge u_3\) the
radial weight is proportional to
\(\prod_{i<j}\sinh((u_i-u_j)/2)\,du_1du_2\), with trace zero.
Indeed diagonalizing \(H\) generates the three angular tangents
\([H,A]\) whose invariant lengths supply these factors.
At large radius the volume grows at most as \(e^{u_1-u_3}\),
and \(K^n\le 8^n e^{-n\sum |u_i|/2}\).
For \(n>2\) the product is integrable. A strip of bounded \(u_2\)
and \(u_1\to\infty\) gives divergence for \(n\le2\).
After normalization the transfer is a positive symmetric Markov
operator. In geodesic normal coordinates its one-step covariance is
\(4I/n+o(1/n)\), with odd moments zero by inversion symmetry. Taylor
expansion on compact smooth tests gives
\(n(T_n-I)\to2\Delta\) locally for the invariant shape metric. The
limit follows by rescaling \(U\) by \(\sqrt n\) and the preceding
exponential tail bounds. Radial integration at \(n=1024\) gives
\(4.00848\) for \(n\) times the variance per orthonormal shape direction.

Combining this candidate clock with the original torsion-free spatial
curvature ports predicts \(\omega^2=k^TQ^{-1}k\) for both wave
polarizations on every constant unimodular background. Transform the
perturbation to the orthonormal frame by congruence. The two shape
kinetic norms become the Euclidean TT norms and the wave covector
becomes \(Q^{-1/2}k\). The rotational curvature Hessian transforms
by spatial covariance in its smooth limit. For a nondiagonal background
the executable checked the full five-by-five time metric and evaluated
the mixed spatial Hessian of two polarizations at \(k=(1,-1,1)\).
At spacing \(2\pi/192\) the squared frequencies were \(2.502162\)
and \(2.502162\), compared with \(2.502628\) from the inverse metric.
This derives the common cone for the specified shape clock on these
backgrounds. This calculation fixes the shape response. The next subsection tests the
independent signed volume response.
[Direct cone and full transfer checks](scripts/tensor_packet_shape_speeds.py)

### The signed volume channel can be calibrated independently

The homogeneous boost ports give an independent way to choose the
orientation and the clock rate for volume in this transfer model.
Write \(v=\sqrt{\det q}\), \(\tau=\log v\) and
\(q=v^{2/3}Q\), \(\det Q=1\). In the canonical normalization measured
by the temporal Berry form, set \(A=q^{1/2}\pi q^{1/2}=
P+\tfrac12p_\tau I\) with \(P\) traceless. Then
\(p_\tau=2\operatorname{tr}(A)/3\) follows from \(\pi:dq\).
Multiplying the unit-lapse measurement by \(v\) implements a densitized
lapse; choose the sign giving positive wave energy. For homogeneous
boosts the cyclic commutators in the spatial plaquettes give
\[
  -v H_{\rm port}=2\operatorname{tr}A^2-(\operatorname{tr}A)^2
     =2\operatorname{tr}P^2-\tfrac34p_\tau^2
\]
in the smooth-spacing limit. This uses the canonical boost restriction
of the port calculation. A positive Markov return by itself has a
nonnegative kinetic symbol and cannot reproduce this sign for volume.

Consider instead comparing the unoriented shape clock with a *separate*
volume clock by taking the difference of their two positive generators.
Give the volume clock the same centered three-component mark with
precision \(e^{2\tau/3}I\). Its Born return is
\(\operatorname{sech}^3((\tau'-\tau)/3)\). If there are \(m\) volume
marks per shape mark, the normalized volume kernel after \(n\) copies
is proportional to \(\operatorname{sech}^{3mn}(\delta\tau/3)\).
Its scaled covariance is \(n\mathbb E[(\delta\tau)^2]\to3/m\).
The independently measured negative coefficient selects the relative
minus sign and \(m=2\) within this same-rate family. For one site the
densitized differential expression is consequently
\[
   -2\hbar^2\Delta_{SL(3)/SO(3)}+\tfrac34\hbar^2\partial_\tau^2 .
\]
This is the full homogeneous volume and shape kinetic expression in the
chosen Markov normalization. The two factors act on different variables.
On positive shape spectral values \(-\Delta=\lambda>0\) its group
average has log-volume frequencies \(\pm\sqrt{8\lambda/3}\).
The normalization of the Markov generators fixes their additive
constant. A different measure or ordering before densitizing can shift
the constraint, as in the Gram-current model of the clock derivation.
At 1,024 copies the direct volume integral gives diffusion coefficient
\(0.750122\). The port script checks pure trace, pure traceless
and mixed boost data at a nondiagonal metric.
[Independent signed calibration](scripts/tensor_packet_shape_speeds.py)
· [Ordering dependence in the Gram-current model](GRAVITY_FROM_CLOCK_CONSTRAINTS.md)

There is a finite-spatial-mesh operator test for extending this relative
clock. On a product of site shape and scale spaces use signed inverse
kinetic tensor \(g^{AB}\) and invariant product density \(\mu\) from the
two returns. Take the site kinetic term to be
\(-\hbar^2\mu^{-1}\partial_A(\mu g^{AB}\partial_B)\). For an added
multiplication potential \(V[n]\) linear in the densitized lapse
values, write \(H[n]=\sum_x n_x K_x+V[n]\).
On smooth compact tests the exact commutator divided by \(i\hbar\) is
\(-i\hbar(X\cdot\partial+\tfrac12\operatorname{div}_\mu X)\), where
\[
 X_x^A=2g_x^{AB}\big(m_x\partial_{xB}V[n]-n_x\partial_{xB}V[m]\big).
\]
The two local kinetic sums commute, and the product rule gives the
displayed result from the two mixed commutators. This identifies the
actual operator to control as the spatial cutoff increases. It does not
establish convergence of its divergence or the interacting physical
domain. The relative clock construction prescribes an orientation and
fits its rate to an independent microscopic response. A dynamical
selection of both clocks and their coupling to the full local
constraints remains open.

### Removing the mode cutoff changes the status of the area pulse

There is an ultraviolet test of the physical coframe identification
itself. On a \(2\pi\)-periodic three-torus use normalized spatial
average, unit action quantum, and ordinary free TT Fock quantization
around the flat datum. Take the microscopic boost profile \(b=\beta I\).
For a symmetric TT perturbation \(h\),
\[
 \operatorname{tr}\operatorname{cof}(I+h)
       =3-\tfrac12\operatorname{tr}(h^2)
\]
exactly. Thus the actual boost phase derived above sends *all* the
retained real orthonormal coframe modes \(X_j\) through the same
instantaneous pulse \(\exp[-i\beta\sum_j X_j^2/2]\), up to an overall
phase. In these coframe coordinates the positive free wave energy is
\((P_j^2+|k_j|^2X_j^2)/2\). Conjugation sends \(P_j\) to
\(P_j-\beta X_j\); its anomalous Bogoliubov coefficient has squared
modulus \(n_j=\beta^2/(4|k_j|^2)\).

At cutoff \(0<|k|\le L\), the two polarizations and the real standing
waves give two oscillators per integer wave vector when counted over the
whole punctured ball. Consequently the expected number in the kicked
vacuum is \(2\pi\beta^2 L+o(L)\) and minus the logarithm of its vacuum
probability is \(\pi\beta^2 L+o(L)\). These follow by radial lattice
sums, since each real oscillator contributes \(n_j\) to the first and
\(\log(1+n_j)/2\) to the second. The overlap from adding the shell
between \(L\) and \(2L\) tends to zero even in absolute value. Hence
a choice of vacuum phase, including normal ordering of the generator,
cannot yield a strong vacuum-vector limit for this sharp operation.
This conclusion concerns the standard radiative Fock representation.
It obstructs one concrete use of a uniform instantaneous clock pulse
when passing from a fixed set of modes to arbitrarily fine resolution.

A finite-duration use of the same cofactor reading admits a different
limit. While the *free* waves evolve, apply the boost with programmed
rate \(\beta\operatorname{sech}^2(t/T)/(2T)\), \(\beta,T>0\).
In the ordered continuum calculation this gives the mode equation
\[
 \ddot X+[\omega^2+\beta\operatorname{sech}^2(t/T)/(2T)]X=0 .
\]
Put \(\nu(\nu+1)=\beta T/2\), \(y=(1+\tanh(t/T))/2\). The incoming
unit-amplitude positive-frequency solution is
\(e^{-i\omega t}\,{}_2F_1(-\nu,1+\nu;1-i\omega T;y)\).
The connection formula at \(y=1\) gives the outgoing
negative-frequency coefficient
\[
 B(\omega)=\frac{\Gamma(1-i\omega T)\Gamma(i\omega T)}
                   {\Gamma(-\nu)\Gamma(1+\nu)}
           =i\frac{\sin(\pi\nu)}{\sinh(\pi\omega T)} .
\]
Its exponential decay gives finite particle number and energy summed
over all three-dimensional modes at any fixed duration. The corresponding
free-field scattering transformation is unitarily implementable, up to
a vacuum phase. For \(\beta T,\omega T\ll1\) its amplitude approaches
the low-frequency instantaneous result. At \(T=4/\beta\) it preserves
the vacuum exactly and produces a frequency-dependent phase on
excitations. The smooth drive changes the physical operation. Direct
integration of the mode equation checks both cases. The proof uses
prescribed time-dependent boosts and the free propagation between
them. It leaves the interacting, fluctuating-lapse problem open.
[Mode sums and independent scattering calculation](scripts/tensor_packet_physical_refinement.py)
· [Exact transmission of the hyperbolic potential](https://link.springer.com/article/10.1140/epjc/s10052-026-16228-4)

## Selecting the spatial spin connection with a quantum ground state

The preceding spatial tests used a prescribed torsion-free connection. A local
positive Hamiltonian can select it from the signed spatial plaquette energies.
Here the three rods at each vertex supply a smooth oriented coframe
\(e_{iA}\), with \(v=\det e>0\) and \(q=ee^T\). Work on a periodic spatial
box in a fixed time gauge. Use the outgoing link
\(g_i(x)=\exp[-ia\,r_i(x)\cdot\sigma/2]\), with nine real rotation control
coordinates per vertex. These coordinates range over the Lie algebra. The
plaquette reads their compact group exponentials.

**Two derivatives of the port energy.** Use the negative of the three signed
lowest port levels, with the fronts based at the outgoing-link vertex. At
unit lapse, displace the individual rotation controls at the identity. The
first derivative of the integrated density gives \(J\). For a second
measurement, displace the two copies of each link direction in a single
plaquette equally. The Hessian of that local density gives \(M\). In the
normalization of the spatial wave Hamiltonian the two readings are
\[
 J_{iA}=\epsilon_{ijk}D_j^-e_{kA},\qquad
 M_{iA,jB}=\epsilon_{ijk}\epsilon_{ABC}e_{kC},\qquad
 D^-_j f(x)=[f(x)-f(x-a\hat j)]/a .
\]
The first formula follows by summing the oriented linear link differences
by parts. The quadratic term in the second experiment is
\(\sum_{\rm cyc} e_k\cdot(r_i\times r_j)=r^TMr/2\).
The two derivatives refer to different perturbations. A finite difference
of the actual port eigenvalues on a periodic array tests each one.

At \(e=I\), \(Mr=(\operatorname{tr}r)I-r^T\). The eigenvalues are \(2\)
on the trace, \(-1\) on the five traceless symmetric matrices, and \(+1\)
on the three antisymmetric matrices. Substituting \(r=e\bar r\) in the
quadratic form at general \(e\) gives \(v\,\bar r^TM(I)\bar r\). Thus there
are four positive and five negative eigenvalues and \(\det M=-2v^3\).
Their absolute values have a positive lower bound on every compact
nondegenerate coframe chart.

**Positive quantum dynamics.** Attach nine fermionic modes \(c_\alpha\)
at each vertex, with the usual canonical anticommutators. For fixed
\(\hbar,\lambda>0\) use the affine measured force in the local supercharge
\[
 Q=\sum_\alpha c_\alpha^\dagger
       [\hbar\partial_{r_\alpha}+\lambda(Mr+J)_\alpha],
 \qquad H_{\rm pin}=(Q^\dagger Q+QQ^\dagger)/2 .
\]
The symmetry of \(M\) gives \(Q^2=0\). In an eigenmode with eigenvalue \(d\)
the Hamiltonian is a translated oscillator of frequency \(\lambda|d|\)
plus \(\lambda\hbar d(c^\dagger c-1/2)\). Occupying precisely the five
negative directions gives one zero-energy ground state at each vertex.
Its gap, mean and bosonic position covariance are
\[
 \Delta=\lambda\hbar\min|d|,\qquad r_*=-M^{-1}J,\qquad
 \Sigma=\frac{\hbar}{2\lambda}|M|^{-1}.
\]
The equation for the mean is exactly the spatial dual of
\(D^-_j e_k-D^-_k e_j+r_{*j}\times e_k-r_{*k}\times e_j=0\).
In the smooth limit this is Cartan's torsion-free equation. Invertibility
of \(M\) gives the unique Levi-Civita spin connection. For a fixed smooth
coframe the mean and its first derivatives converge with error \(O(a)\).
The Hamiltonian takes the two port derivatives as input. Its ground state
selects the value of the rotation control. This is an added microscopic
interaction with a fixed stencil and a fixed choice of rotation chart.
The positive square uses the supersymmetric oscillator construction.
[Witten, *Supersymmetry and Morse theory*](https://doi.org/10.4310/jdg/1214437492)

**Curvature at fixed Planck constant.** Select the connection once at unit
lapse. Then read the three actual compact plaquettes with any smooth lapse
\(N\). For an oriented \(ij\) plaquette let \(t_1,\ldots,t_4\) be its signed
link coefficients, in order. With the above sign convention, its contribution
to the density through order one is
\[
 \frac{N}{a} e_k\cdot\sum_{\ell=1}^4 t_\ell+
 \frac N2 e_k\cdot\sum_{\ell<m}t_\ell\times t_m .
\]
This follows by expanding the SU(2) product through degree two and then
the exact signed port level. The remainder is \(O(a)\) in \(L^2\) of the
conditional vacuum, uniformly on compact smooth coframe families. Indeed,
unitary exponential Taylor remainders are bounded by powers of the link
norms, the port return is smooth on the compact group, and the Gaussian
moments are uniformly bounded. Each vertex has an independent oscillator
vacuum. Of the four links only the first and last share a vertex. The
resulting shift in the mean density is
\[
 -\frac N2\sum_{\rm cyc}e_k\cdot
       \mathbb E[\delta r_i\times\delta r_j]
   =-\frac N4\operatorname{tr}(M\Sigma)
   =\frac{N\hbar}{8\lambda}.
\]
This finite bias belongs to the curvature readout. The ground energy of the
positive pin is exactly zero. Measuring the readout on the flat coframe
therefore supplies one calibration, independent of the coframe used next.
With \(V_a[N]\) denoting the sum of signed port energies, the result is
\[
 \mathbb E V_a[N] - \frac{\hbar}{8\lambda}a^3\sum_x N(x)
       =-\frac12\int N\sqrt{\det q}\,R^{(3)}[q]\,d^3x+O(a),
 \qquad \operatorname{Var} V_a[N]=O(a^3).
\]
For the variance estimate first sum the \(1/a\) term by parts. Its
coefficients become bounded differences of \(Ne_k\). The centered
integrated density is now \(a^3\) times a sum of local random variables
with uniformly bounded second moments and a bounded number of overlapping
stencils per vertex. This yields the stated variance bound. The estimate
concerns the spatially smeared observable at fixed smooth geometry.
For finite smooth coframe variations the same mean expansion can be
differentiated using common standard Gaussian coordinates. The matrix
function \(|M|^{-1/2}\) is smooth on the gapped chart.

For a unit torus with constant tilted coframe and a varying lapse, a separate
check samples 48 entire periodic vacuum configurations at each resolution.
The standard deviations at \(8^3,16^3,32^3\) sites are \(0.06378,0.02297,
0.00739\). Multiplying by the square root of the site count gives \(1.44,
1.47,1.34\), consistent with the variance estimate including shared links.

At fixed mesh the same estimate applies to a superposition of smooth
coframes. Let \(I_a\psi(e)=\psi(e)\chi_{a,e}\) attach the normalized
conditional product vacuum and restrict \(e\) to a uniformly regular,
bounded smooth family. In any direct integral over that family, integrating
the conditional mean-square error yields
\(\|(V_a^{\mathrm{cal}}[N] I_a-I_a V[N])\psi\|
\le C(a+a^{3/2})\|\psi\|\), with \(V[N]=-\int N\sqrt q R/2\).
This controls the action of the curvature multiplication observable. It
leaves open how bare time derivatives act on the changing vacuum line.

**Using fluctuating rod data.** The coframe and its spatial derivatives can
also be read from the original side-port tags. This extension assumes the
smooth coframe is encoded in the mean rods, and uses separate independent
reference registers for those readings in the same spatial frame. On a unit
periodic box let \(B_y\) be the active tag of probability \(w=a^2\) and
\(Z_y\) the observed rod after dividing out its known \(\sqrt2\)
normalization. Its conditional mean given the tag is \(e(y)\) and its
conditional second moment is bounded on the chosen chart. For each rod
family use a smooth compactly supported kernel of mass one and set
\[
 \widehat e(x)=a^3\sum_y K_\ell(x-y)B_yZ_y/w,\qquad
 K_\ell(x)=\ell^{-3}K(x/\ell).
\]
The normalization is deterministic. Centering the independent data kills
every covariance between different \(y\). For any derivative \(\partial^\alpha\)
of order \(m\) this gives
\[
 \mathbb E\|\partial^\alpha(\widehat e-\mathbb E\widehat e)\|_2^2
 =a^6\sum_y\operatorname{Var}(B_y Z_y/w)\,
                       \|\partial^\alpha K_\ell\|_2^2
 \le C_m a\,\ell^{-3-2m}
\]
componentwise. Choose \(\ell=a^\nu,\ 0<\nu<1/13\). The estimate through
\(m=5\) and \(H^5(\mathbb T^3)\hookrightarrow C^3\) give uniform convergence
of the centered error in \(C^3\) in probability. The mean also converges in
\(C^3\). Through derivative order three its Riemann-sum error is at most
\(C a\ell^{-4}\), and convolution with \(K_\ell\) approximates the smooth
coframe in \(C^3\). Thus with probability tending to one the measured
coframe remains uniformly regular and its first three derivatives are
bounded. Conditioning the rotation pins on that coframe gives the same
smeared-curvature limit in probability, by the uniform mean and variance
estimates and continuity of the classical curvature. This extension uses a
shrinking physical measurement radius and assumes independent tagged rods
with the given mean. It does not establish the dynamics of those means.

**Can these same rotations supply the time dynamics?** Around a flat coframe
take a conformal trajectory \(e_i{}^A=\exp(s)\delta_i{}^A\), with
\(s=0\) and \(\dot s=u\) at the instant of the test. The width of each
oscillator has logarithmic derivative \(u\). The derivative of its center is
\(-\epsilon_{ijA}D^-_ju\) in matrix coordinates. This lies entirely in
the antisymmetric eigenspace, with squared norm \(2|D^-u|^2\).
The occupied fermion subspace is constant on this trajectory. The resulting
ground-state fidelity susceptibility per vertex is
\[
 g_{\mathrm{vac}}(u,u)=\tfrac98 u^2+
                       \tfrac{\lambda}{\hbar}|D^-u|^2 .
\]
A dynamical test weights each excited component by the inverse energy gap.
For slow driving of a nondegenerate ground state, eliminating the excited
amplitudes to second order gives the kinetic contribution
\(\hbar^2\sum_{n>0}|\langle n|\dot 0\rangle|^2/(E_n-E_0)\) to the
effective real-time Lagrangian. This follows by completing the square in
each excited amplitude in the time-dependent variational action.
A width change populates the second oscillator level of each of the nine
modes with squared derivative \(u^2/8\). Their gaps are
\(2\lambda\hbar|d_\alpha|\) and \(\sum_\alpha |d_\alpha|^{-1}=17/2\).
A center change populates the first level, at gap \(\lambda\hbar\) in the
antisymmetric sector. In the unit rotor-mass normalization of the pin,
\[
 \mathcal L_{\mathrm{induced}}^{(2)}[u]
   =\frac{17\hbar}{32\lambda}u^2+|D^-u|^2 \quad\text{per vertex}.
\]
Direct oscillator spectral sums reproduce both expressions. Even a
spatially uniform volume motion has **positive** induced inertia.
The ADM kinetic form with positive shear propagation requires a negative
trace direction. Thus adiabatic elimination of these stable rotations
alone fails that sign test for every positive gain. A time generator acting
on the remaining degrees of freedom would have to supply the missing
signed dynamics.

**Curved coframe and two clock readings.** The independent reference metric
in the calculation is \(q=e^{2s}E_0E_0^T\), for a constant non-diagonal
\(E_0\), a nonconstant \(s\), and a spatially varying internal rotation of
the rods. In the analytic reference, \(-\sqrt q R/2\) equals
\(\det(E_0)e^s(2\Delta_0s+|\nabla s|_0^2)\). Four independently scrambled
quadrature rules at \(a=2\pi/256\) give mean-link error \(-0.00000385\)
against the lapse-weighted mean curvature \(-0.112285\). The measured
fluctuation correction differs from the predicted bias by \(0.000032\)
with estimated integration error \(0.000165\).

For two lapse functions \(N,L\), take a trace probe \(F=fq^{-1}\) frozen
at the test background with \(f/v=L-N\). Use the candidate kinetic
Hessian \(\mathcal K_qF=(4qFq-2q\,\operatorname{tr}(qF))/v\).
The port response is
\(dV[N](L\mathcal K_qF)-dV[L](N\mathcal K_qF)\).
Spatial displacement predicts \(-2\int v\,\xi\cdot\nabla(f/v)\), where
\(\xi=q^{-1}(N\,dL-L\,dN)\). At \(a=2\pi/512\) the respective means
are \(-0.314927\) and \(-0.315275\), with paired integration error
\(0.000021\). This probes the selected connection and its variation.
It assumes the stated kinetic Hessian. The joint interacting time evolution,
its common physical domain and its lapse commutator remain to be derived.
The rotational pin covers the spatial, smooth, nondegenerate coframe sector.
[Port spectra, shared-link fluctuations, and two-lapse test](scripts/tensor_packet_rotation_force.py)
· [Time-generator orientation and the regulated commutator](GRAVITY_FROM_CLOCK_CONSTRAINTS.md#21-which-time-metric-does-a-spatially-varying-quantum-clock-select)
· [Rod-frame exchange measurement](PACKET_RELATIONAL_FRAME.md)

## A quantum time generator from cofactor translations and two Lorentz boosts

The spatial packet measures the commutator of Lorentz boosts. The temporal
packet supplies its conjugate area through the measured phase \(F_b=b:E\),
where the rows of \(E=\operatorname{cof}e\) are \(e_j\times e_k\) in cyclic
order. Couple a boost to a translation of that same area coordinate.
This yields a signed quantum kinetic operator on a wavefunction, including
all five homogeneous shapes. It requires one new momentum-dependent link
interaction. There is no separately adjusted volume susceptibility.

**Specific microscopic operation.** Work at one collective spatial cell
in fixed reference units and fixed action quantum \(\hbar>0\). Start with
area wavefunctions in Lebesgue measure. On a regular framed chart the rod
coordinates and area coordinates are related by
\(e=\sqrt{\det E}\,E^{-T}\). Transform their wavefunctions as half-densities.
The physical rod registers described above allow such a reversible change
of the measured coordinates and retention of the residual registers. For
the explicit Fourier regulator allow the nine translation coordinates to
range over \(\mathbb R^9\), extending tests supported inside \(GL^+(3)\)
by zero. This auxiliary register realizes complete translations. A single
microscopic cell with prescribed rod labels does not already have those
translations as a physical Hamiltonian.

Let \(p_{iA}=-i\hbar\partial/\partial E_{iA}\). In the joint Fourier
representation of these commuting operators, the link along \(i\) acts on
the original Gaussian Lorentz-packet space by
\[
 U_i(\epsilon)(p)=T\big(\exp[\epsilon p_i\cdot\sigma/2]\big).
\]
The spinor matrix is noncompact, and its pullback \(T\) is unitary on
\(L^2(M_2(\mathbb C))\). Each single-axis version is equivalently a
translation of one area coordinate controlled by the spectral value of
the actual packet boost generator. Their product approximates the
three-component link by the ordinary product formula in each Fourier
fiber. The temporal phase normalizes area momentum. Coupling that
momentum to the link and choosing a common clock unit are inputs. Form the
oriented return \(U_iU_jU_i^\dagger U_j^\dagger\).
Here \(\epsilon\) is the dimensionless boost step. The spatial mesh spacing
will be denoted \(a\) when it is varied separately.

Use the packet with first rod \(u=nI\) for constant densitized lapse \(n\)
and second spatial rod \(g m_k\), where
\[
 m_k=(\operatorname{cof}E)_k=E_i\times E_j=v e_k,\qquad
 v=\det e=\sqrt{\det E}.
\]
Thus the densitized rod can be built from two measured area vectors, even
off the regular chart. The signed return differentiated at \(g=0\)
has an exact operator ordering. Write \(f_0\) for the Gaussian with real
center \(u\) and zero momentum and \(z_C=(-i\sigma_C,Z)\). Let \(W(p)\)
denote the ordinary spinor boost commutator. Its pullback is real on real
functions. Define the bounded real Fourier multipliers
\[
 F_{ij,C,\epsilon}(p)=\epsilon^{-2}
 \big[\langle f_0,T(W(p))z_C f_0\rangle
       -\langle z_C f_0,T(W(p))f_0\rangle\big].
\]
The packet with nonzero second rod is
\(\exp[i g\sum_C m_{kC}(E)z_C]f_0\). Differentiating the *ket and bra*
of the signed imaginary return gives exactly
\(-\tfrac12\sum_{ijk,C}\{m_{kC},F_{ij,C,\epsilon}(p)\}\), summing cyclic
triples only. The first nonvanishing term in the spinor commutator is
\(+i\epsilon^2(p_i\times p_j)\cdot\sigma/2\). The real Gaussian moment
therefore gives \(F_{ij,C,\epsilon}\to n(p_i\times p_j)_C\).
Both the temporal phase and this sign are measured by the packet.

**A finite, gapped implementation.** The derivative can also be realized
in the limit using four tagged alternatives of one conditional ground
state. Give the alternatives gains \(g=(1,-1,2,-2)\), signed weights
\(c=(2/3,-2/3,-1/12,1/12)\), and active probabilities
\(|c|/\sum|c|\). The sign selects the orientation of the loop. Include
the three choices of cyclic pair with equal weight; the overall rate simply
undoes these probability normalizations. An arbitrary common gain \(h>0\)
can be used with \(g\mapsto hg,\ c\mapsto c/h\). These coefficients extract
the linear part of every cubic polynomial, independently of its coefficients.
To see why this suffices, expand the loop through second order in \(\epsilon\)
on a smooth compact wavefunction times its Gaussian. Its surviving generator
contains two \(p\) derivatives and one first-order packet rotation. Pulling
these derivatives through the rod phase makes a polynomial in \(g\) of
degree at most three. The expansion remainder is \(O(\epsilon^3)\) on
these fixed vectors before division by \(\epsilon^2\). Each unitary factor
can be expanded on the finite list of fixed differentiated Schwartz vectors;
a bound on a boosted Gaussian at all Fourier momenta is unnecessary.

One can take the true lower band of this joint Hamiltonian. For the
projector \(P\) onto the coherent superposition of the inactive state
and all alternatives, use tag weight \(w=\epsilon^2\), pin gap
\(\Delta=\epsilon^{-4}\), and the usual oriented hop
\((UP-PU^\dagger)/(2i\epsilon)\). The hop on \(P\) has norm at most
\(w/\epsilon\), and its off-diagonal block has norm at most
\(\sqrt w/\epsilon\), since \(U-I\) vanishes on the inactive tag.
There is no hop within \(1-P\). Block elimination across this gap
changes the Hamiltonian on the lower band, in the polar identification
with \(P\), by \(O(\epsilon^4)\) in norm. Dividing by \(\epsilon^3\) to
read the signed density leaves \(O(\epsilon)\). The bound is uniform
in the area wavefunction at fixed gains. The energy correction and the
probability of a fast excitation are different quantities.

The continuum weak-rod response is consequently the Jordan-ordered
differential operator
\[
 K[n]=-\frac n2 \sum_{(i,j,k)\ {\rm cyclic}}\sum_C
       \{(\operatorname{cof}E)_{kC},(p_i\times p_j)_C\}.
\]
Its principal symbol is \(-n e_2(bE^T)\), where \(b\) is the area
momentum and \(e_2(B)=[(\operatorname{tr}B)^2-\operatorname{tr}B^2]/2\).
For a phase of the spatial metric with momentum \(\pi\), differentiate
\(q=(\det E)(EE^T)^{-1}\) along \(\delta E=XE\). This gives
\(bE^T=\operatorname{tr}(q\pi)I-2q\pi\). Hence \(K/n\) has symbol
\(2\operatorname{tr}(q\pi q\pi)-(\operatorname{tr}q\pi)^2\) throughout
the regular chart. No off-shell deformation algebra entered this step.

**Ordering and unitary homogeneous evolution.** For Lebesgue half-densities
put \(L_{ij}=\sum_A E_{iA}\partial_{jA}\),
\(\widetilde L_{ij}=L_{ij}+3\delta_{ij}/2\),
\(\widetilde D=\sum_i\widetilde L_{ii}\) and
\(\widetilde C=\sum_{ij}\widetilde L_{ij}\widetilde L_{ji}\).
Expanding the Jordan products gives
\[
 K[1]/\hbar^2=(\widetilde D^2-\widetilde C)/2+9/4.
\]
For example, the principal coefficients are
\(D^{iA,jB}=(E_{iA}E_{jB}-E_{iB}E_{jA})/2\);
their single divergence is \(2E_{jB}\) and their double divergence is 18.
In Haar measure \(dE/|\det E|^3\) the tildes become ordinary left
generators. Restrict to states invariant under right internal rotations,
write \(\tau=\log v,\ Q=v^{-2/3}q\), and use the shape metric
\(\operatorname{tr}[(Q^{-1}dQ)^2]\).
Then \(D=(3/2)\partial_\tau\), and \(C-D^2/3=4\Delta_Q\).
For the latter identity evaluate the left generators at the unit shape.
A symmetric traceless infinitesimal left multiplication changes its
normalized Gram matrix by twice the corresponding strain. Invariance
extends the identity to every shape. The result is
\[
 K[1]=\hbar^2\big[-2\Delta_Q+\tfrac34\partial_\tau^2+\tfrac94\big].
\]
The invariant shape Laplacian and the log-volume Laplacian act on separate
complete factors. Their self-adjoint difference is defined by joint
spectral calculus and has the product of the compact smooth cores as a
core (first truncate each spectral variable, then approximate in both
graph norms). The finite lower-band generators converge there in the
area chart, hence in strong resolvent sense after restriction to the
positive-determinant rotation-invariant sector. Finite-cutoff restriction
to that sector may be implemented by compression. This gives unitary
homogeneous propagation at fixed \(\hbar\). It prescribes how to control
the boosts and which signed return to use. The distinct flag encoding
in the same packet has the same derivative coefficients and a different
constant. The two zero-constraint conditions can therefore differ.

There is a distinct prediction if the experiment uses the original
proper-lapse spatial rod \(e_k\) directly. Write \(f=v^{-1/2}\). On a
regular chart the same weak-rod measurement gives the Jordan expression
with coefficients \(f^2D\). If \(L(D)=\partial_\alpha(D^{\alpha\beta}
\partial_\beta)+\partial_\alpha\partial_\beta D^{\alpha\beta}/2\),
the product rule gives
\[
 L(f^2D)-fL(D)f=D^{\alpha\beta}f_{,\alpha}f_{,\beta}
       +f(\partial_\alpha D^{\alpha\beta})f_{,\beta}
       =-\frac{21}{16}f^2 .
\]
Indeed \(f=(\det E)^{-1/4}\); the first term is \(3f^2/16\) and the
second is \(-3f^2/2\). Thus the proper-lapse port has interior expression
\(v^{-1/2}\hbar^2[-2\Delta_Q+3\partial_\tau^2/4+15/16]v^{-1/2}\).
Direct differences in the unscaled rods give this shift on both volume
and shear probes. Using the measured lapse rod and sandwiching a measured
densitized clock are two physically distinguishable operations at fixed
action quantum. This calculation selects neither a zero-volume
self-adjoint domain nor a preferred microscopic subdivision.

On a nondiagonal coframe the measured pure-volume, pure-shear and mixed
kinetic values at step \(0.04\) were \(-0.388835,1.210819,0.821890\).
The independently differentiated metric targets were \(-0.3888,1.2104,
0.8216\). On a complex Fourier Gaussian in nine area momenta the error
in the generator at a fixed Fourier point fell from \(0.1211\) to
\(0.00210\) over an eightfold reduction of the step at \(\hbar=0.7\).
A separate finite two-coordinate register calculation used the exact
overlaps between different coframes, all four oriented alternatives, and
the true low spectral subspace of the resulting 50-dimensional coupled
block. Its relative operator error fell from \(10.8\%\) at step \(0.36\)
to \(0.523\%\) at step \(0.09\). These are distinct tests of a quantum
wavefunction and a finite-dimensional band.

### Complete rod flows give a kinetic operator without an additive shift

There is a simpler homogeneous implementation on the regular physical
coframe itself. It uses exactly the linear transformations of the nine
measured rods. If \(E\mapsto G E\), the corresponding operation on the
rods is \(e\mapsto\sqrt{\det G}\,G^{-T}e\). Every \(G\in GL^+(3)\) in a
one-parameter subgroup preserves positive volume for all parameter
values. On encoded measured wavefunctions perform these operations with
their unitary half-density Jacobians. Their nine self-adjoint generators
in the area representation are
\[
 J_{iA}=-i\hbar\widetilde L_{Ai}
       =-i\hbar\big(E_A\cdot\partial_{E_i}+3\delta_{Ai}/2\big).
\]
The index \(A\) here labels a row in the reference triad. It identifies
the generators that control the three packet boost axes. Such
area-linear controls are complete; implementing this version requires
no auxiliary translation through negative determinant. It still requires
physically coupling the rod transformation to the packet boost.

For each link \(i\) take an ordered product of three elementary unitaries
\(\exp[-i\epsilon J_{iA}\otimes B_A]\), with \(B_A=i\,dT(\sigma_A/2)\).
Each product in an exponent is self-adjoint on its natural spectral
domain because the two factors act on different spaces. Use its inverse
for the reverse link. Through second order the oriented loop depends only
on the commutator of the two sums. In this calculation
\[
 [J\otimes B,J'\otimes B']
 =\tfrac12\{J,J'\}\otimes[B,B']
  +\tfrac12[J,J']\otimes\{B,B'\}.
\]
The second term matters: the rod transformations genuinely fail to
commute. Read the part odd under reversal of the spatial packet rod,
using two equally weighted opposite returns with the same gap. Complex
conjugation sends \(f_{u,v}\) to \(f_{u,-v}\) and \(B_A\) to \(-B_A\).
It makes the real expectation of \(\{B_A,B_B\}\) even in \(v\), killing
the second term exactly at order two. The native boost commutator
\([B_A,B_B]=-i\epsilon_{ABC}J_C^{\rm rot}\) has odd rotation expectation
\(n\delta_{kC}\) for the \(k\)th reference rod. All packet rods can be
held fixed during the kinetic read. Contraction of the two alternating
symbols then gives
\[
 K_{\rm flow}[1]=-\tfrac12\sum_{(i,j,k)\ {\rm cyclic}}\sum_{AB}
            \epsilon_{ABk}\{J_{iA},J_{jB}\}
   =\tfrac{\hbar^2}{2}(\widetilde D^2-\widetilde C)
   =\hbar^2\big[-2\Delta_Q+\tfrac34\partial_\tau^2\big].
\]
The two-rail pin has the same gap and lower-band estimate as the
four-gain pin. Its generator converges on compact smooth half-densities
by the same vector expansion; the elementary generators are linear
vector fields in both registers. On rotation-invariant states the
spectral argument above then gives strong resolvent convergence without
a configuration boundary crossing. There is no volume or shape copy
count and no imposed lapse bracket in this calculation. The choice to
apply the rod flows coherently and to take the odd return is an extra
microscopic interaction. Terms independent of configuration cancel here
by the measured construction.

A finite test compressed two different noncommuting rod shears to nine
oscillator states while keeping the **actual** Gaussian boost returns
for every spectral history. At step \(0.075\) the odd part differed
from the symmetrized kinetic operator by \(1.12\%\) in operator norm,
relative to the target. With the same boost axis on both links the
Lorentz curvature term vanishes, but the additional even term has norm
\(0.8261\) at step \(0.0375\), in agreement with the boost variance times
the rod commutator to \(0.18\%\). Independent exact rod-flow differences
on a volume probe and a mixed shear probe gave \(-1.38719983\) and
\(-4.72053312\), against \(-1.38720000\) and \(-4.72053333\).

In the same normalization the three densitized homogeneous models give
shifts \(0\) (linear rod flows), \(+9\hbar^2/4\) (cofactor-translation
response) and \(-\hbar^2\) (flag encoding). At fixed homogeneous lapse a
constant changes only a common time-evolution phase. It shifts the
spectral subspace selected by a zero Hamiltonian constraint. The
agreement on the derivative terms is therefore more robust than any
claim so far about that physical subspace.

**Combining rotations and boosts.** The order of operations matters even
at flat geometry. Consider the spatial rotation pin of the preceding
section, with unit rotor mass, gain \(\lambda\), and bare area translations
differentiating its conditional vacuum. The quadratic boost generator then
has a scalar contribution \(-\hbar^2 D^{\alpha\beta}
\langle\partial_\alpha\chi|(1-P)|\partial_\beta\chi\rangle\).
The sign comes from the principal symbol \(-D^{\alpha\beta}p_\alpha
p_\beta\). The rotation vacuum can be chosen real on a small chart.
For constant \(e=sI\), the part arising from spatial derivatives of the
oscillator center is exactly \(+2\lambda\hbar s/a^2\) per measured site
in these collective canonical units. To verify it at \(s=1\), a change
\(Y\) in one area matrix changes \(e\) by
\(U(Y)=(\operatorname{tr}Y)I/2-Y^T\). For each affected pin the variation
in \(aJ\) is \(B(w)Y=\epsilon_{ijk}w_jU(Y)_{kA}\), with stencil weights
\(w=(1,1,1),-\hat1,-\hat2,-\hat3\). Here \(D=M(I)/2\) and
\(|M(I)|^{-1}=I_9-\mathrm{vec}(I)\mathrm{vec}(I)^T/6\).
Contracting gives
\(\operatorname{tr}[D B(w)^T|M(I)|^{-1}B(w)]=-2|w|^2/3\).
The covariance formula for a displaced ground state multiplies this by
\(-\hbar\lambda/(2a^2)\); the four weights have total squared norm six.
Under \(e\mapsto se\) the area derivative of the coframe scales as
\(s^{-1}\), the inverse absolute mass as \(s^{-1}\), and the densitized
readout rod as \(s^4\). This gives the stated linear dependence on \(s\).
The width and fermionic derivatives carry no \(a^{-2}\) on constant
data. A single flat-energy subtraction leaves a divergent difference
between two uniformly scaled coframes in this bare coupling.

At fixed spatial mesh an alternative has a physical implementation.
Keep the rotation pin on **during each elementary area translation**.
Diagonalize the one-axis packet boost that controls that translation.
In each spectral fiber the register follows an ordinary translation.
In its moving coordinates the four affected spatial pins undergo
smooth time-dependent displaced quadratic Hamiltonians with their
finite gap. Their exact zero ground energy and locally real ground
section give zero dynamical and Berry phases. In the adiabatic limit
they carry the normalized conditional vacuum to the final coframe.
Thus the projected elementary translation on the slow wavefunction
is the ordinary translation. Performing this transport on each leg
before forming the boost loop avoids the center-fluctuation term above.
The argument uses compact regular paths, first a bounded interval
of control boost values, and then density in the control Hilbert space.
Within a physical area chart one may cut off the displacement fields
outside a larger regular chart; on compactly supported tests this
preserves the local differential generator. The spatial pins can then
be read with the earlier curvature observable. This is an ordered
finite-cell construction. It assumes time to follow the pins.

For one bounded translation with a \(C^2\) profile of bounded derivatives
in scaled time, a quantitative bound is available. At most four pins
change. Their center and its first two derivatives can be \(O(a^{-1})\);
the mass eigenvalues remain in a fixed gapped interval on the compact
coframe chart. In instantaneous centered oscillator coordinates
\(\dot H(H+1)^{-1}=O(a^{-1})\) and
\(\ddot H(H+1)^{-1}=O(a^{-2})\). The bounds follow by differentiating
the quadratic and bounding linear and quadratic coordinates in the
oscillator graph norm. A contour inside the gap gives the same first
and second derivative bounds for the ground projector. Integration by
parts in the gapped adiabatic evolution then gives a vector error at
most \(C/(Ta^2)\) for duration \(T\). Unchanged pins factor out.
For one sweep of \(O(a^{-3})\) such sequential translations with uniformly
bounded control spectra and regular paths, telescoping gives the sufficient
bound \(C/(Ta^5)\). It need not be sharp. This is a cost estimate for
prescribed translations. Constructing a physical local clock with this
separation of scales and proving convergence of its interacting generator
are separate requirements.

In a direct propagation test one off-diagonal area coordinate at one vertex
of a nondiagonal coframe was changed while all affected rotation oscillators
and their occupied fermionic modes evolved. At \(a=0.25\) the squared
overlap with the final conditional vacuum was \(0.39692\) for duration
one and \(0.99999827\) for duration 64. Doubling the finer time resolution
changed the latter by less than \(10^{-8}\). This tests the transport on
which the finite-cell combination depends.

[Quantum boost and moving-pin checks](scripts/tensor_packet_quantum_boost_loop.py)
· [Independent flag construction](PACKET_RELATIONAL_FRAME.md#the-homogeneous-rate-from-one-flag-mark-and-the-actual-boost-ports)
· [Spatially dependent lapse tests](GRAVITY_FROM_CLOCK_CONSTRAINTS.md#22-position-lattice-quantum-lapse-commutator-on-all-six-metric-coordinates)
· [The zero-volume domain](PACKET_PROPER_LAPSE_BOUNDARY.md)
· [Ordering under a cell subdivision](PACKET_ORDERING_SUBDIVISION.md)
· [Group commutator product formulas](https://arxiv.org/abs/1211.4945)

## Local clocks acting on the radiative ground state

A small classical displacement can have a large norm on the quantum
ground state of the spatial ports. This test selects the transverse
vacuum from the measured quadratic Hamiltonian and keeps the whole
outgoing vector. The spatial fields depend on one periodic coordinate
\(z\) of period \(2\pi\). The transverse coframe is \(\exp S\), with
\(S_{11}=-S_{22}=s,\ S_{12}=S_{21}=t\); the longitudinal rod length is
initially one. The homogeneous modulus is held apart from the propagating
oscillators. The two-killing-direction restriction, the quadratic
fluctuation approximation, and the common clock normalization are inputs.
The nonlinear area and longitudinal gravitational constraints are still
needed in a full physical state.

**What the actual spatial detector measures.** Put \(a=2\pi/n<1\).
For a unit-lapse, outgoing compact-rotation port at the force-selected
mean, the entire quadratic density in the two strains is exactly
\[
 (D^+s)^2+(D^+t)^2+\eta_s(\Delta s)^2+\eta_t(\Delta t)^2,\qquad
 \eta_s=a^5(3/4-a^2/2),\quad\eta_t=a^5/4 .
\]
Here \(D^+\) is the forward difference divided by \(a\),
\(\Delta=D^+D^-\), and the quadratic density is the coefficient of the
squared perturbation amplitude. This identity holds at lattice momenta
up to the spatial cutoff. For the diagonal strain the linearized rotation
controls on the first two links have coefficients \(D^-s\) around the
complementary transverse axes. Their commutator contributes
\(-(D^-s)^2\). The other two rings give
\(\Delta(s^2)-2s\Delta s=(D^+s)^2+(D^-s)^2\), leaving the forward
spring. The same expansion on the symmetric traceless transverse matrix
gives the forward spring in \(t\) and no mixed term.
In the two rings with a linear return, the rotation angle has magnitude
\(a^2[(\Delta s)^2+(\Delta t)^2]^{1/2}\). Its component along the
complementary rod has magnitude \(a^2|\Delta s|\). Inserting these
components into the off-diagonal mixing of the **true lower port level**
gives the two displayed \(\eta\)'s. Random sitewise strains on three
meshes reproduced every density with relative error below \(4\times10^{-10}\).
The high-frequency correction distinguishes the two polarizations at
finite spacing.

With \(\phi=\sqrt2\,s\) or \(\sqrt2\,t\), use the wave kinetic energy
\(p^2/2\) in canonical lattice normalization. Reflection averaging makes
the smeared quadratic Hamiltonian the sum of an onsite kinetic energy
with lapse \(N_j\), a forward spring with bond weight \(B_{j+1/2}\),
and the \(\eta(\Delta\phi)^2/2\) correction with weight \(C_j\).
Weighting each oriented energy by its original vertex reading gives
\(B=(N_j+N_{j+1})/2,\ C_j=N_j\).
An alternative operation weights the outgoing read by the lapse at its
forward bond center and its reflected partner by the lapse at its
backward bond center. Then \(B=N(z_j+a/2)\) and \(C\) is the mean of the
two adjacent bond readings. Both choices have exactly the same unit-lapse
Hamiltonian. Its ground is the Gaussian with frequencies
\(\omega_k=|d_k|\sqrt{1+\eta d_k^2}\), \(d_k=2\sin(ak/2)/a\).
This is a fixed-\(\hbar\) vacuum with the mode widths selected by the
springs. The lapse placement is a detector choice.

**Outgoing norm of the commutator.** Take \(M=e^{irz}\) with fixed
integer \(r>0\). Cosine and sine perturbations around a positive constant
lapse measure its two real components. For the endpoints the bond
multiplier \(b_r\) relative to the actual midpoint is \(\cos(ar/2)\);
for a midpoint clock it is one. Denote the node multiplier of the small
higher-derivative term by \(c_r\). With \(k+l=r\bmod n\), put
\[
 A_{kl}=
 \frac{-(-1)^{(k+l-r)/n}d_kd_l\, b_r
              +\eta d_k^2d_l^2 c_r}{\sqrt{\omega_k\omega_l}}
           -\sqrt{\omega_k\omega_l}.
\]
The squared norm of \(H_M|0\rangle\) is
\(\hbar^2\sum_{k,l}|A_{kl}|^2/8\), after vacuum subtraction. Replacing
\(A_{kl}\) by \((\omega_k+\omega_l)A_{kl}\) gives the norm squared for
\([H_1,H_M]|0\rangle/(i\hbar)\). Frequencies that wrap around the
Brillouin zone are included in the sum.

For the continuum wave the only created pairs have \(k,l>0,\ k+l=r\).
For a high-frequency lattice pair, put \(u=|d_k|\), \(v=|d_l|\).
The extra term from the two true port levels is controlled by
\[
 \sqrt{(1+\eta u^2)(1+\eta v^2)}-(1+\eta uv)
 =\frac{\eta(u-v)^2}{\sqrt{(1+\eta u^2)(1+\eta v^2)}+1+\eta uv},
 \qquad |u-v|\le r.
\]
With endpoint clocks the leading high-frequency commutator coefficient
is \(-r^2\sin^2(ak/2)\) for a sequence with interior nonzero \(ak\).
Riemann summation gives an outgoing *error norm* of
\(\hbar r^2\sqrt{3n}/8+o(\sqrt n)\) per polarization. In particular,
the divergent transitions already occur on the unexcited wave vacuum.
With midpoint clocks the high commutator coefficient at the mean links
is \(O_r(a^3)\); its full high-pair norm is \(O_r(a^{5/2})\).
A four-site reading with symmetric weights \((-1,9,9,-1)/16\) also
works, since its multiplier differs from one by \(O_r(a^4)\).
The four-site rule uses signed weights. For the two polarizations together
at \(n=513,\ r=3,\ \hbar=1\), the endpoint, midpoint, and four-site vacuum
errors against the continuum vector were \(62.4068,\ 0.000329,\ 0.01603\).

The same midpoint result controls products of two distinct clocks on
fixed finite-particle, finite-mode inputs. For a fixed Fourier transfer,
the pair tail just bounded controls the error in \(H_M\psi\) also in the
graph norm of \(1+H_1\). Its annihilation term acts by the adjoint kernel.
The number-preserving term shifts each single momentum by that transfer
and has matrix elements at most \(C_r(1+\omega_k)\). On a subspace
of bounded particle number these estimates give a uniform bound of
\(H_M\) by \(1+H_1\). The continuum clock of one Fourier mode maps a
finite-mode vector into a finite-mode vector. Inserting that intermediate
vector in the difference of the two products proves convergence of the
commutator in norm on this core. This argument applies to trigonometric
polynomials by linearity. On the continuum core the canonical bracket
is the scalar displacement with velocity \(NM'-MN'\); the chiral
central contributions cancel between opposite traveling directions in
the normal-normal bracket. The scalar products and norms here use the
mode labels to identify the cutoff Fock vacua and their finite excitations.
An independent calculation applies the two microscopic quadratic
Hamiltonians successively before summing *all* final occupations.
For transfers \(1,2\) and one input quantum at momentum 5, the error was
\(0.00678\) at 513 sites for the midpoint, versus \(14.7102\) for endpoints.
A single traveling excitation tests the radiative kinematics. On a compact
physical slice one would also impose global momentum balance and include
the homogeneous constraints.

**Fluctuations of the spatial rotation pin.** The uniform-mesh conclusion
extends to taking the conditional expectation in the gapped rotation
vacuum at fixed nonzero \(\hbar,\lambda\). Here the kinetic tensor is held
at the flat reference value and the observable is still the transverse
Hessian. At each plaquette the dimensionless log links are their selected
values plus \(a\zeta\), where \(\zeta\) is a centered jointly Gaussian
vector with smooth covariance in its local coframes. Multiple links at a
vertex share that same vector. The density multiplied by \(a^2\) and any
fixed number of its control derivatives are uniformly smooth near flat
geometry: compact group exponentials have bounded derivatives of fixed
order and the signed port levels have a separated upper block. Expanding
about the mean links, using common whitened Gaussian variables, shows
that the Hessian correction to this scaled density is \(O(a^2)\).
The physical Hessian correction is consequently a finite stencil of
bounded coefficients. On constant coframes its summed Hessian is
\(O(a)\): the leading integrated fluctuation bias is independent of
the coframe, with the same differentiable remainder as follows by
expanding the finite constant-coframe Gaussian integral. This last
cancellation is essential for retaining the massless limit.

More explicitly, in the two-component transverse Fourier space the
uniform spring is \(d_k^2 I+h_a(ak)\), with \(\|h_a(0)\|\le Ca\)
and \(\|h_a'\|\le C\) on the Brillouin circle. These bounds include
the displayed mean-link \(\eta d_k^4\), whose size and angular
derivatives are \(O(a)\). For every nonzero mode the positive frequency
matrix satisfies \(\Omega_k=|d_k|I+E_k,\ \|E_k\|\le Ca\) at sufficiently
fine spacing. Indeed \(\|h_a(ak)\|\le Ca(1+|k|)\) and
\(|d_k|\ge 2|k|/\pi\) on folded integer labels. For bounded transfer
\(k-j=r\bmod n\) and \(|k|>2r\),
\(\|E_j-E_k\|\le C_r a/|k|\). This follows by taking differences of
the positive matrix square root around its scalar part, or its convergent
power series in \(h_a/d_k^2\). Finite stencil support also bounds the
change of the physical spring correction between \((k,k)\) and \((k,j)\)
by \(C_r a\). Subtracting the instantaneous vacuum term
\(\Omega_k\Omega_j\) thus changes the high-frequency mismatch, relative
to the leading scalar rule, by at most \(C_r a\): use
\(\Omega_k(\Omega_j-\Omega_k)-|d_k|(|d_j|-|d_k|)I\).
The frequency ratio at the two ends is uniformly bounded. The full
graph-norm pair error for midpoint clocks is therefore \(O_r(\sqrt a)\)
or smaller, including any mixing of the two polarizations. Fixed low
modes converge separately. Endpoint clocks retain their leading divergence.
This projection to conditional fast expectations does not control
transitions out of the rotation band during repeated clocks.

Four independently scrambled Sobol integrals, each with 2,048 realizations
of the joint pin noise, give an additional check for the plus polarization
and Fourier transfer one. At 33, 65, and 129 sites the endpoint vacuum
errors were 1.22673, 1.73360, and 2.45388. Using the bond centers gave
0.33186, 0.14314, and 0.05417. The replicate standard error for the last
value was 0.00012. These calculations differentiate the full conditional
local energy before diagonalizing the wave.

### Face lapse from the scalar-curvature spin constraint

A microscopic meter can supply the face clock. The following construction
uses an ancillary copy of the [four-spin constraint](TENSOR_WAVE_VOLUME_LIMIT.md).
Only its transverse trace flavor is active, on a periodic line with twice
as many sites as the wave. Its preparation and coupling to the wave are
additional specifications. An ideal pin fixes the even-site **states**.
The odd-site ground state is determined by the original positive curvature
penalty, its onsite terms, and its spring.

Let \(n\) count wave sites, \(m\) set the coherent readout intensity, and
\(R\) be the spin capacity. In the axial trace direction
\((B_{xx}+B_{yy})/\sqrt2\) the three divergence rows vanish and
the curvature row contributes exactly \(2\sum|\Delta_{\rm f}B|^2\).
Here \(\Delta_{\rm f}\) is the dimensionless second difference on the fine
grid. Compress the even-site lowering operators to coherent means
\(\sqrt m\,N_j\). Completing the square in the odd operators gives
\[
 D_R=2(B_o-\sqrt m\,f)^\dagger K_{oo}(B_o-\sqrt m\,f)
          +\mathrm{const},\qquad
 (K_{oo}f)_j=f_{j-1}+6f_j+f_{j+1}=4(N_j+N_{j+1}).
\]
The constant includes even-site variances. The smallest eigenvalue of
\(K_{oo}\) is at least four. On the mode \(e^{ij\theta}\) the face
response relative to the exact midpoint is
\[
 b(\theta)=\frac{2c}{1+c^2},\qquad c=\cos(\theta/2),\qquad
 1-b=\frac{(1-c)^2}{1+c^2}=O(\theta^4).
\]
Minimizing ordinary nearest-neighbor stretch would give \(b=c\).
The curvature row itself supplies the cancellation of the quadratic
midpoint error. As a check, for the unrestricted harmonic parent the
real-coordinate stiffness is
\(L(q)=r+\ell(q)+2R^2\ell(q)^2\) with \(\ell(q)=4\sin^2(q/2)\).
At fixed even coordinates, the face multiplier is
\([L(q+\pi)-L(q)]/[L(q+\pi)+L(q)]\), \(q=\theta/2\). This follows
by minimizing the energies of the two modes identified by even-site
sampling. The finite-spin estimate below includes the actual onsite
guards and requires no Gaussian assumption about the odd spins.

For bounded real inputs, \(\|f\|_\infty\le2\|N\|_\infty\) by diagonal
dominance. Assume \(1\le m\ll R\). At an odd site choose a symmetric
spin-coherent trial state with mean \(\beta=\sqrt m f_j\) and occupation
probability \(p=(1-\sqrt{1-4|\beta|^2/R})/2\). For
\(B=R^{-1/2}\sum_{i=1}^R \sigma_i^-\), independence gives exactly
\(\|(B-\beta)\psi\|^2=p^2\). For the product trial state the excess
curvature energy above the square's constant, including its \(R^2\)
prefactor, is therefore \(O(nm^2)\). The expectation of the positive
remainder \(F_R\) is at most \(C n(1+m+r m^3/R^2)\). This uses the
binomial third moment for the occupation guards and the second moments
of the two spin quadratures. Energy comparison gives, for **every** odd
ground state \(\Xi\) of the conditional finite-dimensional parent,
\[
 \sum_j\|(B_j-\sqrt m f_j)\Xi\|^2\le C n(m^2+m+1)/R^2 .
\]
The commutator \([B,B^\dagger]=1-2\hat n/R\le1\) consequently bounds
the full outgoing readout error of \(Z_j=(B_j+B_j^\dagger)/(2\sqrt m)\) by
\[
 \sum_j\|(Z_j-f_j)\Xi\|^2\le C n(m/R^2+1/m).
\]
For three odd sites with inputs \((0.67,-0.42,0.18)\), exact sparse
ground-state diagonalization at \(R=15, m=3\) gave
\(\|\langle Z\rangle-f\|_2=0.000175\). The distance to the endpoint
averages was 0.231441. The rms quantum error per readout was 0.279327.
The wave commutator on the wave/meter product vacuum at this resolution
had an error of 1.076757 against the ideal face response in the three-site
unit-spacing diagnostic; nearly all of it excited the meter. This is why
a bound on the mean readout would be insufficient.

**One prepared state for every lapse.** The same calibrated state can
implement a linear family \(H[N]\). A source at one even site has an
exponentially decaying face response. Indeed,
\(K_{oo}^{-1}=\tfrac16\sum_{k\ge0}[-(S+S^{-1})/6]^k\) with \(S\) the
periodic shift. The absolute row sum of the response from inputs farther
than \(d\) sites from both ends of a face is at most \(C3^{-d}\).
Color the coarse sites so two in the same color are over \(2d+1\) steps
apart. Greedy coloring takes at most \(4d+3\) colors. For each color
prepare one spin chain with the even anchors set to its indicator. At
face \(j\), read the quadrature of each color having a unique nearby
anchor \(u\), multiply it by \(N_u\), and add. Contributions from
omitted or misassigned distant anchors change the ideal face map by at
most \(2C3^{-d}\|N\|_\infty\), uniformly in volume. All these readouts
commute for all lapses. Their common state and their calibrations depend
only on the mesh. Take \(d=\lceil4\log_3 n\rceil\); the number of chains
is \(O(\log n)\), and the maximum physical distance to a sampled lapse
is \(O(a\log n)\).

**Norm of the measured two-clock error.** Weight each spring with this
readout, its higher-difference correction with the average of the two
neighboring readings, and the kinetic term with \(N_j\). Use the
meter as a prepared observable during each wave pulse. In the canonical
wave bracket only a kinetic and a potential term can fail to commute.
The error is linear in the reading errors. For one scalar face mask
\(e\), its spring term has coefficient
\(\Omega^{1/2} N (D^+)^\dagger e D^+\Omega^{-1/2}\) in the
creation/annihilation basis on nonzero modes. Its Hilbert–Schmidt norm
is at most \(C\|N\|_\infty a^{-2}\|e\|_2\), since
\(\|\Omega^{1/2}\|=O(a^{-1/2})\),
\(\|D^+\|=O(a^{-1})\), and
\(\|D^+\Omega^{-1/2}\|=O(a^{-1/2})\). For the \(\eta\) term the
corresponding factor is \(O(\eta a^{-4})=O(a)\). Pair creation,
annihilation and particle-number-preserving terms on bounded-particle
inputs are controlled by these matrix norms. The symmetrized real
momentum-position product has zero vacuum scalar term. Expanding the
outgoing meter vectors in an orthonormal basis extends the estimate to
the vector-valued mask \((Z_j-f_j)\Xi\), including excited meter states.
The triangle inequality over colors then bounds the error of the measured
bracket relative to the ideal bending response, on any fixed
finite-mode, finite-particle input, by
\[
 C_{N,M,\psi}\hbar\, n^{5/2}
 \left[\log(n)(m^{-1/2}+\sqrt m/R)+3^{-d}\right].
\]
The choices \(m=n^6, R=(2n)^{32}, r=(2n)^{-4}\) make this bound vanish.
Since \(1-b(ar)=O_r(a^4)\) for a fixed Fourier transfer, the ideal
bending response has the same strong continuum bracket as the midpoint
rule proved above. At 1,025 sites the two-shear vacuum error for the
ideal bending response was 0.0019062 for transfer three. The error on a
momentum-five quantum under transfers one and two was 0.0017177.
The result assumes the specified ancillary pin, increasing spin resources,
and the coupling to the quadratic wave observable. Simultaneous
Hamiltonian evolution of the meters, rotations, and interacting metric
would require a new estimate.

[Finite-spin preparations, joint wave/meter clock products, and common-state calibration checks](scripts/tensor_packet_spin_lapse_meter.py)
· [A single shared spin register, the trace parity obstruction and a local stress coupling](SPIN_LAPSE_VACUUM_RESPONSE.md)

### Obtaining the spatial clock from a measured trace–shear coupling

The compact curvature observable has its own trace-odd coupling.
Set \(e_\perp=e^{\rho/2}\exp S\), where \(S\) has plus and cross
components \(s,t\), and differentiate the actual lower port level once
in \(\rho\) and twice in the shear. For a single excursion of the
outgoing detector this reproduces the spatial stress on smooth axial
waves. A sharp obstruction occurs on the quantum vacuum. At fixed trace
momentum \(r\ne0\), optimizing over **every** translation-invariant
scalar reweighting of that Fourier input leaves a joint two-polarization
error in the commutator whose norm divided by \(\sqrt n\) tends to
\(|r|^2\sqrt{4153/192}\) at \(\hbar=1\). In each polarization the
ultraviolet spring error contains both \(\sin^2(ak/2)\) and
\(\sin^4(ak/2)\); a scalar retiming can change only the coefficient of the
first term. [Full mixed vertex and optimal lower bound](SPIN_LAPSE_VACUUM_RESPONSE.md#does-the-selected-outgoing-compact-curvature-supply-the-missing-contact)

There is an active operation on the actual four spins that exchanges the
two shear responses. For \(U=\exp(-i\pi J_z/4)\) on the four-qubit
cell, the extreme quintet states acquire phases \(-i,+i\).
In the real basis \(s=(|2,2\rangle+|2,-2\rangle)/\sqrt2\),
\(t=(|2,2\rangle-|2,-2\rangle)/(i\sqrt2)\) this gives
\(U Q_s U^\dagger=Q_t\) and \(U Q_t U^\dagger=-Q_s\).
Both singlets and the axial \(m_z=0\) trace are fixed. Acting on every
cell gives the same identities for collective spins at every capacity.
This uses the [spin representation of the original block](SPIN_BLOCK_WAVE_PARENT.md).
To use it in the coframe detector, identify the encoded shear with these
two controls, rotate the input while holding the apparatus fixed, and
average the ordinary and rotated readings. That physical prescription is
additional to the unperturbed spin Hamiltonian.

Write \(P_g\) for a raw compact level at signed tag \(g\), and calibrate
the linear rod response by dividing by \(g\). After the rotation average
the unwanted coefficient of \(r^2\sin^4(ak/2)\) is
\(5+8g^2\); the unwanted \(r^2\sin^2(ak/2)\) cancels between
polarizations. Combining the normalized \(g=1,2\) responses with
coefficients \(37/24,-13/24\) preserves unit slope and makes the
quartic coefficient zero. Equivalently, opposite signs of the physical
tags permit **positive weights on the raw readings**,
\((74P_{+1}+13P_{-2})/48\), averaged over the two input orientations.
The sign of the separated-level mixing term changes between the two
implementations, so they have distinct, explicitly calculable finite
spacing corrections. Both give the same leading face weight,
\[
 B_{j+1/2}=(-\rho_{j-1}+9\rho_j+9\rho_{j+1}-\rho_{j+2})/16.
\]
Here the outer coefficients follow from the oriented horizontal part
of the cross-polarized quaternion product. The physical tag counts
cancel the enhanced \((L\rho)(LS)^2/a^2\) term for every profile
before taking the limit.

This gives a necessary test for microscopic selection of those counts.
If a putative tag register supplies real readings \(b\) with positive
probabilities and finite third absolute moment, then the raw averaged
linear slope is proportional to \(\langle b\rangle\). After orientation
averaging the enhanced cubic is proportional to
\(5\langle b\rangle+8\langle b^3\rangle\). Assume bounded tags and a
nonzero slope. Cancellation forces
\(\langle b^3\rangle/\langle b\rangle=-5/8\). On the alphabet
\(\{+1,-2\}\) this uniquely requires raw probabilities in ratio
\(74:13\). Any distribution supported at one fixed nonzero magnitude
instead has ratio \(b^2>0\). More generally suppose a symmetric
reference law is biased by a single field as
\(d\mu_h(b)\propto e^{hb}d\mu_0(b)\), with all moments used here
finite. The first and third moments have the same sign for \(h\ne0\):
on \(b>0\) their numerators integrate \(b\sinh(hb)\) and
\(b^3\sinh(hb)\) against the same positive measure. Thus this ordinary
equilibrium bias cannot select the measured cancellation. A microscopic
proposal can be tested by measuring these two moments before coupling
the tag to a shear wave.

For a single Fourier transfer, the remaining finite-stencil spring terms
are bounded by \(C_r a\) uniformly in the two wave momenta, including
frequencies that wrap around the Brillouin zone. The unit trace reading
of the same family gives a positive spring with squared frequencies
\(d_k^2(1+\eta_{\rm cal}d_k^2)\). For positive counts on opposite tags,
\(\eta_{\rm cal}=a^5(67-42a^2)/32\); for signed subtraction on two
positive tags it is \(a^5(29-11a^2)/48\). Use the original canonical
wave kinetic term with external vertex lapse \(N=\rho\). Bounded-transfer
frequency ratios on the nonzero modes then give an \(O_r(\sqrt a)\)
graph-norm bound on the high-frequency pair error. Indeed the individual
error is \(O_r(a)\) in the graph-weighted pair matrix, and there are
at most \(n\) entries per transfer. The number-preserving terms are
bounded relative to \(1+H_1\) on each fixed-particle sector and converge
on each fixed set of input modes. Applying the two-product estimate above
gives convergence of the full commutator for two trigonometric-polynomial
lapses on this core.

For the positive-count implementation, refining from 33 to 2,049 points
reduced the two-polarization vacuum error for transfers zero and three
from 2.43831 to 0.002036. The mixed-clock error on a momentum-five
quantum fell from 1.42402 to 0.000505. The script compares actual
finite differences of four compact readings against the independent
Fourier spring matrix, and tests the spin rotation on the sixteen-state
cell. This construction leaves open autonomous selection of the tag
counts and active operation, their implementation on the joint
metric–rotation vacuum, and the nonlinear three-dimensional constraints.

[Four-qubit rotation, compact levels and two-clock products](scripts/tensor_packet_calibrated_shear_clock.py)

### Finite-time evolution of a rotation excitation

Keeping the spatial rotations as quantum coordinates changes the test.
For the outgoing ring, the first fast oscillator component of the
quadratic curvature includes the operator
\[
 V=-\frac{11}{8}\sum_j(x_{j+1}-x_j)p_j^2,\qquad
 p_j=s_{j+1}-2s_j+s_{j-1}.
\]
Here \(x\) is the centered component \((r_1)_2\), and \(p\) denotes
an undivided second difference of the plus strain, independent of its
canonical momentum. The coefficient comes from the compact signed level
\(e^{-2(1-\cos(\theta/2))}\sin(2\sin(\theta/2))\), whose cubic
coefficient is \(-11/24\). Directly differentiating the two actual
port levels gives half the third derivative
\(-11/8-3a^8(3/2-a^2)/4\) on a single axial ring. The first term
controls the limit. The [unprojected pin analysis](PACKET_PROPER_VACUUM.md)
derives the local coupling and checks how the reflected readout pairs its
oscillators. The calculation here concerns this outgoing channel. Set
\(\hbar=1\), hold the rotation frequency \(\nu>0\) fixed, and write
\(\sigma^2=\langle x_j^2\rangle\), \(c=-11\sigma/8\).
A spatially constant lapse suffices.

Choose the zeroth-order vacuum of the free wave and fast oscillators.
For \(h_k=|\sin(ak/2)|\), the Fourier covariance of \(p_j\) is
\(u_k^2=2h_k^3/\sqrt{1+\eta d_k^2}\); the physical wave energy uses
\(a\sum\) and the canonical lattice coordinate is \(\sqrt{2a}\,s_j\).
The total squared amplitude into one fast quantum and two shear quanta,
summed over ordered pairs with their Bose factor included, is
\[
 w_{kl}=\frac{8c^2}{n}u_k^2u_l^2\sin^2\!\big(a(k+l)/2\big),
 \qquad E_{kl}=\nu+\omega_k+\omega_l .
\]
A contraction of the two shears at the same site gives a constant, and
its coefficient sums to zero around the periodic chain. With
\(C_i=n^{-1}\sum_k u_k^2\cos(aki)\),
\(n^{-1}\sum w_{kl}=4c^2(C_0^2-C_1^2)\).
Thus the instantaneous outgoing norm grows as \(\sqrt n\)
even on the vacuum. This effect persists after replacing an endpoint
clock by a face clock, since both give the same unit lapse.

A different conclusion follows for the finite-time response in this
channel. At first order in a coupling multiplying \(V\), direct free
evolution gives
\[
 \|\delta\psi(t)\|^2
 =4\sum_{kl} w_{kl}\frac{\sin^2(tE_{kl}/2)}{E_{kl}^2}
 \ \le\ 4\sum_{kl}\frac{w_{kl}}{E_{kl}^2}=O(n^{-1}) .
\]
The bound is uniform in time for the first-order coefficient. The norm
of the first-order correction to the stationary vacuum is half this
upper bound after taking square roots. In particular, the finite-time
and instantaneous tests distinguish virtual high-frequency excitations.
For bounded-particle inputs supported on fixed modes, the additional
terms that annihilate one specified wave have norm \(O(a^{3/2})\):
their squared sum contains one factor \(u_{k_0}^2=O(a^3)\), with
\(n^{-1}\sum_l u_l^2\) bounded. For bounded times Duhamel's integral
bounds these terms independently of small energy differences.

The virtual energy survives. Its second-order coefficient for this
channel, obtained from the finite-level perturbation sum, has an exact
limit independent of the fixed fast frequency at fixed \(\sigma\),
\[
 \lim_{n\to\infty} -\sum_{kl}\frac{w_{kl}}{E_{kl}}
 =-32\pi c^2 J=-\frac{32}{9}c^2 .
\]
To compute \(J\), use angles \(x,y\in[0,\pi]\) uniform and independent.
It is the average of
\((\sin x\sin y)^3\sin^2(x+y)/(\sin x+\sin y)\).
Replacing the denominator by its square gives the finite integral
controlling \(n\sum w_{kl}/E_{kl}^2\). Both integrands extend
continuously at their common zeros. The bounds \(u_k^2\le2h_k^3\),
\(\omega_k\ge2h_k/a\) control the corners in taking Riemann sums.
For the first integral, set \(u=(x+y)/2, v=(x-y)/2\). Reflection
symmetry reduces the integral to \(0\le v\le u\le\pi/2\).
Then \(\sin x\sin y=\cos^2v-\cos^2u\); setting
\(t=\cos u/\cos v\) in the inner integral gives
\[
 J=\frac{16}{\pi^2}
     \int_0^{\pi/2}\cos^8v\,dv\int_0^1 t^2(1-t^2)^3\,dt
  =\frac{16}{\pi^2}\frac{35\pi}{256}\frac{16}{315}
  =\frac{1}{9\pi}.
\]

At \(\nu=1.2,\ \sigma^2=1/(2\nu)\), 33 to 1,025 sites increased the
bare norm from 6.8752 to 38.5920. The uniform first-order evolution
bound decreased from 0.7510 to 0.1462. The virtual energy at 1,025 sites
was \(-2.79450\), tending to \(-605/216\). These are coefficients of
perturbation theory about the specified product vacuum for a single
identified channel. Nonperturbative evolution of the coupled systems,
the contributions of other oscillator channels, and their dependence on a
spatially varying metric require independent control.

[Direct compact derivative and spectral sums](scripts/tensor_packet_rotation_return.py)

The isolated cubic interaction also admits a **finite-time result at any
fixed real coupling** \(g\). Keep all oscillator occupations. Write
\(H=H_0+gV\) with vacuum energy zero for \(H_0\), and let \(A^\dagger\)
denote the term of \(V\) creating all three quanta.
Divide its creation coefficient at \((k,l)\) by \(E_{kl}\) to obtain
\(T^\dagger\), so that \([H_0,T^\dagger]=A^\dagger\).
On every bounded-particle sector,
\[
 \|V\|\le C_P\sqrt n,\qquad
 \|T^\dagger\|\le C_P/\sqrt n .
\]
Indeed, each normal-ordered coefficient of \(V\) is \(O(n^{-1/2})\)
with two independent momenta. Division by \(E_{kl}\) makes each
dressing coefficient \(O(n^{-3/2})\) since
\(u_k u_l/(h_k+h_l)\) is bounded. The Hilbert–Schmidt bound for a
fixed number of creations or annihilations gives the stated estimates.
The wave contraction in normal ordering vanishes by periodicity.

Set \(S_1=\sum w_{kl}/E_{kl}\) and introduce the finite vector
\[
 \Psi_n=\Omega-gT^\dagger\Omega+
                \tfrac12g^2(T^\dagger)^2\Omega .
\]
In \((V-A^\dagger)T^\dagger\Omega\) the three contractions give
\(S_1\Omega\). With one contraction there are at most \(O(n^3)\)
four-particle outputs, each with amplitude \(O(n^{-2})\) since
the internal momentum is fixed. With two contractions there are
\(O(n)\) two-particle outputs and one free internal sum, giving amplitude
\(O(n^{-1})\) for each. Each residual thus has norm \(O(n^{-1/2})\).
The potentially larger term creating six quanta cancels through
\([H_0,(T^\dagger)^2]=2 A^\dagger T^\dagger\). Finally
\(\|V(T^\dagger)^2\Omega\|\le C n^{-1/2}\). Hence
\[
 \|\Psi_n-\Omega\|+\|(H+g^2 S_1)\Psi_n\|=O_g(n^{-1/2}).
\]
Integration of this residual under any self-adjoint evolution extending
the finite Hermite core proves, for fixed \(T\),
\[
 \sup_{|t|\le T}
 \left\|e^{-itH}\Omega-e^{it g^2 32c^2/9}\Omega\right\|\longrightarrow0 .
\]
The real finite-mode Hamiltonian admits self-adjoint extensions because
complex conjugation interchanges its deficiency spaces. The estimate is
independent of the extension. The isolated cubic interaction is unbounded
below, so the vector in this statement is the prepared free vacuum.
A direct Fock calculation checked the residual identity, including all
final states through nine particles, to \(2\times10^{-15}\) on nine sites.
Independently, compressing to the vacuum and the whole one-rotation/two-wave
subspace gives an exactly solvable matrix. Its negative eigenvalue
\(-e\) solves \(e=g^2\sum w_{kl}/(E_{kl}+e)\) and approaches the same
limit. At 1,025 sites and \(g=1\) its squared vacuum overlap was 0.99474.

Other fast coordinates change the conclusion for the original coupled
vacuum. For example, in the outgoing unit-lapse Hessian the untouched
wave vacuum exerts a uniform force on \((r_1)_3\). Its first fast
matrix element divided by \(\sqrt n\) tends to
\(\sigma\,5\hbar/(6\pi)\) after both radiative polarizations are
included. Its excitation frequency stays finite. The high-frequency
argument above cannot remove this transition. A temporal pulse with a
nonzero Fourier component at the pin frequency drives it already at
first order. Reversing a transverse link in the same physical lattice
preserves its axial layer, so tying the oscillators in neighboring axial
layers would be an extra detector specification. The choice of mirror
and any reorganization of the interacting vacuum therefore enter a
derivation of its dynamics.

[Full Fock residual check](scripts/tensor_packet_rotation_quasimode.py)
· [Rotation projections and mirror conventions](PACKET_PROPER_VACUUM.md)

### A shifted vacuum for the uniform rotation force

The coupled energy itself selects a different reference state when the
uniform \((r_1)_3\) rotation is retained. Keep the part of its leading
Hessian diagonal in the two polarizations, with all wave modes and
occupations. The other rotations, any mixed-polarization vertex,
finite-spacing remainders and higher powers of the rotation are omitted. Write
\(X=n^{-1/2}\sum_j (r_1)_{3,j}\) with conjugate momentum \(P\),
\(\hbar=1\), and positive frequency \(\nu\). Its actual leading
radiative coupling at unit lapse gives the following isolated Hamiltonian,
in which the free zero-point energy has been removed,
\[
 H_n=\tfrac12(P^2+\nu^2 X^2)-\nu/2+H_w+
                 g\,\frac{X}{\sqrt n}F_n,\qquad
 F_n=\tfrac12\sum_j(s_j-s_{j-1})^2+
                 \tfrac18\sum_j(t_{j+1}-2t_j+t_{j-1})^2 .
\]
Both components in \(F_n\) come from the compact level. Let
\(u=\langle X\rangle/\sqrt n\). The wave frequencies in this uniform
shift satisfy
\[
 \Omega_{\alpha k}^2=\omega_{\alpha k}^2+gu\,\kappa_{\alpha k},
 \qquad \kappa_{sk}=2h_k^2/a,\quad
 \kappa_{tk}=2h_k^4/a .
\]
Use their Gaussian vacuum and a fast vacuum translated by \(\sqrt n u\).
Their product energy and stationarity equation are
\[
 E_n(u)=n\nu^2u^2/2+\tfrac12\sum_{\alpha k}(\Omega_{\alpha k}-\omega_{\alpha k}),
 \qquad \nu^2u+g f_n(u)=0,\qquad
 f_n(u)=\frac{1}{4n}\sum_{\alpha k}\kappa_{\alpha k}/\Omega_{\alpha k}.
\]
Since \(\kappa/\omega^2\le a/2\), on every fixed bounded interval of
\(u\) the squared frequencies are positive for all sufficiently large
\(n\), \(f'_n=O_g(a)\), and \(f_n\to f=5/(6\pi)\) uniformly.
Here \(\langle h\rangle=2/\pi\) and
\(\langle h^3\rangle=4/(3\pi)\). These estimates give exactly one
stationary point in any fixed neighborhood of \(-gf/\nu^2\) at
sufficiently fine spacing. At its value \(u_n\),
\[
 E_n(u_n)=-\frac{n g^2 f^2}{2\nu^2}
           -\frac{23}{120}\frac{g^4 f^2}{\nu^4}+O_g(n^{-1}).
\]
Indeed the term quadratic in \(gu\) from the wave frequencies is
\(-(gu)^2\sum\kappa^2/\omega^3\,/16\) and
\(\sum\kappa^2/\omega^3\to 46/15\). The next term is \(O_g(na^2)\).
The trapezoidal errors in the means of \(h,h^3\) are \(O(n^{-2})\)
by piecewise smoothness with bounded variation of the derivative.

Finite-time evolution also selects this reference in the isolated
Hamiltonian. Let \(\Phi_n\) be the stationary product just constructed
and \(H_{\rm ref}\) its translated free fast and adjusted wave
Hamiltonian with ground energy zero. Then
\[
 H_n-E_n=H_{\rm ref}+W,\qquad
 W=\frac{g}{\sqrt n}(X-\sqrt n u_n)(F_n-\langle F_n\rangle).
\]
In independent real Fourier oscillator coordinates \(W\Phi_n\) has
amplitude
\(g\sigma\kappa_{\alpha k}/(2\sqrt{2n}\,\Omega_{\alpha k})\)
into one fast and two identical wave quanta, with energy denominator
\(\nu+2\Omega_{\alpha k}\). Division by this denominator gives a
vector \(Y_n\) of norm \(O_g(a)\) since
\(\kappa/\Omega^2=O(a)\). On every fixed bounded-particle subspace
relative to the adjusted oscillators, \(\|W\|\le C_{g,P}\):
the pair coefficient has bounded Hilbert–Schmidt norm after the
\(n^{-1/2}\) prefactor and the number-preserving term obeys the
same bound. Thus \(\|(H_n-E_n)(\Phi_n-Y_n)\|=\|W Y_n\|=O_g(a)\).
Duhamel's formula now gives an \(O_{g,T}(a)\) norm error in evolving
\(\Phi_n\) by its phase \(e^{-itE_n}\) on fixed finite times.
The argument concerns this prepared state and does not require a
global minimum of the cubic Hamiltonian.

At \(g=1\) and \(\nu=1.2\), the selected per-site displacement at
32,769 sites is \(-0.1842086\), and the correction vector has norm
\(1.2825\times10^{-5}\). The original and displaced fast vacua have
squared overlap \(\exp[-n u_n^2/(4\sigma^2)]\) with \(\sigma^2=1/(2\nu)\).
The two wave vacua have squared overlap tending to one because their
individual squeeze parameters are uniformly \(O(a)\). The large change
of fast vacuum and its extensive energy are physical features of this
particular reference calculation. Closure of the local constraints would
also require spatially varying shifts and their response to the other
rotation and metric modes.

[Stationarity, energy, residual and fidelity checks](scripts/tensor_packet_uniform_rotation.py)

**A phase observable.** A vacuum measurement that distinguishes the two
lapse placements even after summing virtual pairs is the energy-weighted
return per shear
\[
 {\cal S}_a(r)=\frac1{8r}\sum_{k+l=r\bmod n}
                   (\omega_k+\omega_l)|A_{kl}|^2 .
\]
For the midpoint and four-site clocks its limit is \((r^3-r)/12\).
For endpoints an additional \(r^3/12\) survives. The high-frequency
summand is \(ar^3|\sin(ak/2)|^3/32+o_r(a)\) in the interior, and its
bounded Riemann sum gives the extra coefficient. At transfer three
the two limits per shear are 2 and 4.25. Even the first harmonic has
a spurious \(1/12\) return for endpoints.

This sum also measures the curvature of the vacuum ray. Take as
parameters a small normal pulse \(H_{\cos rz}\) and the effective sine
displacement \(-[H_1,H_{\cos rz}]/(i\hbar r)\). The imaginary
part of the scalar product of the two normalized tangents gives
\({\cal S}_a(r)/2\), with the displayed orientation. Summing the
arguments of four consecutive overlaps of the full Gaussian vacua around
a small rectangle gives \({\cal S}_a(r)\) per unit parameter area.
The independent symplectic propagation test uses both the coordinate
and momentum covariances and the phases of normalized Gaussian overlaps.
Thus the mixed time-displacement quantum phase survives even for the
corrected clock. In parametrized free fields such a phase can be
compensated by a connection on the space of embeddings; recovering its
physical source in the microscopic gravitational clocks is a further
requirement. [Torre, functional evolution and the vacuum geometric phase](https://doi.org/10.1103/PhysRevD.76.125012)

**A change of spatial coordinates.** Set the longitudinal rod to
\(l(z)=1+\gamma\cos z\), so the proper distance coordinate is
\(x=z+\gamma\sin z\). This is still a flat background. Write \(b=1/l\).
At the pin means the outgoing spring is now \(b_{j+1}(D^+\phi)^2\)
in the doubled density, and the higher difference is
\(D^+(bD^-\phi)\) inside the same \(\eta\) square.
These formulas follow by solving the transverse Cartan equations at
the preceding bond with its local \(l\). The two derivative rings use
\(D^+(bD^-)\); applying it to \(s^2\) and subtracting \(2sD^+(bD^-s)\)
leaves \(b_{j+1}(D^+s)^2+b_j(D^-s)^2\). The commutator ring removes
the second summand. The first-order returns give the higher-difference
squares. Direct checks on both strains with independently varied rods
agree with the compact eigenvalues. The kinetic energy in the original
coordinate has inverse inertia \(b_j\). Diagonalizing the measured
unit-lapse system in \(y_j=\sqrt{l_j}\phi_j\) selects its actual vacuum
without assigning continuum plane waves to its high-frequency states.

For \(M=e^{ix},\ \gamma=.38\), the continuum vacuum bracket vanishes.
At 257 sites the one-polarization outgoing bracket norm was \(4.8584\)
with endpoint readings, \(0.000205\) with \(M(x(z_j+a/2))\), and
\(1.1333\) with \(M((x(z_j)+x(z_{j+1}))/2)\). The last two are distinct
clocks on this mesh. A separate [staggered-operator proof](GRAVITY_FROM_CLOCK_CONSTRAINTS.md#24-coordinate-midpoint-clocks-on-arbitrarily-distorted-smooth-axial-rods)
establishes strong convergence on every smooth positive axial rod profile
for both wave polarizations at the selected rotation means.

There is an analytic lower bound on the difference between the two
midpoint clocks. Their weight difference is
\(a^2 i r e^{irx} l'/8+O(a^4)\) for fixed \(r\). In the \(y\) variables
the difference \(\delta L\) in the normalized spring matrix consequently
has leading diagonal \(2w\) and adjacent entries \(-w\),
\(w=i r e^{irx} l'/(8l^2)\). Its higher-difference correction tends
uniformly to zero. It annihilates the common zero mode. In the native
normal modes, the squared vacuum norm of the difference of the
two brackets is
\(\frac{\hbar^2}{8}\sum_{ij}|\delta L_{ij}|^2
(\omega_i+\omega_j)^2/(\omega_i\omega_j)
\ge\hbar^2\|\delta L\|_{\rm HS}^2/2\).
Consequently the norm divided by \(\sqrt n\) has lower limit at least
\(\hbar |r|\sqrt{3\langle(l'/l^2)^2\rangle}/8\), which is \(0.070697\)
for this profile and \(\hbar=r=1\). Smooth classical consistency through
second order therefore does not identify an interchangeable face clock
on this vacuum. An autonomous detector tied to physical rods would
have to specify how it places and weights the time and spatial readings.
[Compact port, Fock-vector, vacuum-phase and coordinate tests](scripts/tensor_packet_radiative_clock.py)
· [Nonlinear spatial transport in the two-Killing sector](GRAVITY_FROM_CLOCK_CONSTRAINTS.md#23-strong-quantum-clock-tests-and-the-spatial-representation-of-a-shift)
· [Zero-volume and subdivision tests](PACKET_ORDERING_SUBDIVISION.md)

## Oblique waves and the excited levels of the curvature detector

A local stability test precedes the nonlinear clock calculation. Keep the
three outgoing spatial plaquettes, their selected mean links, a flat
background, and the original four-spin constraint on a periodic cubic
lattice. Identify each symmetric spin strain entry with the corresponding
entry of the coframe read at its labeled vertex, with no interpolation.
Let \(q\in[-\pi,\pi]^3\) be dimensionless lattice momentum,
\(d_i=2\sin(q_i/2)\), \(\ell=|d|^2\), and \(U_{ii}=e^{iq_i/2}\).
In Frobenius-normalized coordinates the microscopic two-dimensional
constraint kernel at \(q\ne0\) consists exactly of
\[
 S=UTU,\qquad T=T^t,\quad T d=0,\quad \mathrm{tr}\,T=0 .
\]
The original divergence rows annihilate precisely when \(Td=0\);
substitution in the scalar row then gives \(-\ell\,\mathrm{tr}\,T\).
In particular, the relative phases of the differently placed components
matter at finite spacing.

The signed, unit-lapse curvature measurement has a **negative physical
spring** on this identification. For \(q=(\theta,\theta,0)\), an exact
normalized vector in the constraint kernel, in the order
\((xx,yy,zz,\sqrt2xy,\sqrt2yz,\sqrt2zx)\), is
\((1,1,-2e^{-i\theta},-\sqrt2,0,0)/\sqrt8\).
Its stiffness relative to the positive native wave spring is
\[
 2\cos\theta-1+
  \tfrac12 a^3(5-3a^2)(1-\cos\theta).
\]
At \(\theta=\pi\) this is \(-3+5a^3-3a^5\le-1\) for
\(0<a\le1\). Fixed interior angles with \(\cos\theta<1/2\)
also give negative springs on sufficiently fine lattices. This result
concerns the curvature port as the spatial potential with the stated
spin/coframe identification. The separate free-spin Hamiltonian has its
own positive spring. The direct port test uses the actual nine-coordinate
connection solve and the true lower levels, and the algebra uses no
sampling restriction on the final modes.
[Independent cubic lattice rotations and exact clover checks](PACKET_OBLIQUE_CLOVER.md)
· [A staggered Cartan measurement with exact linear gauge identities](GRAVITY_FROM_CLOCK_CONSTRAINTS.md#26-compact-rotation-measurements-for-the-staggered-spatial-cartan-hessian)

### What changing a port gap does to the wave

Use the same local transport packet and its rank-one pin, whose original
excited energy at identity is \(\Delta=a^{-4}\). Let
\(b_i=1-e^{-iq_i}\), \(f_i=e^{iq_i}-1\), and denote by \([b]_\times\)
the matrix of the cross product. For a complex strain \(S\), the
dimensionless first-order rotation at its selected value is
\(A=-S[b]_\times\). Indeed the flat force source \([b]_\times S\)
has zero trace, and the flat pin map on a matrix is
\(A\mapsto I\mathrm{tr}(A)-A^t\).
For a cyclic triple \((i,j,k)\) the four signed log links of the
plaquette, at first order, are the rows
\[
 p_1=A_i,\quad p_2=e^{iq_i}A_j,\quad
 p_3=-e^{iq_j}A_i,\quad p_4=-A_j,\qquad L_{ij}=\sum_{u=1}^4p_u .
\]
The exact dimensionless stiffness for a scalar pin gap is
\[
 \begin{split}
 W&=W_0+(a\Delta)^{-1}P_a,\\
 W_0&=\sum_{(i,j,k)}
  \left[2\operatorname{Re}(S_k^*\cdot L_{ij})+
  \sum_{u<v}\operatorname{Re}(\bar p_u\times p_v)_k\right],\\
 P_a&=\sum_{(i,j,k)}
       \left(|L_{ij}|^2/4+(1-a^2)|(L_{ij})_k|^2/2\right).
 \end{split}
\]
Here \(S_k^*\cdot L_{ij}\) denotes the Hermitian row pairing.
The normalization is four times \(a^2\) times the phase-averaged
coefficient of strain amplitude squared. Second-order changes in the
selected log links occur in periodic first differences, whose unit-lapse
sum vanishes. The cross products come from the quadratic term of the
ordered holonomy. The positive form \(P_a\) is the mixing with the
excited packet in the exact lower level. Direct second differences of
all the signed levels agree with this expression.

This mixing detects **every** nonzero microscopic radiative polarization
at every nonzero momentum. Write \(e=d/|d|\) and \(P=I-ee^t\). The
cross-product transformation under diagonal \(U\) gives
\[
 \sum|L_{ij}|^2=\|[f]_\times S[b]_\times\|_F^2
                =\ell^2\|T U^2P\|_F^2 .
\]
For unit \(T\), the last factor has a uniform strictly positive lower
bound. To see this, suppose it vanishes. Since \(U^2P\) has rank two,
\(T\) has rank one. A complex symmetric, transverse rank-one traceless
matrix is proportional to \(vv^t\) for an isotropic vector
\(v^tv=0\), \(v^te=0\). The equation \(v^t U^2P=0\) requires
\(v\) proportional to \(U^{-2}e\). Consequently the probability
weights \(w_i=e_i^2\) and phases \(z_i=e^{iq_i}\) obey
\(\sum w_i z_i=\sum w_i z_i^2=0\).
The matrix with rows \(\sqrt{w_i}(1,z_i,z_i^2)\) then has
orthonormal columns. Its rows must also be orthonormal. This requires
all three weights to equal \(1/3\) and all three phases to be distinct.
But \(w_i\propto1-\cos q_i\), so equal weights put the three phases
on one vertical line intersecting the circle in at most two points.
At \(q\to0\) the factor tends to one uniformly since \(U^2\to I\)
and \(TP=T\). Compactness now supplies the uniform lower bound, also
on the faces of the folded Brillouin cube.

For smooth waves \(W_0=\ell+O(\ell^{3/2})\) uniformly for unit
radiative \(T\). In the formula above replace \(S\) by \(T\),
the shifts by one, and \(b,f\) by \(id\) in their first nonzero
terms. The resulting continuum quadratic form is rotationally invariant
and equals \(\ell\), as evaluated on either axial polarization.
Errors follow from \(U-I=O(\sqrt\ell)\) and
\(b-id,f-id=O(\ell)\). At the checkerboard, in contrast, stability
requires \((a\Delta)^{-1}\ge3/(5-3a^2)\).
This gives a necessary condition on changing the original scalar gap.

### A local pair of excitation bands separates the two scales

A uniform inverse gap of order \(a\) also changes the phase of
smoothly moving rods. This can be tested with exactly flat holonomy,
where the signed transport vanishes. Choose a real Gaussian coordinate
\(X\) of variance one, and on each vertex drive the closed tagged
state \(u(t)=(\sqrt{1-a^2},a\exp[i b(t)X]f_0)\). Choose its active
Gaussian centered at \(X=0\); this is obtained by moving the momentum
rod in a centered direction of the packet. The exact instantaneous
energy of \(\Delta(1-|u\rangle\langle u|)\) is zero, its Berry
connection vanishes, and \(\|\dot u\|^2=a^2\dot b^2\). For
\(\Delta=1/(\lambda a)\), fixed \(\lambda>0\), the true evolution
on \(a^{-3}\) independent vertices in unit volume acquires the limiting
phase \(+\lambda\int\dot b^2 dt\) in the exponent of \(e^{i\phi}\).
For example, \(b=.6\sin^4(\pi t)\) on a unit time interval gives
2.22066 at \(\lambda=1\); the direct oscillator read was 2.23111
at \(a=1/128\).

For a proof, use a parallel unit vector \(u\), with derivatives through
order four of size \(O(a)\), vanishing through order three at the
endpoints. Put \(Q=1-|u\rangle\langle u|\), start with \(v_0=u\),
and use \(v_j=iQ\dot v_{j-1}/\Delta\) up to \(j=3\). Apply
Schrödinger's equation to \(e^{i\int\|\dot u\|^2/\Delta}
\sum_{j=0}^3v_j\). The projected derivative of \(v_1\) supplies
the displayed phase since \(\langle u,\ddot u\rangle=-\|\dot u\|^2\).
The projected derivatives of \(v_2,v_3\) are \(O(a^2/\Delta^2)\)
or smaller by orthogonality. The remaining perpendicular derivative
is \(O(a/\Delta^3)\). Thus the per-vertex residual and final error
are \(O(a^4)\). Telescoping over the independent vertices gives a
vanishing joint error. A uniform pin gap that supplies leading
cutoff-scale stiffness can therefore introduce a finite extra temporal
term, already with identity holonomy.

A dispersive fast Hamiltonian avoids this tradeoff at the level of
the static shear Hessian and the quadratic response to smooth pin
velocities. For each rotation port keep the vertex excitation channel
\(x\), introduce three bond channels \(y_i\) on the same lattice,
and use the positive local form
\[
 a^{-4}\|x-Gy\|^2+(\lambda a)^{-1}\|y\|^2,
 \qquad G=\operatorname{div}_{\rm lat} .
\]
Here \(G\) is an **undivided** nearest-neighbor difference, and
\(GG^\dagger\) has Fourier symbol \(\ell\). The form can be built
from local lowering operators with a common product vacuum and with
identically labeled excitation flavors on neighboring bonds. On the
one-excitation sector its inverse in the original read channel is
exactly
\[
 (H_{\rm fast}^{-1})_{xx}=a^4 I+\lambda a GG^\dagger .
\]
This follows by inverting the triangular change \((x,y)\mapsto(x-Gy,y)\).
The band has a gap of at least a constant times
\(\min(a^{-4},1/(\lambda a))\), uniformly in volume. The same
quadratic-form lower bound holds on lowering operators in the full
finite-cell realization. The product vacuum is annihilated by all of
them. At identity holonomy the first-order force excites just the
original vertex channel. Thus ordinary lower-level perturbation theory
gives the **exact** modified homogeneous-background Hessian
\[
 W_{\rm new}=W_0+(a^3+\lambda\ell)P_a .
\]
The complementary-packet tangent is to be identified equally at
translated sites of the same flat ring type. Several real tangent
components simply give identical copies of the fast band.
In the full Hilbert space use a complete orthonormal family for the
nonvacuum vertex excitations, or retain the original \(a^{-4}\) gap on
every unused flavor. Bond sites likewise have a unique vacuum and a
gap on every other state. This specification rules out additional dark
zero modes. The local sums over flavors are the corresponding bounded
site projections and partial isometries.

There exists a single finite \(\lambda\) independent of the mesh for
which \(W_{\rm new}\ge\ell/2\) on *every* physical spin wavevector
and polarization for \(0<a\le1\). At small \(\ell\) this follows
from the uniform expansion of \(W_0\). Away from zero use the strictly
positive lower bound \(P_a\ge\sum|L|^2/4\), continuity and compactness.
For example take one plus the supremum of
\((\ell/2-W_0)_+/(\ell\sum|L|^2/4)\) over unit radiative strains
and nonzero momenta. This proves existence; a numerical survey of 207
momenta at \(a=.01,\lambda=1\) found a smallest relative stiffness
of 0.90153 and does not certify the optimal coupling. At smooth fixed
physical momentum the new contribution is \(O(\lambda\ell^3)\)
in dimensionless units. The two massless wave speeds therefore retain
their original leading limits.

In the quadratic adiabatic response the phase coefficient of a
smooth excitation velocity \(v_x=a v(x)\) is the sum
\(a^4\|v_x\|^2+\lambda a\|G^\dagger v_x\|^2\).
In fixed three-dimensional volume these terms are \(O(a^3)\) and
\(O(a^2)\), respectively. The second term vanishes exactly for a
uniform velocity with identically transported tangent labels. This
statement is a susceptibility bound at the homogeneous reference.
The next calculation includes the finite-time evolution once a transport
of the neighboring flavors on changing coframes is specified. The bond excitations and their couplings are
explicit additional microscopic dynamics. Stability does not select
them uniquely or establish the interacting constraints.

### Joint finite-time evolution on prescribed smooth histories

There is a stronger dynamical check when the comparisons between
neighboring excitation flavors are specified. Use the bounded local unitary
that carries a fixed reference packet to the desired tagged packet at each
vertex. For example use the unitary of the two overlapping one-dimensional
projectors, with the scalar phase chosen to carry the vectors themselves.
Their overlaps with the inactive reference vector are
\(\sqrt{1-a^2}>0\), uniformly away from zero as \(a\to0\).
Spatial and temporal smooth derivatives of the nonconstant part of
this unitary are \(O(a)\) for bounded smooth Gaussian rod histories.
Use this same identification for the couplings of the added bonds. This
prescribes how the modified detector is assembled as the rods change.
In the resulting moving frame the positive excitation Hamiltonian
\(H_0\) and its product vacuum \(\Omega\) are constant.

The remaining frame and compact hopping terms are a sum of onsite
operators \(V(t)\). Put \(E(t)=\langle\Omega,V(t)\Omega\rangle\).
Then \((V-E)\Omega\) is a *single* vertex excitation with coefficient
field \(v_x\). The time derivative of the frame supplies \(O(a)\)
per vertex. For a smooth holonomy \(W=1+O(a^2)\) the local hopping
supplies \(O(a^2)\): its off-diagonal vector is the component of
\((T(W)-1)\Omega_x/(2ia)\) orthogonal to the tagged packet.
The active branch of amplitude \(a\) is a smooth vector for the
rotation group. These size bounds hold with smooth spatial derivatives
of the underlying control fields and one more time derivative. Thus in
a fixed spatial volume,
\[
 \|v_x\|=O(a^{-1/2}),\quad
 \|G^\dagger v_x\|=O(a^{1/2}),\quad
 \|GG^\dagger v_x\|=O(a^{3/2}),
\]
and likewise for \(\dot v_x\). These are estimates for smooth prescribed
histories; lattice-scale quantum fluctuations of the rods need not
satisfy them.

Let \(Y=H_0^{-1}(V-E)\Omega\) with the inverse taken orthogonal to the
vacuum. Its vertex and bond components are exactly
\[
 Y_x=a^4v_x+\lambda aGG^\dagger v_x,\qquad
 Y_y=\lambda aG^\dagger v_x .
\]
In particular \(\|Y\|+\|\dot Y\|=O(a^{3/2})\).
On the one-excitation sector,
\(\|V-E\|_{1\to\mathrm{all}}\le C(1+\|v_x\|)\).
The part preserving the excitation acts at its occupied site and has
bounded norm in the chosen local frames. The sum of the creation
terms is a hard-core compression of creation with wavefunction \(v_x\),
with norm at most \(\sqrt 2\|v_x\|\) from one particle; the adjoint
annihilation part has norm at most \(\|v_x\|\). Equivalently these
bounds follow by summing over the two possible occupied sites of
each final pair. The subtraction of \(E\) removes every unoccupied
site's scalar contribution. Applying the full time-dependent Hamiltonian
to \(\exp[-i\int_0^t E](\Omega-Y)\) gives residual bounded by
\(\|\dot Y\|+\|(V-E)Y\|=O(a)\). Unitarity now gives a joint
state-norm error \(O_T(a)\) uniformly on bounded time intervals,
including the initial and final corrections. No projection during the
time evolution has been used. Direct hard-core calculations on 16, 64
and 256 states verified the one-excitation inverse and the full
time-evolution bound.

The phase in this check is the *original* sum of the local tagged
expectations and the frame Berry terms. Thus the extra bond band can
preserve the previously derived smooth spatial curvature phase while
stabilizing all cutoff TT modes. If identical smoothness, transport
and pin constructions are supplied for the temporal readouts, the
same estimate applies to their finite sum. Establishing the distribution
and dynamics of the rods and lapse from one autonomous microscopic
vacuum, and obtaining the full nonlinear constraint algebra, remain
independent problems.

[Three-dimensional compact Hessian, band susceptibility and flat-pin time evolution](scripts/tensor_packet_oblique_spring.py)

### Restoring the quantum spread of the selected rotations

The fixed-width rotation vacuum gives an additional test of the bond
construction. On uniform rods \(e\) let \(M_{ia,jb}=\epsilon_{ijk}
\epsilon_{abc}e_{kc}\). The independently pinned sites have zero mean
rotation and covariance \(\sigma^2 C(e)\), \(C(e)=|M|^{-1}\),
\(\sigma^2=\hbar/(2\lambda_{\rm rot})\) in the original mass-one
normalization. Compute the second-order energy contribution carried by
the excited packet band, with the sign of the spatial curvature readout.
The part proportional to its dispersive susceptibility \(\lambda\)
has a nonzero limit even for a constant coframe.

For one ring write
\(K_{ij}=\delta_i^+r_j-\delta_j^+r_i\) using undivided differences.
The first log of the ring is \(aK_{ij}\) up to a Gaussian mean-square
\(O(a^2)\) error. In a common flat packet frame let
\(v(W)=(T(W)\Omega-\langle\Omega,T(W)\Omega\rangle\Omega)/(2ia)\).
The squared norm of its linear increment is
\((1+|e_k|^2)|aK_{ij}|^2/16+
 (1-a^2)|e_k\cdot aK_{ij}|^2/4\).
Consequently the term \(\lambda a\sum\|G^\dagger v\|^2\),
per physical volume, tends to \(\lambda\sigma^2 B(e)\), where
\[
 B(e)=\sum_{(i,j,k)}
    \frac{(1+|e_k|^2)\,\mathrm{tr}\, B_{ij}}{16}
               +\sum_{(i,j,k)}\frac{e_k^tB_{ij}e_k}{4},\qquad
 B_{ij}=14(C_{ii}+C_{jj})-8(C_{ij}+C_{ji}).
\]
The \(C_{ij}\) here are the internal three-by-three blocks of the
covariance. For independent sites the Fourier averages giving 14 and 8
are \(\langle\ell|f_i|^2\rangle\) and
\(\langle\ell f_i\bar f_j\rangle\) for distinct axes.
Gaussian moments control the higher rotation terms. This is an
identified contribution in the packet-excited sector. In a joint
second-order calculation each single rotation carries bounded energy on
uniform nonsingular rods, whereas the packet band has gap of order at
least \(a^{-1}\). Inserting that rotation energy in its resolvent
therefore changes the leading coefficient by a relative \(O(a)\)
bound. Other intermediate sectors of a full quantum Hamiltonian need
their own analysis.

Two geometries display the shape dependence explicitly:
\[
 B(f I)=\frac{119}{8 f}+\frac{287}{8} f,\qquad
 B(\operatorname{diag}(e^s,e^{-s},1))
       =\frac{203}{4}+\frac{1351}{18}s^2+O(s^4).
\]
The second coframe has unit volume for every \(s\), so a volume-only
subtraction cannot remove its shear coefficient. The script expands
the positive matrix square root of \(M^2\) through second order using
rational Sylvester equations. It also compares the result with the full
compact packet increment between neighboring random plaquettes,
including the shared Gaussian links; the latter uses the exact overlap
\(\langle\Omega,T(W_1^\dagger W_2)\Omega\rangle\).
Positivity obtained at the mean of the rotation pin alone would
miss this term.

An explicitly different resource limit gives a joint finite-time statement
even with operator-valued rotations. Use the original force-squared
Gaussian pin with oscillator mass \(m_a=a^4\), frequency scale
\(\nu_a=a^{-10}\) and fermionic zero-point cancellation. Its mean
\(\bar r=-M^{-1}J\) stays unchanged, its covariance becomes
\(\hbar |M|^{-1}/(2m_a\nu_a)=O(a^6)\), and its excitation gap is
at least \(c\nu_a\) on a bounded smooth family of nondegenerate
coframes. Both the frequency and mass scalings are added assumptions.
They suppress the computed shape bias without imposing an infinite
time-evolution cost for translating the centers.

Here are the joint norm estimates, with \(\hbar=1\) and on a smooth
contractible time chart. For each rotation site use its parallel ground
\(u\) and \(u+iS\dot u\), where \(S\) is the reduced resolvent of
the exact harmonic pin. A time derivative of the translated,
rescaled Gaussian costs at most \(O(a^{-3})\) in norm. The first
derivative is a polynomial of degree at most two times that Gaussian,
together with the derivative of its finite fermion ground state. On
these finitely many oscillator levels the reduced inverse is
\(O(\nu_a^{-1})\). In the translated and rescaled coordinates its
derivative within these levels has the same bound because the smooth
matrix \(|M|\) is uniformly invertible. Restoring the changing physical
coordinates costs another \(O(a^{-3})\) derivative. Hence the local
correction is \(O(a^7)\), its time derivative and Schrödinger residual
are \(O(a^4)\), and the centered rotation has rms \(O(a^3)\) even on
this corrected state. The product over \(O(a^{-3})\) sites has bounded
norm and a cumulative residual \(O(a)\). For a rigid moving scalar
center these scalings can also be checked by the exact coherent-state
evolution. At unit speed the joint phase up to a bounded oscillatory
correction is \(m_a t/(2a^3)\) and the negative log fidelity is
bounded by \(2m_a/(a^3\nu_a)\).

Tensor this rotation trial state with the preceding dressed packet state
at the selected mean links. The local difference between the true
hopping with quantum rotations and the hopping at their means has
norm on the trial state bounded by
\(C a\sum_{\rm links}\|(r-\bar r)u_{\rm trial}\|=O(a^4)\).
Indeed each compact link has dimensionless angle \(ar\), the active
component of the pinned packet has amplitude \(a\), and the hopping
prefactor divides by \(a\). The finite-rank hopping only differentiates
transport on this smooth Gaussian vector. Its operator-norm difference
on the packet factor has this bound for fixed classical rotation
coordinates; integration over the corrected rotation state gives the
same rms estimate. Unitarity of the other compact links bounds the
four-factor product. The sum over plaquettes gives \(O(a)\).
Duhamel's formula thus establishes the same unit-norm return and smooth
phase to \(O_T(a)\) on the *joint* fast rotation and packet system,
for prescribed smooth rods, bounded time, and the specified dispersive
pin and sharp-rotation scalings. The all-momentum Hessian theorem above
is for the mean-link measurement. This finite-time result concerns
smooth histories and does not prove an all-mode Hessian bound for the
exact interacting ground at each finite spacing. Quantization and
autonomous selection of the coframe itself are still required.

### Positive signed curvature response of the joint fast ground

There is also a resource limit in which the all-momentum stability test
can be made on the exact joint fast ground. The metric remains an external
control. Retain the local vertex and bond Hamiltonian and choose
\(m_a=a^4\) and rms rotation width of order \(a^p\) with \(p>8\);
for example \(p=10\) and \(\nu_a=a^{-24}\). Only the powers are
important here, with \(m_a\nu_a=a^{-2p}\). The preceding finite-time
bound still holds. The inverse gap times two derivatives of a moving
rotation ground costs \(\nu_a^{-1}a^{-2p}=a^4\) per site.

For the static calculation perturb the coframe by a real or complex
polarized plane wave of amplitude parameter \(s\), bounded by one
sitewise before multiplication by \(s\). All bounds below are uniform
in its lattice momentum. In the fast Hilbert space at each prescribed
\(s\), first translate the rotation to its selected mean and whiten
its Gaussian. Transport the finite fermion ground and the tagged packet
to their reference fibers. These are unitary changes of basis at fixed
\(s\). In that basis the rotation Hamiltonian is a sum of oscillator
number forms with positive frequency matrices \(\nu_a |M|\), together
with its gapped fermion excitations. Its ground is fixed and its first two
form derivatives at flat coframe are bounded by a constant times the
unperturbed number energy. One can use smooth frames for the positive
and negative spectral *subspaces* of \(M\); no choice of individual
eigenvectors at a degenerate frequency is required.

Let \(H_{\rm m}(s)\) use the *mean* rotation in the compact hopping
but retain the entire fast oscillator and vertex/bond Hilbert space.
Let \(H(s)\) use the actual rotation in that hopping. The undivided
lattice differences defining \(a\bar r\) and their first two
\(s\) derivatives are bounded, including on checkerboards. The true
dimensionless links differ from these means by
\(a^{p+1}D(e)y\), where \(y\) are reference oscillator coordinates
and \(D,D',D''\) are bounded on the chosen coframe chart. Group exponentials
have bounded derivatives of any fixed order for real rotation vectors.
In the rank-two signed hopping each differentiated transport acts on
the smooth *active packet*. Its amplitude \(a\) cancels the explicit
\(1/a\). Expanding a difference, and differentiating twice, therefore
bounds the absolute form of the local hopping difference by
\[
 C a^{p+1}\sum_{\text{neighbor pins}}(1+|y|^2)
\]
also for its first two derivatives. Terms with two differentiated noise
factors carry \(a^{2p+2}|y|^2\). The dependence of the packet control
frame and of the smooth Gaussian on the bounded rods obeys the same
estimate. This is a form bound for the whole packet factor, since the
hopping and its adjoint contain the rank-one pin.

At \(s=0\) let \(H_*=H_{\rm m}(0)\) and \(K=1+H_*\).
The product reference is its simple zero eigenvector. The uniform gap
is at least \(c/a\) for sufficiently small \(a\). Write
\(\|D\|_{\rm form}=\|K^{-1/2}D K^{-1/2}\|\). On a fixed volume,
\(\sum_x(1+|y_x|^2)\le C(a^{-3}+N_{\rm rot})\) as forms.
Consequently at zero perturbation, for \(j=0,1,2\),
\[
 \|\partial_s^j(H-H_{\rm m})\|_{\rm form}\le C a^{p-2}.
\]
For \(j=1,2\) the derivatives of \(H_{\rm m}\) have form norm at most
\(C a^{-3}\), from the number form bound and the sum of bounded local
mean-link hoppings. These estimates allow differentiation in the weak
resolvent matrix elements used below. On oscillator test vectors the
pointwise derivatives are ordinary derivatives. Bounds by the same
integrable quadratic form extend the differentiated matrix elements
by approximation, or by dominated convergence for finite difference
quotients on the form domain.

For clarity, surround zero by \(|z|=1/2\). The weighted resolvent
\(K^{1/2}(z-H_*)^{-1}K^{1/2}\) is uniformly bounded there.
Form inversion gives the same bound for \(H(0)\) and an
\(O(a^{p-2})\) difference. Its ground remains simple inside this contour,
by continuous interpolation of the forms; \(H(0)\ge
(1-Ca^{p-2})H_*-Ca^{p-2}\) excludes any lower spectrum outside.
Inserting once- or twice-differentiated forms into the resolvent
identities bounds differences of first derivatives by
\(O(a^{p-5})\) and of second derivatives by \(O(a^{p-8})\).
These estimates also follow from real difference quotients: the
normalized first form differences converge strongly after sandwiching
and the second differences converge on fixed matrix elements. Terms
with two insertions involve only first differences. Integrate around the
contour with weights one and \(z\), taking the matrix element in the fixed
reference vacuum. Their ratio is the simple eigenvalue; the denominator
is near one at \(s=0\). The quotient rule therefore yields
\[
 |\partial_s^2 E_{\rm joint}(0)-\partial_s^2 E_{\rm mean}(0)|
       \le C a^{p-8}
\]
in total energy on the fixed physical torus, uniformly for each bounded
Fourier input of the stated normalization. The mean-reference Hessian is
exactly the band calculation because its transported rotation number
forms annihilate the fixed vacuum.

For unit TT modes the mean signed stiffness in physical units is bounded
below by a positive constant times \(\ell/a^2\) when \(\lambda\) obeys
the sufficient condition above. Every nonzero lattice momentum has
\(\ell/a^2\ge c>0\) on this fixed torus. The joint-ground correction
therefore preserves a positive, volume-normalized stiffness on all these
modes for sufficiently fine meshes. Translation invariance makes the
flat Hessian diagonal in momentum and polarization testing bounds its
two-by-two blocks. This calculation pertains to curvature as a control
response of the joint *fast* vacuum. It supplies neither an autonomous
coframe Hamiltonian nor a unique value or microscopic origin of the
bond parameter or the hierarchy of pin frequencies.

[Exact rotation-bias coefficients, compact Gaussian check and moving-center fidelity](scripts/tensor_packet_band_rotation_bias.py)

### Why passive level repulsion alone cannot give the coframe a positive spring

The signed curvature in the preceding calculation is **minus the measured
fast ground energy**. If the slow coframe simply acquires the ordinary
Born–Oppenheimer ground energy as its potential, virtual excitations
have the opposite sign. There is an obstruction for this passive
implementation even if its excited spectrum is completely redesigned.

Consider the three outgoing plaquettes at the selected mean links,
with the native component placements above. Allow arbitrary gapped
auxiliaries and positive microscopic channel weights. Assume the unforced
fast ground, after transporting its control frame, has energy zero for
all coframes, and the only term with nonzero direct coframe curvature
is the signed compact hopping in those plaquettes. In a given plaquette
orientation every tag gain contributes the same bare \(W_0\) quadratic
form up to its signed linear slope. Indeed \(\operatorname{Im}\chi(W)\)
has only an odd linear and higher cubic dependence on the small
axis-angle for a fixed complementary rod; the ordered holonomy and
varying rod supply its quadratic coframe terms. Changing a fixed
tag magnitude therefore does not change their relative coefficients.
Sum the signed slopes, with any required overall convention, to give
a real coefficient \(c_{ij}\) for each plane.

For a plane-wave control \(s\) about the flat coframe, passivity gives
the exact Hessian of the ordinary eigenenergy as the direct Hessian
minus
\[
  2\big\|(H_0-E_0)^{-1/2}_{\perp}(1-P_0)H'(0)\Omega\big\|^2 .
\]
This follows by differentiating the simple isolated ground eigenvalue.
The result holds when the applied sources interfere through a common
positive fast Hamiltonian. Destructive interference can remove part
of the square, but cannot change its sign.

For identical plane coefficients the direct curvature has sign
\(\operatorname{sgn}(c)\) on an axial polarization and the opposite
sign on the oblique checkerboard above. The obstruction also holds with
unequal \(c_{xy},c_{yz},c_{zx}\). Sum the three cyclic permutations of
an axial probe at the same nonzero lattice angle. By cyclic symmetry
the three plane contributions occur equally often; the direct stiffness
ratios sum to \(c_{xy}+c_{yz}+c_{zx}\) in the normalization \(W_0/\ell\).
Sum the three cyclic permutations of the checkerboard probe instead.
The direct ratios sum to \(-3(c_{xy}+c_{yz}+c_{zx})\). The ratios for
each individual probe receive a nonpositive contribution from its
excited states. Positive physical springs on all three axial probes
thus imply a negative ordinary ground-energy stiffness on at least one
of the three oblique probes. Nearby interior modes give the same test
if a mesh excludes the exact checkerboard.

Consequently the dispersive design stabilizes a **signed observable**
and its controlled use as a prescribed spatial potential. Reading that
observable does not by itself derive a positive autonomous metric
Hamiltonian from the passive detector vacuum. An additional direct
metric-dependent interaction, a change of the microscopic coframe
placement, or a dynamical derivation of how the signed curvature and
time kinetic term enter the effective constraint would change the
hypotheses and needs its own calculation.

### Ordinary ground energy when neighboring Cartan forces share a coordinate

Use the original dimensionless force \(M_x(y-b_x)\), where
\((M_x)_{ia,jb}=\epsilon_{ijk}\epsilon_{abc}e_{kc}(x)\) and
\(b_x=-M_x^{-1}J_x\) with \(J_x\) the backward, undivided curl of the
coframe. Two neighbors \(x,z\) acting on **one** real nine-coordinate
oscillator give the potential
\(\kappa a(\|M_x(y-b_x)\|^2+\|M_z(y-b_z)\|^2)/2\).
Write \(A=M_x^tM_x,\ B=M_z^tM_z\). Completing its square leaves
\[
 \frac{\kappa a}{2}(b_x-b_z)^t(A^{-1}+B^{-1})^{-1}(b_x-b_z).
\]
This is the exact ordinary ground energy if the oscillator has kinetic
energy \(p^2/(2m)\) and nine fermion oscillators with Hamiltonian
\(\hbar\sqrt{\kappa a/m}\,[c^\dagger(A+B)^{1/2}c-
\tfrac12\operatorname{tr}(A+B)^{1/2}]\). The latter cancel the
shape-dependent zero-point energy. For smooth nondegenerate coframes,
\(b_z-b_x=O(a^2)\) gives a total contribution \(O(a^2)\) on fixed volume.
At flat coframe \(A=B\). Its normalized quadratic spring is
\((\kappa/2)\ell\|J\|_F^2\) for the complex Fourier curl \(J=[b]_\times S\).
On three oblique probes the nonlinear cell-by-cell minimizations gave
5.462858674, 3.692940474 and 3.363801123 at unit gain, respectively.
The construction identifies neighboring force coordinates in a prescribed
frame. Compact path transports give an independent implementation with
exact endpoint covariance and a finite auxiliary space.
[Oscillator spectra and nonlinear Cartan force checks](scripts/tensor_packet_shared_cartan_spring.py)

### A positive five-state ground energy from two paths on a square

Use the actual \(SU(2)\) links to form the positive-direction two-step
paths \(U=g_i(x)g_j(x+i)\) and \(V=g_j(x)g_i(x+j)\).
Represent each by its four real unit-quaternion coordinates in
\(\mathbb C^4\). Independent internal rotations at the four sites
cancel at the two intermediate sites and act by the same orthogonal
map on both path vectors. Add one invariant state. Set
\[
 \Delta=a^{-4}+8\kappa a,\qquad w=2\kappa a/\Delta,\qquad
 u=\sqrt{1-w}\,|0\rangle+\sqrt w\,|U\rangle,\qquad
 v=\sqrt{1-w}\,|0\rangle+\sqrt w\,|V\rangle.
\]
The proposed microscopic interaction is the sum
\(K=\Delta(2I-|u\rangle\langle u|-|v\rangle\langle v|)\) on each
square. Both positive pins act on the **same** five states. Writing
\(c=\langle u,v\rangle=1-w+w\operatorname{Re}(UV^{-1})\)
gives \(c\ge1-2w>1/2\). Diagonalizing on \(u+v,u-v\) and their
orthogonal complement gives
\[
 E_0=\kappa a\|U-V\|^2=2\kappa a
       \left(1-\tfrac12\operatorname{tr}(UV^{-1})\right),\qquad
 E_1-E_0=2\Delta c\ge\Delta.
\]
The same formulas hold when the two paths coincide. Independent endpoint
frame rotations conjugate the entire Hamiltonian. The resulting potential
is the usual Wilson plaquette term. This calculation realizes it as
the **ordinary lowest level** of the specified pair of local path pins.
[Wilson's lattice gauge action](https://doi.org/10.1103/PhysRevD.10.2445)

Reverse the odd hopping in the original compact curvature port so
its ordinary direct stiffness is \(W_0\). Its ground-energy mixing
still reduces the stiffness by \(a^3P_a\). The auxiliary pins are
independent of the original packet conditional on the links. The
dimensionless quadratic spring of the combined ordinary ground
at the selected links is therefore
\[
 W_{\rm pass}=W_0-a^3P_a+\frac{\kappa}{2}\sum_{i<j}|L_{ij}|^2 .
\]
The factor \(1/2\) includes the quaternion half angle, the real-wave
phase average, and the \(4a^2\) normalization above. For native TT
waves, \(\sum|L_{ij}|^2=\ell\|J\|_F^2\). Indeed \(A=J^t=-S[b]_\times\)
and \(\bar f^{\,t}S=-i d^tTU=0\). For a general symmetric strain
the squared curl is \(\ell\|J\|_F^2-\|\bar f^{\,t}A\|^2\).
The two implementations have the same radiative Hessian and generally
different extensions to other strains.

For \(0<a\le1\), \(P_a\le(3/4)\sum|L_{ij}|^2\). The small-momentum
expansion above gives \(W_0=\ell+O(\ell^{3/2})\), uniformly on unit TT
strains. Away from zero the squared curl has a strictly positive lower
bound on this compact unit bundle. Thus a **fixed finite gain**
\[
 \kappa\ \ge\ \tfrac32+
 2\sup_{q\ne0,\,\|T\|=1}\frac{(\ell/2-W_0)_+}{\sum|L_{ij}|^2}
\]
suffices for \(W_{\rm pass}\ge\ell/2\) on both polarizations at every
nonzero lattice momentum and at every spacing in this range. On the
checkerboard the exact stiffness divided by \(\ell\) is
\(-3-a^3(5-3a^2)+4\kappa\). Numerical results at unit gain are examples
only. Positivity and smooth matching allow a whole interval of gains.

A coarse explicit gain follows from a quantitative version of the curl
bound. Put \(n=d/\sqrt\ell,\ v=U^2n,\ m_j=\sum_i n_i^2e^{ijq_i}\).
On the transverse plane the two complex helicity tensors are the
squares of the two orthonormal circular vectors. Thus for unit \(T\)
the minimum \(\rho\) of \(\|TU^2P\|^2=1-\|Tv\|^2\) is one minus
the larger circular component weight of \(Pv\). In a real orthonormal
basis of the plane those two weights have sum \(\|Pv\|^2=1-|m_1|^2\)
and product \(|(Pv)^t(Pv)|^2/4=|m_2-m_1^2|^2/4\). Consequently,
with \(t=|m_1|^2\),
\[
 \rho=\tfrac12[1+t-\sqrt{(1-t)^2-|m_2-m_1^2|^2}]
 \ \ge\ t+|m_2-m_1^2|^2/4 .
\]
In particular \(\delta=\max(|m_1|,|m_2|)\le2\sqrt\rho\), since
\(t+2\sqrt{\rho-t}\le2\sqrt\rho\) for \(0\le t\le\rho\le1\).
Take the matrix with rows \(|n_i|(1,e^{iq_i},e^{2iq_i})\).
Its column Gram matrix differs from identity in norm by at most
\(2\delta\), hence so does its row Gram. This gives
\(|3n_i^2-1|\le2\delta\). Since \(n_i^2\) is proportional to
\(1-\cos q_i\) and \(\sum(1-\cos q_i)\le6\), any two cosines differ
by at most \(8\delta\). Their weighted mean has magnitude at most
\(\delta\), so \(|\cos q_i|\le9\delta\). Then
\(-\operatorname{Re}m_2\ge1-162\delta^2\) implies \(\delta>1/14\).
It follows that \(\sum |L_{ij}|^2\ge\ell^2/784\).

For a numerical bound on the bare form, put \(h=\sqrt\ell\). In
the leading rotationally invariant form replace \(S\) by \(T\) and
both difference vectors by \(id\). Each vector replacement costs
at most \(h^2\) in Euclidean norm and \(\|S-T\|\le2h\).
The error in the rotation matrix is at most \(3h^2\); the error
in its curl is at most \(4h^3\) in Frobenius norm. The entire
strain–curl term therefore differs by at most \(12h^3\).
Each shifted log link differs by at most \(4h^2\), and each actual
or leading log link has norm at most \(h\). The eighteen cross products
cost at most \(144h^3\) more. Thus \(W_0\ge h^2-156h^3\).
Completing the scalar square in \(h\) shows that
\(\kappa=3/2+784\cdot156^2\) suffices for \(W_{\rm pass}\ge\ell/2\).
This deliberately loose bound certifies existence without a momentum scan.

For fixed smooth rods the plaquette mismatch \(U-V=O(a^2)\) and the
added energy is \(O(a^5)\) per square, hence \(O(a^2)\) on fixed volume.
This also holds for the first variation along a fixed smooth family.
In a smooth frame, \(\partial_t U,\partial_t V=O(a)\) on a fixed
time interval. The real instantaneous ground
\((u+v)/\|u+v\|\) has speed \(O(a\sqrt w)=O(a^{7/2})\) and zero Berry
connection. Duhamel's formula applied to the instantaneous eigenvector
with its dynamical phase bounds the total product-state tracking error
by \(O(a^{1/2})\). These statements concern histories of prescribed
coframes.

The interaction also admits the preceding narrow-rotation estimate
when its path variables are operators on the original rotation
oscillators. Assume their dimensionless link fluctuations are
\(a^{p+1}D(e)y\) with the stated two bounded control derivatives and
retain a gap for every original complementary packet flavor. The
norm of a tagged projector variation is at most \(C\sqrt w\) times
the variation of its quaternion. In the transported frame the
single-square difference from its mean-link Hamiltonian, through two
control derivatives, is bounded in form by
\(C\Delta\sqrt w\,a^{p+1}\sum_{\rm neighbors}(1+|y|^2)\).
This uses the bounded first three real derivatives of the compact link
maps and the product rule. With \(\Delta\sqrt w=O(a^{-3/2})\), the
fixed-volume weighted form bound is \(O(a^{p-7/2})\). The first two
derivatives of the combined mean reference have form bound
\(O(a^{-9/2})\) by the local norm bound and the number of squares.
At flat coframe each added port has a unique ground and a gap
at least \(\Delta\). The fixed contour argument above, with at most
two derivative insertions, bounds the total ordinary ground-energy
Hessian difference by \(O(a^{p-25/2})\). Taking \(p>25/2\) therefore
preserves positivity for nonzero torus modes at sufficiently small
spacing. This is one sufficient hierarchy for sharpened rotation pins.
The native fixed-width vacuum and the dynamics of a freely fluctuating
coframe require independent arguments.
[Five-state spectra, endpoint gauge transformations, direct coframe Hessians and time evolution](scripts/tensor_packet_shared_path_spring.py)

### A finite shear energy in the original rotation vacuum

The five-state implementation permits a test at the original, fixed
rotation width. Use unit lapse, a fixed coordinate torus of unit volume,
and a constant diagonal coframe \(e=\operatorname{diag}(x,y,z)>0\).
The original independent harmonic pins have zero means, covariance
\(\sigma^2 C=\sigma^2 |M(e)|^{-1}\), and a strictly positive
single-site gap. Include the reversed compact curvature port and the
two-path register on every outgoing square. The **ordinary joint ground
energy**, after the original oscillator zero-point normalization, satisfies
\[
 E_a(e)=\frac{\sigma^2}{4}
            +\kappa\sigma^2\operatorname{tr}|M(e)|^{-1}+O(a).
\]
The error is uniform on compact families of positive diagonal coframes.
Here the coframe entering the Hamiltonian remains a control.

For the proof, first average over the uncoupled rotation ground.
The signed link sum at first order is
\(K_{ij}=r_i(x)+r_j(x+i)-r_i(x+j)-r_j(x)\).
At a common vertex the covariances \(C_{ij}\) have zero trace for
\(i\ne j\) on diagonal coframes, by the simultaneous spatial and
internal half-turn symmetries. Hence
\(\sum_{i<j}\mathbb E|K_{ij}|^2=4\sigma^2\operatorname{tr} C\).
The quaternion mismatch is \(a K_{ij}/2+O_{L^2}(a^2)\).
In the odd port the linear term has zero mean. In its second-order
ordered product the only correlated pair is \(r_i(x),-r_j(x)\).
Summing its contribution gives
\(-\sigma^2\operatorname{tr}(MC)/4=\sigma^2/4\), since \(M\) has
four positive and five negative eigenvalues throughout this component.
The bounded derivatives of the compact products and Gaussian moments
control the Taylor remainders.

To pass from expectations to the joint ground, each compact pin at
fixed rotations is bounded below by its scalar lowest eigenvalue.
The odd pin's lowest eigenvalue differs from its diagonal expectation
in its original tagged packet by at most \(C a^4\), since its mixing
matrix element is uniformly bounded and its bare gap is \(a^{-4}\).
The new pin's lowest eigenvalue is the exact Wilson energy. Partition
the rotation number Hamiltonian over its incident squares with positive
fixed fractions summing to one. Each resulting local rotation
Hamiltonian has a gap bounded below by \(g>0\) and the product oscillator
vacuum as its simple ground. Add the two scalar potentials on that square.
Their sum is bounded below by \(-Ca\), its vacuum expectation is
\(O(a^3)\), and its vacuum variance is \(O(a^4)\). The variance estimate
uses the \(O_{L^2}(a^2)\) odd diagonal and the \(O_{L^2}(a^3)\) Wilson
energy. The second eigenvalue of the local operator is at least \(g-Ca\).
The spectral variance inequality therefore bounds its lowest eigenvalue
below by its trial mean minus \(O(a^4)\). Summing these operator
inequalities gives a total lower error \(O(a)\), including shared vertices.
For the upper bound use the product rotation vacuum and original optical
packets, and at each rotation coordinate use the normalized real
ground \( (u+v)/\|u+v\| \) of every new register. The rotation derivatives
of each such ground are \(O(a\sqrt w)\). The kinetic cost is \(O(a^4)\)
in total for fixed rotation mass. Cross terms vanish by normalization
and reality. This gives the matching variational upper bound.

For diagonal \(e\), three off-diagonal pairs of the Cartan matrix have
eigenvalues \(\pm x,\pm y,\pm z\). Its remaining three-by-three block
has a positive eigenvalue \(r\) satisfying
\(r^3-(x^2+y^2+z^2)r-2xyz=0\) and two negative eigenvalues. Thus
\[
 \operatorname{tr}|M|^{-1}
 =2(x^{-1}+y^{-1}+z^{-1})+\frac{2}{r}+\frac{x^2+y^2+z^2}{2xyz}.
\]
Along \(x=e^s,\ y=e^{-s},\ z=1\), the trace is
\(17/2+(32/9)s^2+O(s^4)\). These metrics are spatially flat and all
have the same volume. Their limiting energy difference survives both
a constant and a volume subtraction. The coefficient is a derivative
of the **limiting energy function**; energy convergence alone need
not imply convergence of finite-cutoff derivatives.

One can also change the microscopic rotation kinetic energy and test
the same objection without narrowing the vacuum. For example, keep the
force stiffness proportional to \(M^tM\) and give the conjugate rotation
momentum the same positive quadratic form, with a fixed global
normalization that sets the width. Normal order the resulting oscillators,
or supply the matching fermion zero-point term. Their covariance is
exactly \(\sigma^2 I\) for every coframe and their centers are unchanged.
On any fixed smooth nondegenerate periodic coframe at unit lapse the
same local bounds apply. The coframe-dependent means are bounded, and
their neighboring differences are \(O(a)\). The mean-link curvature
energy is the previously calculated spatial curvature response. The
noise contribution to the odd port vanishes to leading order because
different rows at the same site now have zero covariance. The Wilson
noise contribution is \(9\kappa\sigma^2\) per coordinate volume in
the limit, independent of shape. Subtracting this single constant
therefore recovers the static smooth mean-link spatial energy for
this modified microscopic kinetic term. The measured limit on constant
rods distinguishes the two rotation Hamiltonians even when their
classical selected connections coincide. Selection of the rotation
kinetic term, a freely evolving coframe, and variable-lapse closure
remain separate dynamical questions.
[Compact Gaussian checks for fixed and coframe-independent widths](scripts/tensor_packet_shared_path_spring.py)

There is a limited uniqueness statement. Suppose the rotation covariance
is \(h(|M|)\) for one positive scalar function \(h\), the same on every
site. Allow the gain of the new register to take two distinct values.
Require at each gain that the limiting energy density on every uniform
dilation \(e=fI\) has only a calibratable constant and a volume term.
The preceding proof applies at each fixed \(f>0\). Subtract the two
gain equations to isolate the Wilson term, then isolate the odd term.
The eigenvalues \(2f,+f,-f\) of \(M\), with multiplicities \(1,3,5\),
give four real constants satisfying
\[
 8h(f)+h(2f)=A+Bf^3,\qquad f[h(f)-h(2f)]=C+Df^3 .
\]
Elimination gives \(9h(f)=A+Bf^3+C/f+Df^2\). Substituting this
polynomial in powers of \(f\) back into the first identity gives
\(7B=0,\ (17/2)C=0,\ 12D=0\). Thus \(h\) is constant on the
positive axis. No regularity of \(h\) is needed for this algebra.
Within this particular covariance class, independently changing the
square gain while preserving the flat-metric test selects a
coframe-independent vacuum width. The hypothesis about two gains and
the restriction to a scalar spectral function are both material. The
rotation Hamiltonian and the energy normalization must be common to
the two measurements. At a single fixed gain, for example, a bounded
perturbation \(g\) of a constant covariance can satisfy
\[
 (f/2-\kappa)g(2f)=(8\kappa+f/2)g(f).
\]
Set \(g(3\kappa)=1\), propagate on that dyadic orbit and set it to
zero on the other orbits. The orbit misses \(2\kappa\). Its backward
multipliers tend to \(-1/8\), and its forward multipliers in the
large-\(f\) tail equal \(1+O(2^{-n})\). Thus a small multiple added
to a positive constant gives a nonconstant positive covariance that
passes the dilation test at that gain.

For a centered canonical harmonic pin with force stiffness \(M^tM\)
and a positive momentum matrix, constant isotropic ground covariance
in turn fixes the momentum matrix up to one common positive scale.
This follows by applying the quadratic Hamiltonian to its real Gaussian
ground. Equivalently, the resulting oscillator admits one coframe-independent
phase-space rotation interchanging its normalized coordinate and momentum.
This identifies a microscopic symmetry sufficient for the cancellation.
The original Cartan force and its commutation relations alone leave
the momentum matrix free.

### A nonlinear local coframe readout and the one-graviton pole

Consider the Gaussian vacuum obtained in the ordered weak-displacement
and large-spin limits of the [autonomous spin Hamiltonian](PACKET_AUTONOMOUS_RADIATIVE_LIMIT.md).
Fix the physical unit torus, \(L^3\) sites and a nonzero lattice Fourier
mode \(m\). For one of its two radiative eigenpolarizations write
\(\omega_{\rm lat}\) for the lattice frequency and
\(\omega_{\rm phys}=L\omega_{\rm lat}\). The following test also applies
to nonlinear, cutoff-dependent choices of which coframe a local probe
reads in this vacuum.

Let \(X\) contain \(n\) distinct equal-time canonical coordinate components
on a stencil. Translate the same real measurable readout \(F(X)\) to every
site and define its physical Fourier coefficient by the average over
\(L^3\) sites. We allow any \(F\) with finite local vacuum variance.
Write \(C_D=\mathbb E[XX^t]\) for the centered stencil covariance. On
this stencil let \(v\) be the selected Fourier polarization vector
including its site phases, so \(\|v\|^2\le n\). Then
\[
 Z_F(m):=2\omega_{\rm phys}
     |\langle 1_{m}|\widehat F_m|0\rangle|^2
 \ \le\ \frac{\operatorname{Var}(F)}{L^2}\,v^\dagger C_D^{-1}v.
\]
To prove it, in the Schrödinger representation the one-particle
wavefunction divided by the vacuum wavefunction is a linear Gaussian
variable \(Y\) of unit second moment. Its cross-covariance with
\(X\) is \(v/\sqrt{2L^3\omega_{\rm lat}}\), up to conjugation of the
Fourier convention. Conditional expectation onto \(X\) gives a linear
regression with coefficients \(C_D^{-1}v/\sqrt{2L^3\omega_{\rm lat}}\).
Subtract \(\mathbb EF\), pair \(F\) with this regression, and apply
Cauchy–Schwarz. Translation invariance cancels the phases in the
Fourier average with the corresponding choice of \(m\). For a real
component of the mode the optimizing unit-variance readout is the
normalized linear regression itself. This proof also covers
discontinuous readouts.

The full coordinate covariance, including the frozen normal oscillator
vacuum, has a mesh-independent lower bound \(c I\). In Fourier space
the normal variances are \(1/2\); the TT variances are
\(1/(2\omega_{\rm lat})\) with \(\omega_{\rm lat}\) uniformly bounded
above by boundedness of the spring symbol and a fixed gain. The six
homogeneous modes have variance \(L^2/2\). Any principal submatrix
therefore satisfies \(C_D\ge cI\). It follows, for even one fixed
nonzero physical momentum, that
\[
 Z_F(m)\le \frac{n\,\operatorname{Var}(F)}{cL^2}.
\]
Thus the vanishing metric residue in the linear coframe readout persists
for **every fixed-stencil coordinate readout of uniformly bounded
variance** in this Gaussian tangent theory. A field renormalization,
a growing support or a different microscopic vacuum changes a hypothesis.
The bound concerns the one-graviton pole, with no claim about multiparticle
spectral weight or momentum-dependent, time-extended detectors.
[Two-site nonlinear Gaussian check](scripts/tensor_packet_autonomous_hessian.py)

## What the original quintet vacuum actually measures

A single four-spin cell contains two singlets, three spin-one copies
and one spin-two quintet. Three one-cell triplets alone would give
three replica directions. At fixed positive Gram matrix a column
would then lie on the boundary ellipsoid and have zero probability
in a sufficiently small central contact. The five elementary
*quintet flavors* offer another possibility with different
transformation properties.

In the original hopping model let \(b_a=|\Omega\rangle\langle a|\)
for the five quintet states. The onsite gaps are proportional to
the identity within the quintet. The hopping sums its two-site
transitions over all five flavors. Therefore the exact Hamiltonian
commutes with a common \(U(5)\) acting on every quintet and acting as
the identity on the remaining local states. The vacuum is invariant.
Take three independent block quadratures as the three rows of \(X\),
with the quintet flavor as column. Alternatively the three centered
spatial differences on a cubic lattice transform as a vector under
its point group, and disjoint opposite-site pairs give independent
Gaussian rows in the product vacuum. In a block of \(n\) microscopic
cells with normalized collective quadratures
\(Q_a=n^{-1/2}\sum_{k}(b_{ka}+b_{ka}^\dagger)\), the exact vacuum
characteristic function for one direction \(u\) is
\(\cos(|u|/\sqrt n)^n\). Thus the limit has five independent
standard Gaussian coordinates. The ordered joint moments converge
to their commuting Gaussian moments: only disjoint pairs of cell
indexes survive at leading order, with single-cell covariance
\(\delta_{ab}\). The finite-block flavor quadratures need not
commute.

The preceding five-direction finite-contact identity consequently
holds in the original vacuum's *collective limit* when conditioning
on the measured Gram. More generally, averaging a single site's
contact over the global real \(O(5)\) rotates a unit choice of
flavor over \(S^4\). It gives the same function of the local Gram
matrix on the invariant sector, even with other blocks present.
This claim holds for a single local insertion. Averaging multiple
contacts over the same global rotation does not make their internal
directions independent.

There is an exact obstruction to interpreting this readout as the
already observed one-particle graviton. A symmetrically ordered Gram
matrix of the quintet quadratures is even under the microscopic
\(-I\) on the quintet. The genuine product vacuum has even parity
and the entire one-quintet band has odd parity. All vacuum-to-one
matrix elements of the Gram vanish at *every* finite cutoff. On a
smooth affine background for the spatial-difference construction,
\(X_{ia}=\partial_i Q_a=v_{ia}\) constant, one likewise obtains
\(\delta q_{ij}=\partial_i\xi_j+\partial_j\xi_i\), where
\(\xi_i=v_{ia}\,\delta Q_a/5\). The TT projection vanishes
at nonzero momentum. The direct 256-state check gives global
flavor commutator norm \(3.3\,10^{-15}\), one-particle Gram form
factor \(3.3\,10^{-17}\), and a nonzero two-particle form factor.

The original hard-core hopping supplies no isolated two-particle
band to replace it. In the vacuum/quintet sector there is at most
one particle per physical site. The two-body Hamiltonian is the
sum of two free hopping operators compressed to distinct sites.
At fixed total momentum this excludes one relative-coordinate
site per relevant flavor. On the infinite homogeneous lattice
the essential spectrum retains the free interval by stability
under finite-rank perturbations, while the compression bounds
every Rayleigh quotient between the free endpoints. Thus no
isolated composite band can split away on either side. This
statement concerns the original hard-core seed, before the
addition of any attractive or clock-controlled interactions.

Closing the gap parameter \(\mu\) also fails to generate a
finite-density polarized vacuum for this model. At \(\mu=0\)
a frustration-free state obeys
\((b_{xa}-b_{ya})\psi=0\) for each neighboring pair and flavor.
On a connected graph the equality holds between every pair of
sites. The hard-core identity \(b_{xb}b_{xa}=0\) now gives
\(b_{xb}b_{ya}\psi=0\) for every pair. With the other on-site gaps
positive the ground sector consequently contains only the empty
state and the five spatially uniform one-particle states. The two-site
full-spin matrix has exactly these six zeros. In an infinite-volume
frustration-free state the same argument in its GNS representation
bounds the expected number in every finite region by one. The
one-site occupation is the same everywhere by the lowering equality.
It must vanish, so the local state is the original empty product.
This excludes an ordered frustration-free branch that would give
the Gram an odd linear response. Dynamical identification of an
independent propagating trace/metric and construction of the
detector Hamiltonian from the original interactions remain open.
[Original four-spin operators](MICROSCOPIC_SPIN_TWO_SEED.md)

There is also a density bound for states close to the gapless vacuum.
Let \(\rho\) be the mean quintet occupation and \(e\) the mean positive
hopping energy per site, divided by the hopping strength, summing
positive-direction bonds. Translation averages may be used. For a
pair at graph distance \(r\), the hard-core identity and
\(\sum_b b_{xb}^\dagger b_{xb}=P_{2,x}\le I\) give
\[
 \langle n_xn_y\rangle
   =\sum_{a,b}\|b_{xb}(b_{ya}-b_{xa})\psi\|^2
   \le\sum_a\|(b_{ya}-b_{xa})\psi\|^2.
\]
After telescoping along a path, Cauchy–Schwarz and averaging all its
translates bound the right side by \(r^2 e\). In a cubic box of side
\(L\), \(N_{\rm box}=\sum n_x\) satisfies \(\langle N_{\rm box}\rangle^2
\le\langle N_{\rm box}^2\rangle\). Its coincident terms contribute
\(\rho L^3\) and the distinct terms are bounded by \(9L^8e\).
Consequently \(\rho^2\le\rho/L^3+9L^2e\). For \(0<\rho\le1\) and
\(L=\lceil(2/\rho)^{1/3}\rceil\) this yields
\[
 e\ge \frac{\rho^{8/3}}{72\,2^{2/3}}.
\]
A finite periodic system must accommodate the selected box. This
bound is deliberately nonsharp. It rules out any finite limiting
occupation, and hence a nonzero local quintet expectation, in a
sequence with vanishing hopping energy density on growing tori.

## Direct two-clock measurement on the original quintet band

There is a check of the *actual microscopic clock commutator* that is
insensitive to the placement of the lapse along a link. Let
\(H[f]\) be a local translation-covariant modulation of the bare
Hamiltonian with \(H[1]=H\), and let \(f_k(x)=e^{ik\cdot x}\).
The two real sinusoidal clock probes give this complex combination.
Inside its exact single-quintet band,
\[
 \langle p+k|[H[1],H[f_k]]|p\rangle
   =[E(p+k)-E(p)]\langle p+k|H[f_k]|p\rangle .
\]
Finite spatial range makes the second factor continuous at
\(k=0\), where it equals \(E(p)\). Therefore its first derivative
in the modulation wave vector is determined entirely by the
unperturbed vacuum excitation spectrum:
\[
 \langle p+k|[H[1],H[f_k]]|p\rangle
       = k\cdot E(p)\nabla_p E(p)+O(|k|^2).
\]
Flat continuum hypersurface-deformation kinematics with physical
translation momentum \(p\) require \(E(p)\partial_i E(p)=c^2 p_i\)
through the tested momentum region. Integration of this condition
gives \(E(p)^2=E(0)^2+c^2|p|^2\). It is a necessary on-band
diagnostic. It does not address general off-shell constraints or
force endpoint conventions for nonlinear clocks.

The original one-particle energy is
\(E(p)=\mu+2g\sum_i(1-\cos p_i)\). With gap tuned to zero the measured
vector is \(2g^2|p|^2p+O(|p|^5)\). It has zero limiting translation
gain for any nonzero proposed continuum speed in fixed lattice
units. For example, assigning the endpoint weights \(1-\xi,\xi\)
gives the explicit form factor
\[
 h(p+k,p)=\mu+g\sum_i (1-\xi+\xi e^{ik_i})
 (1-e^{-i(p_i+k_i)})(1-e^{ip_i}),
\]
and every fixed \(\xi\) yields the same leading commutator. On a
47-site microscopic hopping matrix with mid-link clocks the
finite-plane-wave error is \(5\,10^{-17}\). At \(g=0.7\) the
apparent translation gain along an axis goes from 0.150627 at
momentum 0.4 to 0.002448 at momentum 0.05. A separate tensor-wave
parent with linear infrared dispersion can pass this leading test.
The calculation fixes which bare-Hamiltonian assumption makes
the single-particle clock test fail.

## Disjoint clock profiles on the transverse-traceless wave space

For the free constrained wave parent the dispersion satisfies
\(E^2=r+4\sum_i\sin^2(p_i/2)\), so \(E\partial_i E=\sin p_i\)
even before the continuum limit. A stronger two-clock measurement
exhibits a surviving obstruction for the quadratic energy after
projection to the physical TT fields.

Take the continuum \(2\pi\)-periodic box and the explicit compressed
generator
\[
 H[N]=\tfrac12\int N\{p_{ij}p_{ij}+
                            \partial_k h_{ij}\partial_k h_{ij}\}.
\]
The TT Dirac bracket projects the canonical variational derivatives
with the orthogonal Fourier projector \(\Pi\). The same reduced
quadratic form is obtained by compressing a free oscillator energy
with the orthogonal oscillators in their fixed Gaussian vacuum, up
to an additive constant. Consider \(z\)-independent tensors with
only \(xz,zx,yz,zy\) entries. Writing these entries as the components
of a two-vector divided by \(\sqrt2\) makes the norms isometric.
On this subspace \(\Pi\) is ordinary two-dimensional transverse
projection \(I-\nabla\Delta^{-1}\operatorname{div}\).
Choose the divergence-free canonical data
\[
 h=(\cos y,0),\qquad p=(\cos x\cos y,\sin x\sin y).
\]
Let both lapse profiles \(N,M\) depend only on \(x\) and have
disjoint supports. The potential-energy variation is \(Nh\),
and \(\operatorname{div}(Mp)=M'(x)\cos x\cos y\). Averaging over
\(y,z\) and integrating over \(x\) gives the bracket
\[
 \frac12\int N'(x)M'(s)G(x-s)(\cos s-\cos x)\,dx\,ds ,
 \qquad
 G(d)=-\frac{\cosh(\pi-|d|)}{2\sinh\pi},\quad |d|\le\pi .
\]
Here \(G\) is the Green function of \(\partial_x^2-1\) with periodic
boundary conditions. Take nonnegative smooth unit-integral bumps
concentrating at 0 and \(\pi\). Both integrations can be moved off
the derivatives of the bumps because their supports remain separated.
At \((0,\pi)\) the mixed derivative of the smooth kernel is
\(2G(\pi)\), using \(G''=G\) away from zero. Thus the limiting bracket
is \(-1/(2\sinh\pi)=-0.04329477\). Smooth finite bumps of half-width
0.16 already give \(-0.04320660\) from independent Fourier projection
and real-space integration. Meanwhile \(N\nabla M-M\nabla N\) is
identically zero.

This is a failure of the displayed intrinsic *reduced* two-clock
generators. The unprojected microscopic Hamiltonian is local, so
local terms with sufficiently separated supports still commute.
Projection and taking a commutator are different operations.
Moreover, reduced gauge-fixed GR itself can have nonlocal brackets.
The result shows why the two TT waves, the successful uniform-clock
test and the specified quadratic projected energy cannot establish
the *unreduced* hypersurface-deformation algebra. Different
clock improvements or restoration of normal/gauge dynamics require
an independent test.
[Direct Fourier and disjoint-support tests](scripts/tensor_plucker_coframe_exchange.py)

The compensating contribution has a direct pulse diagnostic. For
an orthogonal slow projector \(P\), let \(Q=I-P\) and take commuting
local clock operators \(A,B\) with separated supports. On the slow
space the identity
\[
 [PAP,PBP]=-P(AQB-BQA)P
\]
follows by inserting \(I=P+Q\). For a normalized slow state this
bounds the absolute expectation of the projected commutator by
\(2\|QA\psi\|\,\|QB\psi\|\). With a test penalty \(H_0=\Delta Q\)
a delay \(t\) between the two insertions gives exactly
\[
 P(Ae^{-itH_0}B-Be^{-itH_0}A)P
     =(1-e^{-it\Delta})[PAP,PBP].
\]
The zero-delay cancellation needs the virtual normal channel. For
a dispersing normal penalty the complex exponential is replaced by
its spectral integral over the normal modes. The actual free spin
parent has such dispersion. Preservation of local refoliation on
long clock times therefore requires a mechanism controlling this
spectral weight or changing the physical clock generators.

## A null-clock test driven by the exchange vacuum

Two equal spins $\mathbf S_1,\mathbf S_2$ of length $s\ge1$ supply
an independent microscopic dynamics. Use dimensionless spin generators,
$\mathbf L=\mathbf S_1+\mathbf S_2$ and
$\mathbf D=(\mathbf S_1-\mathbf S_2)/(2s)$. Up to a scalar, ordinary
antiferromagnetic exchange gives the generator $H=\omega L^2/2$ in
dimensionless radial time. The singlet is the unique vacuum, and each
integer spin $\ell=0,\ldots,2s$ occurs once. For $s=1$ this is the
triplet–triplet sector of the five-bond cell above. We test the
positive classical null-focusing readout of (4.22) and the quantum
ordering of (4.26) on this spin system. Identifying the generator
time with log radius and specifying how a corner reads angular spin
moments are physical modeling inputs. [Null clock, §4.3](https://arxiv.org/html/2611.34924v1#S4.SS3)

**A fluctuating area alone.** For corner area $A=4\pi R^2$ assign an
area density $R^2(1+\eta\,n\cdot D)$ with $|\eta|<1$ and uniform
angular label $n\in S^2$. Its integral is $A I$ and it is positive.
In the absence of shear the dimensionless clock, normalized to the
round reading $R(1-\epsilon)$, equals $1/v_{\ell,s}$ on spin $\ell$.
Here $v_{\ell,s}$ is the normalized trace of $\sqrt{1+\eta D_z}$ on
the multiplet, including the projection on the outside of the square
root. This follows by rotation averaging. Uniformly in $\ell$, set
$r=\ell/(2s)$, $x=|\eta|\sqrt{1-r^2}$. Then

$$
v_{\ell,s}=\frac{(1+x)^{3/2}-(1-x)^{3/2}}{3x}+o(1),
$$

with value one at $x=0$. Indeed $\|D_i\|\le1$ and
$\|[D_i,D_j]\|\le1/(2s)$. In the spherical average of $(n\cdot D)^{2m}$,
each contracted index pairing can therefore be rearranged at norm
cost $O_m(1/s)$. The result is $(D^2)^m/(2m+1)+O_m(1/s)$ and odd
averages vanish. On spin $\ell$,
$D^2=1-r^2+(1-r/2)/s$. Polynomial approximation proves the uniform
limit and the multiplet weights converge to $2r\,dr$. At $\eta=.8$
a cap of $1.01$ accepts **35.4734%** in the large-spin limit. At
$s=32$ it accepts 1,416 of 4,225 states, all with $\ell\ge53$. The
singlet fails this cap for every $s$, since $1-v_{0,s}\ge
\eta^2(s+1)/(24s)>1-1/1.01$. This is an explicit vacuum test of
the area-only prescription.

**Exchange generates the shear speed.** Define the difference of two
site quadrupoles,

$$
 Q_{ij}(S)=\tfrac12\{S_i,S_j\}-\delta_{ij}s(s+1)/3,\qquad
 T_{ij}=[Q_{ij}(S_1)-Q_{ij}(S_2)]/(2s).
$$

This symmetric traceless tensor changes sign under exchange of the
sites. Its components connect only $\ell$ to $\ell\pm1$ by the
rank-two angular momentum rule and exchange parity $(-1)^{2s-\ell}$.
In particular $T_{ij}\Omega=0$: from a singlet the tensor rank
would require spin two, which has the wrong exchange parity.
Let $\dot T=i[H,T]$ and $c_\ell=\ell(\ell+1)$. On spin $\ell$,

$$
\sum_{ij} T_{ij}^2=
\frac{c_\ell[4s(s+1)-c_\ell-1]}{8s^2}I .
$$

To derive this, writing $C=s(s+1)$ and $h=S_1\cdot S_2$, contract the
spin commutators to obtain $Q_1:Q_1=2C^2/3-C/2$ and
$Q_1:Q_2=h^2+h/2-C^2/3$, and use $h=c_\ell/2-C$.
The transition frequencies have magnitudes $\omega\ell$ and
$\omega(\ell+1)$. The contraction $\sum\dot T_{ij}^2$ is a rotation
scalar. For $\ell\ge1$ the displayed squared norm, as a function of
$1/s\in[0,2/\ell]$, is concave with minimum at least
$(\ell^2-1)/(2\ell)$. It follows that on every multiplet it obeys

$$
 B_\ell=\sum_{ij}\dot T_{ij}^{\,2}\big|_\ell
       \ \ge\ \tfrac12\omega^2(\ell^3-\ell) I .
$$

At $\ell=1$ only the transition to $\ell=2$ contributes and
$B_1=\omega^2(4+4/s-3/s^2)I\ge4\omega^2 I$. Thus every nonsinglet
has $B_\ell\ge3\omega^2 I$, uniformly in the microscopic spin size.

**The detector.** Give a fraction $1-f$ of the angular measure to five
equal round-density patches. Choose an orthonormal real basis of
symmetric traceless $3\times3$ matrices, and let $T_m$ be the five
components of $T$ in that basis. Write $\tau=\log(v/\epsilon)$,
$T_m(\tau)=e^{iH\tau}T_me^{-iH\tau}$. On patch $m$ take the two shear
coordinates of the conformal metric to be

$$
 z^1_m(\tau)=\alpha[T_m(\tau)-T_m(0)],\qquad
 z^2_m(\tau)=\alpha[T_{m+1}(\tau)-T_{m+1}(0)]
$$

with cyclic $m+1$. At a full exchange period both endpoint deformations
vanish. In each patch use the positive nonlinear expression
$\Xi_m(\tau)=\frac14\int_0^\tau[(\partial_t z^1_m)^2+
(\partial_t z^2_m)e^{2z^1_m}(\partial_t z^2_m)]dt$.
On the remaining fraction $f$ use the positive fluctuating area above
and zero shear. These distinct angular supports and the measured spin
quadrupole are part of the specified detector. The two sets of variables
are operators on the same pair of spins.

Define $T_*=-\log\epsilon$ and let $U_{\rm rad}$ be the equal-patch
mean of $e^{\Xi_m}$ integrated against $dv/(1-\epsilon)$. Since
$e^{\Xi_m}\ge I+\Xi_m$ and $\sum_m\dot T_m(\tau)^2=B$ is constant
in Heisenberg time, integration gives the operator inequality

$$
 U_{\rm rad}\ge I+\frac{\alpha^2}{20}
         \left[\frac{T_*}{1-e^{-T_*}}-1\right] B .
$$

The singlet is an eigenstate with reading one. The full corner factors
in (4.26) give the normalized clock

$$
 U=V_f^{-1/2}[(1-f)U_{\rm rad}+fI]V_f^{-1/2},\qquad
 V_f=(1-f)I+f\sum_\ell v_{\ell,s}P_\ell .
$$

In particular $0<V_f\le I$ and it preserves the singlet. For
$\omega=1$, $T_*=2\pi$, $\alpha=.30$, $f=.10$ and $\eta=.8$, the
singlet reads at most $1.0071$. Indeed with
$h(t)=(\sqrt{1+\eta t}+\sqrt{1-\eta t})/2$ the even power series
gives $1-h(t)\le [1-h(1)]t^2$ on $[-1,1]$. The singlet's $D_z$
variance is $(s+1)/(3s)\le2/3$. Every state orthogonal to the singlet
reads at least $1.064$ in quadratic-form order. Consequently the
clock cap $1.01$ accepts **exactly the exchange vacuum for every
$s\ge1$**, including all states of both elementary spin-$s$ sites.
The cubic-in-$\ell$ bound also gives a uniform finite-rank upper bound
at every fixed cap. The gap persists on an open interval of detector
parameters. [Finite spin and nonlinear clock checks](scripts/tensor_null_clock_exchange_corner.py)

This microscopic example has five measured shear components whose
radial profiles come from one exchange evolution. Independent
local radial canonical pairs, Lorentz-covariant gluing, and Einstein
metric evolution would be additional requirements for a gravitational
realization.

### A limiting clock with radiative excited states

An internal spin can supply the angular evolution while preserving
each \(\ell\) block. This gives an example where excited states also
have finite clock readings in the exact limit \(s\to\infty\).
Add two spins \(t_3,t_4\) of length \(1/2\) and take ordinary pair
exchanges, written up to an additive scalar as

$$
 H=J L^2/2+g\,L\cdot t_3+
          J_r(t_3\cdot t_4+3/4),\qquad J>|g|>0,\quad J_r>0 .
$$

The term \(g L\cdot t_3\) comprises one exchange from each large site
to site 3. The reference singlet and the large-site singlet together
form the unique ground state. Indeed every \(\ell\ge1\) lies at energy
at least \((\ell+1)(J\ell-|g|)/2>0\). Measure the five components of
the total quadrupole \(Q_{ij}(L)\) and use their native Heisenberg
evolution in the same two-shear patches above. The second and fourth
sites supply no preferred spatial direction. Here a chosen terminal
time need not be a period. The shear can also be tapered to zero
near either endpoint while retaining an interior interval of untapered
evolution in the estimate below.

There is an exact all-state speed bound. On a fixed
\(\ell\ge1\), set \(c=\ell(\ell+1)\), \(C_Q=2c^2/3-c/2\),
\(G=L\cdot\sigma_3\), with \(\sigma_3=2t_3\) the vector of Pauli
operators on the third site. Then

$$
 \sum_m \dot Q_m(0)^2=\frac{3g^2 C_Q}{4c}(2c-G)
 \ \ge\ b_\ell I,\qquad
 b_\ell=\frac{g^2}{8}(4c-3)(2c-\ell).
$$

To check it, \(G^2=c-G\) and \(\sum_m Q_m^2=C_Q I\).
On a single spin-\(\ell\) representation the vector
\(\sum_m Q_m L_i Q_m\) is \(u L_i\).
Contract with \(L_i\) and take the trace, using
\(\sum_i[L_i,[L_i,Q_m]]=6Q_m\), to obtain
\(u=C_Q(1-3/c)\). Squaring \(i[G,Q_m]\) and summing now gives
\((C_Q-u)(2c-G)\). Finally \(G\) has eigenvalues \(\ell,-\ell-1\).
Conjugating the bound by \(e^{iH\tau}\) preserves it for every
\(\tau\) since \(H\) preserves \(\ell\). All \(Q_m\) vanish on
\(\ell=0\). In particular \(b_\ell\) grows as \(g^2\ell^4\).

**Fluctuating area on the radiating patches themselves.** Split each
of the five equally weighted patches into two equal subpatches. In
the two partners keep the same measured shears and take the
dimensionless area densities to be \(I\pm\eta S_m\), with
\(S_m=n_m\cdot\sigma_3\) for unit vectors \(n_m\) and \(0<\eta<1\).
The density has variance \(\eta^2\) on the reference singlet. Patch
charges in differing directions have the Pauli commutator. These are
microscopic angular probes, with fixed total area. The density
amplitude factors are exactly \(aI\pm bS_m\), where
\(a=(\sqrt{1+\eta}+\sqrt{1-\eta})/2\) and
\(b=(\sqrt{1+\eta}-\sqrt{1-\eta})/2\).
For \(M_m=e^{\Xi_m}\) the sum over the two orderings prescribed by
(4.26), with equal angular weights, is
\(a^2M_m+b^2 S_m M_m S_m\). No commutativity of area with shear is
needed. The average density amplitude is \(aI\). Using
\(S_m M_m S_m\ge I\) and the speed bound on the other term gives the
following normalized clock inequality on the full \(\ell\) block:

$$
 U_\ell\ \ge\ a^{-1}\left\{1+
       \frac{a^2\alpha^2}{20}
       \left[\frac{T_*}{1-e^{-T_*}}-1\right]b_\ell\right\}I .
$$

The displayed constant uses untapered data; a nonempty interior
plateau yields a smaller positive constant by restricting both
integrals. At \(\ell=0\) the clock is exactly \(a^{-1}I\) including
all four reference states. Its reading alone cannot distinguish the
microscopic reference singlet from the reference triplet.

For every \(\ell\), the Hamiltonian, shears, areas and finite matrix
exponentials on \(\mathcal V_\ell\otimes\mathbb C^4\) have exactly the
same matrices at every \(2s\ge\ell\), after the angular momentum
basis identification. The limit clock is thus a self-adjoint direct
sum on its natural square-summable action domain. Its resolvent is
compact by the growing lower bound. Every fixed cap accepts finitely
many states, and every fixed multiplet, including radiating excitations,
is admitted at a sufficiently large **finite** cap independent of \(s\).
The cutoff ranks stabilize exactly once all possibly accepted blocks
are present. Time dependence comes from the Hamiltonian on the same
spins that provide the local area distributions. [Reference-spin calculation](scripts/tensor_null_clock_exchange_reference.py)

**An exact count including radiating states.** Set \(J=4\),
\(g=J_r=1\), \(T_*=4\pi\), \(\eta=.20\), \(\alpha=.30\), and use the
untapered patches. For these couplings the nonconstant part of \(H\)
is \(t_3\cdot(L+t_4)\) within each \(\ell\). Coupling \(L+t_4\) first
shows that all energy differences within the block are half-integers.
Thus the shear deformations return to zero at both endpoint cuts.
For \(\ell\ge2\), \(b_\ell\ge b_2=26.25\), giving clock readings
greater than \(2.36\). At \(\ell=1\) use the Cartesian spin-one
representation, in which \(Q(E)=-E\) for a real unit STF matrix
\(E\). Its spectral diameter is at most \(\sqrt2\). The two eigenvalues
of \(L\cdot t_3\) differ by \(3/2\). On the lower doublet \(P_-\)
both \(P_-Q(E)P_-=0\) and \(P_-Q(E)^2P_-=P_-/3\), because real
symmetric \(E^2\) contains only scalar and rank-two parts and has
trace one. Therefore
\(\|i[H,Q(E)]\|=(3/2)\|P_-Q(E)(1-P_-)\|=\sqrt3/2\).
In particular \(\|Q(E,\tau)-Q(E,0)\|\le\sqrt2\), by its spectral
diameter. Every \(\ell=1\) clock eigenvalue is at most

$$
 a^{-1}\exp\left[\frac{3\alpha^2 T_*}{16}
                     (1+e^{2\alpha\sqrt2})\right]<2.05 .
$$

Hence the cap **2.10** contains exactly **16 states** for all
\(2s\ge1\) and in the limiting Hilbert space. They are the four
\(\ell=0\) states and the twelve \(\ell=1\) states. A numerical
integration retaining the ordering in each of the ten correlated
patches gives \(1.2277\) through \(1.4983\) in the \(\ell=1\) block
for the area axes specified in the executable. The exact count uses
the analytical bounds.

### A tensor fluctuation created from the microscopic vacuum

In the preceding 16-state band, \(Q(L)\Omega=0\). Excited states
can radiate while the vacuum has no shear two-point function. One
more ordinary reference dimer gives a stringent test of that distinction.
Add two spin halves \(t_5,t_6\) and their positive exchange
\(t_5\cdot t_6+3/4\) to the Hamiltonian. Keep the same correlated
patch areas, integration window, couplings and cap. Replace each
measured tensor component by

$$
 T_m=Q_m(L)+\beta R_m,\qquad
 R_m=\sum_{ij} E^m_{ij}\,t_{3i}t_{5j},\qquad \beta=.005 .
$$

The second term measures a symmetric traceless bond tensor on the
two reference dimers. On the unique vacuum, comprising three pair
singlets, \(R_m\Omega\) has both reference pairs in triplets coupled
to total spin two. It is an exact energy-two excitation of the
specified Hamiltonian. Product-singlet contractions give
\(\langle R_m\Omega,R_n\Omega\rangle=\delta_{mn}/16\). Hence the
unsubtracted Heisenberg tensor has the exact connected vacuum
correlator

$$
 \langle\Omega,T_m(\tau)T_n(\tau')\Omega\rangle
   =\delta_{mn}\,\frac{\beta^2}{16}e^{-2i(\tau-\tau')}.
$$

The shear velocity has the corresponding coefficient
\(\alpha^2\beta^2/4\). These five states are actually reached by a
microscopic tensor insertion on the vacuum. The energy and the
correlator obey the same formulas for every large-site spin.

To certify that the fluctuations and the clock bound coexist, write
\(d=\sqrt3/4\). Diagonalizing the real matrix \(E^m\) by a common
spin rotation gives \(\|R_m\|\le d\) by its Frobenius norm. Within
spin \(\ell\), the spectral diameter of the Hamiltonian with its
constant removed is at most \(\ell+5/2\): the \(L\cdot t_3\) diameter
is at most \(\ell+1/2\) and the two reference exchanges each have
diameter one. Thus \(\|\dot R_m\|\le d(\ell+5/2)\).
For \(\ell\ge2\) the vector-valued triangle inequality gives the
new squared-speed floor

$$
 \big(\sqrt{b_\ell}-|\beta|\sqrt5\,d(\ell+5/2)\big)^2
 \ \ge\ (1-1.125|\beta|\sqrt5\,d)^2 b_\ell .
$$

Here \(b_\ell\ge\ell^4\) and the expression inside the first square
is positive. The resulting shaped clock is at least \(2.3496\) on
these blocks. On \(\ell=0,1\), the norm of each velocity is at most
\(\sqrt3/2+3.5|\beta|d\), and the diameter of each tensor component
is at most \(\sqrt2+2|\beta|d\). The exponential upper estimate for
the 16-state example now gives \(U\le 2.0674 I\) there. Thus at cap
**2.10 the exact rank is 64**, comprising 16 states at \(\ell=0\)
and 48 at \(\ell=1\). The vacuum and all five states created by its
tensor fluctuations belong to the accepted space. The nested infinite
limit and compact resolvent follow as above, since these additional
finite spins preserve \(\ell\). This pole is a finite exchange energy;
no spatial dispersion or massless-helicity identification was assumed.

**A decisive unequal-cut test.** At every fixed cap its accepted states
are supported in finitely many \(\ell\) blocks. Each shear insertion
also preserves these blocks, and there its norm and the norm of its
time derivative are bounded independently of \(s\). In particular
\(\|P[z^1(\tau+h),z^1(\tau)]P\|\le C_P|h|\) for the cap projector
\(P\), uniformly under refinement. The coupled classical null
constraints have a nonzero one-sided jump in the shear-coordinate
bracket at a regular interior cut, even with a varying area.
If a microscopic quantum theory retains that jump on its accepted
states, this exchange model fails the test. To obtain it with a finite
clock subspace, microscopic shear insertions must access degrees of
freedom outside every fixed, uniformly regular dynamical block, or
the point field must have a singular limit. [Coupled bracket calculation](NULL_CLOCK_TWO_SHEAR_CELL.md#the-shear-inverse-when-the-area-responds-to-radiation)

There is a quantitative target for any *stationary* microscopic
replacement at a regular cut. Let \(d\mu(\omega)\) be the positive
frequency transition measure of one Hermitian shear coordinate in its
ground state, with \(\omega=(E-E_0)/\hbar>0\). The sine transform
multiplied by \(-2i\) is its unequal-time commutator expectation.
The following statement uses the Abel-smeared jump; it also applies
to an ordinary bounded commutator with a finite right limit whenever
the same Laplace transform is valid. Suppose

$$
 A(p)=\int_{(0,\infty)}\frac{p\omega}{p^2+\omega^2}\,d\mu(\omega)
     \ \longrightarrow\ j>0\qquad(p\longrightarrow\infty)
$$

and these integrals are finite. Then for every \(0<a<b\),

$$
 \mu([a\Lambda,b\Lambda])\longrightarrow \frac{2j}{\pi}\log(b/a),
 \qquad
 \frac{1}{\Lambda^2}\int_{(0,\Lambda]}\omega^2d\mu(\omega)
                \longrightarrow \frac{j}{\pi}.
$$

Thus a retained one-sided commutator \(-2ij\) specifies the transition
strength per frequency octave and the leading vacuum derivative
variance. The measured modes can lie outside the clock cap.
To see the limits, bounded \(A(p)\) bounds the mass of every high
octave \([p,2p]\). The rescaled measures \(d\mu(\Lambda x)\) therefore
have vaguely convergent subsequences on \(x>0\). For each fixed
\(t>0\), the tails of \(tx/(t^2+x^2)\) on dyadic intervals are
geometrically summable. Frequencies below a fixed scale contribute
\(O(1/\Lambda)\) using \(\int_0^1\omega\,d\mu<\infty\).
Every subsequential limit \(\nu\) consequently obeys
\(\int x/(t^2+x^2)d\nu=j/t\). Under \(y=x^2\) the measure
\(x\,d\nu\) has Stieltjes transform \(j/\sqrt{u}\) at \(u=t^2\).
Uniqueness gives density \(j/(\pi\sqrt y)\), hence
\(d\nu=(2j/\pi)dx/x\). There are no atoms at the interval
endpoints. The same geometric tail estimate with \(x^2\) near zero
gives the second limit. A finite accepted energy sector confined
under each field insertion has zero high-octave mass and fails this
test. In a nonstationary null geometry a local scaling limit would
have to justify the stationary spectral description. This theorem
does not infer the quantum jump from the classical bracket.

### Restoring the short-distance jump with microscopic spins

There is an explicit refinement that supplies the missing transition
strength. For each \(n=1,\ldots,M\) take two pairs of spin halves in
their exchange singlets. Put
\(h_n=\omega_n(P_{34,n}+P_{56,n})/2\), with \(P\) the triplet
projector on the indicated pair. The Hamiltonian is the sum of the
cell Hamiltonians. The same crossing tensor \(R_{m,n}\) used above
creates a normalized quintet component with matrix element \(1/4\)
at energy \(\omega_n\). Pick \(\omega_n=\omega_0 n\), \(\gamma>0\), and

$$
 X_{m,M}(\tau)=4\sqrt\gamma\sum_{n=1}^M
            \frac{e^{ih_n\tau}R_{m,n}e^{-ih_n\tau}}{\sqrt n}.
$$

In the product vacuum the transition weights are exactly \(\gamma/n\).
The oscillator commutation relations are not an input. For
\(0<\omega_0 h<2\pi\), Fourier summation gives

$$
\lim_M\langle[X_{m,M}(\tau+h),X_{p,M}(\tau)]\rangle
   =-i\gamma\,\delta_{mp}(\pi-\omega_0 h).
$$

The two one-sided limits differ by \(-2\pi i\gamma\delta_{mp}\);
coordinates with the initial value subtracted have the same jump at
an interior cut away from the periodic seams. The same jump occurs
with the incommensurate spectrum \(\omega_n=\omega_0(n+\theta)\)
for any fixed positive irrational \(\theta\). At \(x=\omega_0h\in(0,2\pi)\)
the vacuum sine sum divided by \(\gamma\) is
\(\cos(\theta x)(\pi-x)/2-\sin(\theta x)\log(2\sin(x/2))\),
which tends to \(\pi/2\) as \(x\downarrow0\). The weights, frequency
law, and log-radius identification are explicit microscopic model
choices.

For a single real STF polarization the one-sided limit even acts as a
scalar **in norm on every vector with finitely many excited cells**.
To see this, set \(r=4R_m\) in one cell. Pauli multiplication gives
\(r^2\Omega=\Omega+w\), with \(w\) in the double-triplet space
at energy \(\omega_n\). The one-Pauli terms cancel because the
contracted coefficient matrices are symmetric. The two-Pauli
coefficient is \(-2\operatorname{cof}E^m\); its squared Frobenius
norm is one because the three eigenvalues of a unit STF matrix sum
to zero and their pairwise products have squared sum \(1/4\).
Thus \(\|w\|=1\). Direct evolution gives the one-cell identity

$$
 [r(t),r(s)]\Omega
 =-2i\sin(\omega_n(t-s))\Omega+
             (e^{i\omega_n s}-e^{i\omega_n t})w .
$$

The last terms in different high cells are orthogonal. At the
commensurate frequencies their total residual squared norm on the
vacuum in the infinite-cutoff limit is exactly
\(\gamma^2(\pi |x|-x^2/2)\) for \(|x|\le2\pi\), \(x=\omega_0(t-s)\).
For the irrational shift it still tends to zero by dominated
convergence in \(\sum 4/n^2\). A finite set of excited cells contributes
only a norm-continuous commutator which vanishes at coincidence for
one polarization. The remaining vacuum cells yield the same two
scalar one-sided limits. The order is first \(M\to\infty\), then
\(t-s\to0^\pm\); at every fixed \(M\) the equal-time self-commutator is
zero. This gives a microscopic example of the required sign jump.
The field-dependent gravitational parallel transport away from
coincidence is not determined by this spin example.

**The clock-cap probability goes to zero on every fixed state.** Put
the first shear on an angular patch of fixed positive measure equal to
\(\alpha[X_{m,M}(\tau)-X_{m,M}(0)]\), with fixed nonzero \(\alpha\),
and allow the full second positive term of (4.22). Take a fixed positive
round density on that patch, or the paired noncommuting shape factors
above, which retain the positive \(a^2 M_m\) term. For the cap
projectors \(P_M=\mathbf1_{U_M\le C}\) of the resulting integrated
clocks,

$$
                     P_M\longrightarrow 0\quad\hbox{strongly}
$$

in the infinite tensor product sector based on the singlet vacuum.
Use the identity on the tail when comparing different \(M\).
The assertion concerns the actual spectral probability for bounded
readings, not just a divergent vacuum average. Two proofs clarify how
much synchronization the result needs.

1. **A complete exchange period.** Suppose a proper prefix contains
   \(T_p=4\pi/\omega_0\). The positive operator
   \(B_M=\int_0^{T_p}\dot X_m(t)^2dt\) commutes with the full
   Hamiltonian, by integration over its period. At energy at most
   \(E\), every cell with \(n>2E/\omega_0\) is in its ground state.
   The derivative acting on each such cell creates a distinct orthogonal
   excitation of norm \(\sqrt{\gamma}\omega_0\sqrt n\), also orthogonal
   to the contributions of lower cells. This gives the operator bound
   \(B_M\ge T_p\gamma\omega_0^2
            \sum_{2E/\omega_0<n\le M}n\,\mathbf1_{H\le E}\).
   Commutation of \(B_M\) with the energy projector makes this a
   global bound. Restricting the clock integral to a later interval
   of positive length gives a constant \(w_0>0\) such that, for any
   normalized cap vector \(\phi\),
   \(C\ge w_0\exp(\alpha^2\langle B_M\rangle_\phi/4)\) by scalar
   spectral Jensen. Thus the overlap probability of any unit
   bounded-energy vector with the clock cap is \(O_E(M^{-2})\).

2. **Any nonempty prefix, including aperiodic cells.** Choose a
   smooth nonzero weight \(0\le w\le1\) supported inside the prefix,
   and now set \(B_M=\int w(t)\dot X_m(t)^2dt\).
   The same Jensen bound applies. Even if the frequencies are
   incommensurate it is enough that \(c_1 n\le\omega_n\le c_2 n\).
   For every fixed normalized vector \(\psi\) with only finitely
   many nonvacuum cells,

   $$
   \|(B_M-v_M)\psi\|\le C_{\psi,w},\qquad
   v_M=\gamma\left(\int w\right)\sum_{n\le M}\frac{\omega_n^2}{n}.
   $$

   To prove this, the derivative on a high vacuum cell creates a
   single energy-\(\omega_n\) vector of norm \(O(\sqrt n)\).
   Distinct pairs of high cells give mutually orthogonal two-cell
   vectors with squared norms bounded by a constant times
   \(nk|\widehat w(\omega_n+\omega_k)|^2\). Their sum is finite by
   rapid decay. The same-cell square has vacuum coefficient
   \(\gamma\omega_n^2/n\). The remaining amplitudes have norm
   \(O(n)\) before smearing and final energies at least
   \(\omega_n/2\), and different excited cells are orthogonal.
   The mixed low/high terms involve a finite number of fixed low
   frequencies added to \(\omega_n\), so their squared norms also
   sum. The finitely many low-cell terms have bounded norm. These
   estimates prove the displayed uniform remainder without a spectral
   gap between frequencies at different sites.

   For an arbitrary unit cap vector \(\phi\), the upper bound on
   \(\langle B_M\rangle_\phi\) is a constant \(D\) independent of \(M\).
   Cauchy–Schwarz for this positive form gives
   \(v_M|\langle\phi,\psi\rangle|\le
   \sqrt{D(v_M+C_{\psi,w})}+C_{\psi,w}\). Since \(v_M\asymp M^2\),
   the cap probability is again \(O_\psi(M^{-2})\). Finite-cell
   excitations are dense in the vacuum sector and projections are
   contractions, proving strong convergence on all its states.

One may add any fixed finite spin system with a bounded smooth shear
to these independent cells. It enters the finite low-cell terms of
the second proof, so it does not restore a finite-clock state in
this sector. No conclusion here covers representations with a
different ultraviolet vacuum or interactions that persist across
arbitrarily high cells. Nor does strong convergence by itself rule
out cap vectors moving to higher and higher energies with \(M\).
[Exchange-tower and frequency checks](scripts/tensor_null_clock_exchange_tower.py)

### A causal detector has a sharp bandwidth threshold

Keep the same exchange Hamiltonian and the same positive two-shear
clock, initially with fixed round area. In dimensionless units take
\(\omega_n=n\). Pass each shear coordinate through a detector with
response \(k_p(s)=s^{p-1}e^{-s/\tau_d}/(\Gamma(p)\tau_d^p)\) for
\(s>0\), \(\tau_d>0,\ p>0\). Use its stationary response, so the
convolution includes the history before the initial cut. Subtract the
filtered value at the initial cut to obtain \(z(t)\); the \(p=0\)
case is the original instantaneous detector. In each of the physical
16-dimensional cells, frequency \(\nu\) receives the multiplier
\(F_p(\nu)=(1+i\tau_d\nu)^{-p}\). The cell has Bohr frequencies
\(0,\pm n/2,\pm n\). The subtraction removes the stationary operator
exactly. A detector switched on with empty memory has a different
transient. All results below compare cutoffs in the same tensor
product representation based on the singlet vacuum.

*For \(0\le p\le1\), every fixed finite clock cap tends strongly to
zero.* For the smooth observation window \(w\) in the preceding
argument the vacuum mean is
\[
 v_M=\gamma\left(\int w\right)
       \sum_{n=1}^M \frac{n}{(1+\tau_d^2 n^2)^p}.
\]
It grows as \(M^{2-2p}\) for \(p<1\), and as \(\log M\) at
\(p=1\). Because the filter has modulus at most one on every Bohr
transition, the same bounds on the orthogonal one-cell and two-cell
remainders hold for every fixed finite excitation. The finite-cap
probability on such a vector is \(O(1/v_M)\) by the positive-form
estimate above. For any \(p>0\) the *filtered* vacuum shear commutator
is continuous at coincidence: its positive-frequency strengths
\(\gamma|F_p(n)|^2/n\) are summable. Even removing the jump from the
measured signal can leave the focusing clock divergent.

*For \(p>1\), the full nonlinear clock converges in operator norm,
and every cap strictly above its spectral minimum has infinite
rank.* The anchored \(z_M(t)\) is uniformly Cauchy in norm, by
\(\sum n^{-1/2-p}<\infty\). For either polarization write
\(V_M\psi(t)=\dot z_M(t)\psi\). Vector-valued Parseval over \(4\pi\)
gives, also on every shorter prefix,
\[
 \|V_{M'}-V_M\|_{\mathcal H\to L^2_t(\mathcal H)}^2
           \le K\sum_{M<n\le M'} n^{1-2p}.
\]
Each frequency can occur in at most two cells. The finite number
of transitions within a cell is absorbed into \(K\). Finitely many
whole periods bound any fixed observation interval. Multiplication
by \(e^{z^1_M(t)}\) also converges uniformly in norm. Thus both
terms in \(4\Xi_M(v)\) are squares of norm-convergent operators
from \(\mathcal H\) into \(L^2_t(\mathcal H)\), with restriction to
the prefix \([0,v]\) of norm at most one. Exponentiation on a bounded
set and integration against the radial weight give uniform norm
convergence of the clock. The proof accommodates fixed bounded
area factors with bounded inverse wherever the ordering calls for
inversion. Fixed irrational offsets \(\omega_n=n+\theta\) also work:
apply Parseval separately to the four nonzero signed frequency
families after removing the constant phase offset in each family.

Let \(C>\inf\sigma(U)\). A sufficiently large finite head clock \(U_L\)
has a lowest eigenvector with expectation below \(C\) by more than
the norm of \(U-U_L\). Tensoring this vector with the entire remaining
tail gives an infinite-dimensional subspace with expectations
strictly below \(C\). The variational principle gives the claimed
rank. At finite cutoff \(M\) the same construction yields at least
\(16^{M-L}\) accepted states for all sufficiently large \(M\), using
a head and margin fixed in advance.

For the round clock normalized to unit unfocused reading, the minimum
in this last statement is exactly 1. In a single cell the two triplets
coupled to total spin zero have energy \(n\). Every rank-two shear
operator sends this state into total spin two, which exists only at
the same energy. Every nonzero-frequency shear component therefore
annihilates this cell state, for every polarization. The product of
these states in any finite head has exactly the unfocused reading
there, including the nonlinear ordering. Norm convergence gives
\(\inf\sigma(U)=1\) for \(p>1\). At \(p\le1\) the same dark products
in all \(M\) cells have energy \(\sum_{n=1}^M n\): cap projections
can have norm one even as their overlap with each fixed vacuum-sector
state tends to zero. The result about infinite rank applies to
strictly open reading room above the minimum.
[Physical Bohr modes, dark singlet and bandwidth checks](scripts/tensor_null_clock_passive_bandwidth.py)

An independent energy budget changes the counting question in a
computable way. The microscopic Hamiltonian has partition function
\(Z(b)=\prod_{n\ge1}(1+3e^{-bn/2})^2\), since its one-cell energy
multiplicities are \(1,6,9\). From \(\log Z(b)\le 12/b\) its counting
function satisfies \(\log N_H(E)\le4\sqrt{3E}\).
For \(p>1\), \(H+\lambda(U-I)\), \(\lambda>0\), has compact resolvent
and its counts lie between \(N_H(E-\lambda\|U-I\|)\) and \(N_H(E)\).
For \(p\le1\), the bottom of this combined cost at finite cutoff
tends to infinity. Indeed unit vectors of bounded mean energy form
a norm-precompact set in the vacuum sector by the energy counting
bound. Uniformly bounded mean clock would place a fixed positive
probability below a fixed cap by Markov's inequality, contradicting
strong convergence of the projections uniformly on that compact set.
These statements concern a specified sum of observables. The clock
alone and a separate energy budget implement different measurements.

There is a sharp energetic price for approaching the round reading at
\(p>1\). For fixed detector parameters, nonzero first shear amplitude
and fixed observation interval in the round geometry,
\[
 \inf_{\|\psi\|=1,\ \langle H\rangle_\psi\le E}
           \langle U-I\rangle_\psi\ \asymp\ E^{1-p}
                       \qquad (E\longrightarrow\infty).
\]
This estimate applies to coherent, time-dependent inputs. Write
\(D(t)=\dot X_F(t)\), \(d_n=\sqrt{\gamma n}|F_p(n)|\) and
\(u_n=4R_n\Omega_n\). Test it with the Hermitian cell operator
\[
 Y_n(t)=e^{i(nt+\arg F_p(n))}
             |u_n\rangle\langle\Omega_n|+\text{adjoint}.
\]
In the cell vacuum \(i\langle[D_n(t),Y_n(t)]\rangle=2d_n\).
On any state the change of this expectation is at most
\(K d_n\sqrt{e_n}\), where \(e_n\) is the probability of a nonvacuum
cell. This follows from the trace distance to a pure state and
\(\|D_n(t)\|\le K' d_n\) on all five Bohr branches. For the band
\(B=[L,2L]\cap\mathbb N\) set \(Y_B=\sum_B d_nY_n\) and
\(S_B=\sum_B d_n^2\asymp L^{2-2p}\).
Different cells commute. Since \(\sum n e_n\le2E\), the relative
error in the commutator with \(Y_B\) is \(O(\sqrt E/L)\) by
Cauchy–Schwarz. Choose \(L\) a sufficiently large constant times
\(\sqrt{1+E}\). On a fixed positive-duration interior interval \(I\),
Fourier orthogonality on a covering whole period gives
\(\int_I\|Y_B(t)\psi\|^2dt\le K_I S_B\).
Cauchy–Schwarz on the integrated commutator then gives
\(\int_I\|D(t)\psi\|^2dt\ge c_I S_B\).
At finite cutoff this uses ordinary matrices. For fixed \(B\)
the operator from states into \(L^2_t\) converges in norm, so the
bound passes to the limiting clock. The positive ordering and the
remaining radial interval give \(U-I\ge c\int_I D(t)^2dt\) in form
order. For the reverse bound put the first \(L\) cells in their
dark state and the others in the vacuum. The cost is \(L(L+1)/2\).
The tail Parseval estimate and the bounded exponential of its
anchored coordinate give \(\langle U-I\rangle=O(L^{2-2p})\).

In fact \(1\) is an unattained spectral edge in this representation.
For every fixed unit vector \(e_n\to0\), by approximation by
finite-cell vectors. A sufficiently late finite band therefore has
a strictly positive commutator lower bound regardless of the
vector's total energy. The interval argument gives
\(\langle U-I\rangle>0\). This also identifies exactly when a
separate energy cutoff supplies actual states. For each \(C>1\)
a large enough fixed dark head makes the entire remaining tail
space reducing and admitted by the clock cap. At sufficiently large
\(E\), the intersection with the true energy spectral subspace has
log dimension \(\Theta(\sqrt E)\) in the infinite tower. For the
lower bound freely choose a vacuum or a particular triplet state
in each of \(c\sqrt E\) tail cells, with \(c>0\) small; the summed
excitation energy stays under budget. The partition-function upper
bound applies at every cutoff. The lower bound needs a cutoff large
enough to contain the cells used in the construction.

### A spatially local vacuum generates the jump

The independent-cell construction prescribed its \(\gamma/n\) transition
weights. The nearest-neighbor XX chain generates this spectral law from
its filled Fermi sea. Take a circle of circumference \(2\pi\), spacing
\(a=2\pi/N\), \(N\) divisible by four, and hopping Hamiltonian
\[
 H_N=-\frac{1}{2a}\sum_j(c^\dagger_{j+1}c_j+c^\dagger_jc_{j+1}).
\]
Use the antiperiodic fermion sector and fill \(|k|<\pi/2\); the
dimensionless momentum \(k\) is a half-step on the lattice and
\(\varepsilon(k)=-\cos k/a\). The fermionic representation is the
Jordan–Wigner solution of the local spin chain. Select the right-moving
component using the site observable \(r_j=(n_j+
(j_{j-1/2}+j_{j+1/2})/2)/2\), with
\(j_{j+1/2}=(c^\dagger_jc_{j+1}-c^\dagger_{j+1}c_j)/(2i)\).
The choice of readout and taking its spatial primitive are explicit
inputs. The Hamiltonian supplies its entire time evolution. Chiral
density commutators from a filled sea are a known mechanism.
[Mattis and Lieb, 1965](https://collaborate.princeton.edu/en/publications/exact-solution-of-a-many-fermion-system-and-its-associated-boson-/)

The density mode \(Q_m=\sum_j e^{imaj}r_j\) moves \(k\) to \(k+ma\)
with matrix element \(A(k,q)=(1+\cos(q/2)\sin(k+q/2))/2\),
\(q=ma\). At position \(x\) multiply \(Q_m(t)e^{-imx}\) by
\(\sqrt\gamma/(-im)\) and sum over \(0<|m|\le M\) to form \(X_M(t,x)\).
For the actual forward-difference primitive replace \(-im\) by
\((e^{-ima}-1)/a\). This spatial integration, including the omission
of the constant mode, is essential to the power of \(m\).

For \(1\le m<N/2\) there are \(m\) particle–hole crossings at
each relevant edge (counting the two signs of the transfer). For
\(\ell=0,\ldots,m-1\) let
\(\delta_\ell=a[(m-1)/2-\ell]\). Their energies are
\(\omega_{m\ell}=2\sin(ma/2)\cos\delta_\ell/a\) and the two matrix
elements are \(A_\pm=(1\pm\cos(ma/2)\cos\delta_\ell)/2\). The
right-edge weight after the primitive is asymptotic to
\(\gamma m/m^2=\gamma/m\). At fixed separation \((t,d)\), the exact
vacuum commutator differs from
\[
         -2i\gamma\sum_{m=1}^M\frac{\sin(m(t-d))}{m}
\]
by \(O(\gamma a^2(M^2+|t|M^3))\). Indeed
\(1-A_+^2+A_-^2\le (ma)^2/4\) and
\(0\le m-\omega_{m\ell}\le a^2m^3/6\). The lattice derivative
changes the bound by \(O(\gamma a^2M^2)\). This yields the jump
\(-2\pi i\gamma\) across \(t=d\), at distinct positions, as
\(M\to\infty,\ M=o(N^{2/3})\). The limit also holds on a single
sequence with \(t-d\to0^\pm\) and \(M|t-d|\to\infty\). The pure
site density has two propagating branches and has exactly zero
equal-time spatial commutator. Measuring only at one position
cannot select the chirality.

The mesoscopic jump acts centrally on every fixed physical-energy
sector. To see this directly, the one-body commutator has bandwidth
\(2M\). Its occupied-to-empty matrix elements on a bounded-energy
Slater state can involve only \(O_E(M^2)\) pairs near the two Fermi
edges. Exchange the order of hops \(m,n\). The mixed energy
difference is \(O_E(a^2(M+1)|mn|)\) there, by the second derivative
of the dispersion with respect to physical momentum. The difference
of bond amplitudes is \(O_E(a^2(M+1)(|m|+|n|))\). The primitive
weights divide by \(|mn|\); the position phases are unchanged by
the exchange. Summing at most \(2M\) paths per entry bounds its
magnitude by \(O_{E,T}(a^2(M+1)^2)\). The Hilbert–Schmidt norm
of the particle–hole block and the change of the diagonal from
the vacuum are then \(O_{E,T}(a^2(M+1)^3)\). At fixed energy the
number of Slater determinants is bounded independently of \(N\),
so this is a norm estimate on the whole sector. No bosonic
commutator has been postulated.

Full bandwidth has a distinct one-site limit. With the physical
forward-difference primitive, at integer separation \(d=ar\),
\(1\le r<N\), the equal-time vacuum commutator is exactly
\(i\gamma\,a(\pi-ar)/(2\sin(a/2))\). This follows by summing
\(A_+^2-A_-^2\) over crossings and the discrete sine transform of
\(\cot(\pi m/N)\). At \(r=1\) its nonscalar vacuum component has
limiting norm
\(\gamma\pi\sqrt{(105\pi^2-832)/1536}=1.14576999\ldots\,\gamma\).
One can compute it from the commutator of two one-body matrices
on seven sites using the sea kernel \(P_{ij}=\sin(\pi(i-j)/2)/
(\pi(i-j))\), \(P_{ii}=1/2\). Thus the exact microscopic sawtooth
in the mean coexists with a fluctuation at a single lattice spacing.
[Current, propagation and full-band spatial checks](scripts/tensor_null_clock_xx_current.py)

### Full-band focusing in the local chain

Here set \(\gamma=1\) and use every lattice mode of the
forward-difference primitive, omitting zero and including Nyquist
once. Write \(D_N(t)=\partial_t X_N(t,0)\). For any nonzero
nonnegative smooth weight \(w\) supported in a fixed interior time
interval, and each fixed energy \(E\) above the half-filled sea,
\[
 \left\|\left[\int w(t)(aD_N(t))^2\,dt
      -\frac{112+33\pi^2}{192}\left(\int w\right)I\right]
                  \mathbf1_{H_N-E_{\rm sea}\le E}\right\|
       =O_{E,w}(N^{-1}).
\]
Restoring \(\gamma\) multiplies the constant by \(\gamma\).
This uses the full lattice spatial bandwidth and a fixed duration
in physical time. In particular, the **unscaled** positive square
has order \(a^{-2}\) even after observing it for a finite time.

1. *Identify the native flux.* In position space exactly
   \(aD_N=-2\pi(F-\overline F)\), where \(\overline F\) is the
   spatial average of translates of the four-site observable
   \[
   F=\tfrac12 j_{-1/2}+\tfrac18(n_{-1}+n_0)
     -\tfrac1{16}(c^\dagger_{-2}c_0+c^\dagger_{-1}c_1+
                    \text{adjoints}).
   \]
   This follows by multiplying the Fourier matrix by the energy
   difference and canceling the forward difference. The average has
   diagonal one-body symbol \((\sin k+\sin^2 k)/(2N)\) and vacuum
   value \(1/8\). The full one-body matrix \(L\) for \(aD_N\)
   has zero diagonal and entries bounded by a constant times \(1/N\).
   For the finite four-site matrix \(f\) of \(F\), the sea contraction
   \(4\pi^2\operatorname{tr}(Pf(I-P)f)\) gives the displayed number.
   In the finite sea the result is exactly
   \(\pi^2(11+36u_N^2-4u_N v_N)/64\), where
   \(u_N=1/(N\sin(\pi/N))\), \(v_N=-1/(N\sin(3\pi/N))\).

2. *Control the fluctuation.* On any fixed-energy Slater determinant
   with occupied projector \(P_b\), the square of \(d\Gamma(L)\)
   creates at most two particle–hole pairs relative to it. The
   one-pair amplitudes are entries of \(L(1-2P_b)L\) between
   occupied and empty modes, of order \(1/N\). Two-pair amplitudes
   are twice the corresponding \(2\times2\) minors of \(L\), of
   order \(1/N^2\). The diagonal is \(\sum_{p,h}|L_{ph}|^2\);
   changing the finitely many occupations costs \(O_E(1/N)\).
   Smearing multiplies each final amplitude by
   \(\widehat w(E_f-E_b)\). The number of possible changed sets of
   \(2j\) modes at final excitation energy \(\le r\) is at most
   \(C_E(1+r)^{2j}\), for \(j=1,2\). Indeed each changed orbital
   lies among the original finitely many excitations or within
   \(O(r+1)\) momentum steps of a Fermi point, by
   \(|\cos k|/a\ge(2/\pi)\operatorname{dist}(k,\{\pm\pi/2\})/a\).
   Rapid Fourier decay on dyadic energy intervals therefore bounds
   the squared norms by \(O_{E,w}(N^{-2j})\). Summing the finitely
   many initial determinants gives the stated norm bound.

3. *Pass from the square to clock readings.* On a fixed round-area
   patch take \(z^1=\alpha[X_N(t)-X_N(0)]\), \(\alpha\ne0\). The
   positive second shear in the nonlinear clock can be present.
   The later radial interval and the first positive term give
   \(\langle\phi,B_N\phi\rangle\le D_C\) for every unit vector
   admitted at cap \(C\), where \(B_N=\int w D_N^2\), by the
   scalar Jensen bound above (rescale \(w\) to be at most one).
   On each fixed-energy input, \(B_N=v_N'I+O_{E,w}(N)\) in the
   column-norm sense, with \(v_N'\asymp N^2\). Cauchy–Schwarz for
   the positive form then bounds the overlap amplitude with any
   unit cap vector by \(O_{E,C,w}(1/N)\). Thus **the probability
   of any fixed finite reading is \(O_{E,C,w}(N^{-2})\)**, uniformly
   on that energy sector. The estimate transfers the lower bound
   through the nonlinear measurement. It does not require estimating
   the expectation of the exponential from its variance.

For comparison one can retain only \(M=o(N^{2/3})\) modes and use
the spectral primitive \((-im)^{-1}\). On the two Fermi-edge strips
of width \(O_E(M+1)\), each entry of its time derivative differs
from the linear right-moving one by \(O_{E,T}((M+1)^3/N^2)\).
Two insertions stay in these strips with boundedly many excitations.
A one-body matrix with entries bounded by \(b\) on the strips has
second-quantized, vacuum-normal-ordered norm at most \(C_E(M+1)b\)
on those fixed-particle–hole sectors: the particle and hole
scattering terms obey the row-sum bound, while pair creation and
annihilation obey the Hilbert–Schmidt bound times the fixed
antisymmetrization factor. Freezing the rest of the sea is exact
on these columns. Hence the error in the smeared square on a fixed
input is \(O_{E,T,w}((M+1)^5/N^2)\).

In the exactly linear right-edge sea, write \(J_m\) for the
unweighted fermion shift raising momentum by \(m>0\).
The finite-window fermion anticommutators telescope to
\([J_m^\dagger,J_n]=m\delta_{mn}I\) on each finite excitation
as the window boundaries move into the filled and empty tails.
In the smooth-window column of the squared derivative, reordering
therefore produces the scalar \((\int w)M(M+1)/2\).
All terms with two raising operators have Fourier weight
\(\widehat w(m+n)\) and polynomially bounded norms. In the
remaining normal-ordered terms the lowering mode is bounded by
the input energy. Rapid decay bounds the nonscalar remainder
independently of \(M\). The same positive-cap argument yields a
probability bound of order
\((M^{-1}+M^3/N^2)^2\) in the mesoscopic regime. A direct
two-insertion Slater calculation also checks the continuum
vacuum and one-particle–hole columns. The microscopic model gives
a chiral current and a focusing test in one spatial dimension.
Identifying the readout with gravitational shear, allowing area to
respond quantum mechanically, and deriving a four-dimensional
constraint algebra require additional dynamics.
[Two-hop focusing checks](scripts/tensor_null_clock_xx_focusing.py)

### Two microscopic limits give different vacuum-subtracted squares

The long-wavelength current does determine a positive *global* charge
by the usual Sugawara construction. In the right-edge sea let \(J_m\)
continue to denote the raising shift for \(m>0\). First take
\(N\to\infty\) at fixed \(M\), then send \(M\to\infty\). On a fixed
neutral right-edge energy sector, the spatial mean of the squared
derivative with its vacuum expectation subtracted becomes
\[
      2\gamma\sum_{m>0}J_m J_m^\dagger=2\gamma H_R .
\]
To check the identity without assuming a continuum stress tensor,
the state \(\prod_m J_m^{k_m}\Omega\) has energy \(\sum m k_m\),
and the CAR commutator above gives that same eigenvalue for
\(\sum J_mJ_m^\dagger\). Such vectors are orthogonal for distinct
occupation tuples. At any energy \(e\) their count is the number
of partitions of \(e\), the exact number of neutral Slater states:
list their decreasing occupied half-integer momenta as
\(-j+1/2+\lambda_j\), with the displacements \(\lambda_j\) forming
a partition of \(e\). This proves completeness at each level.
[Current products and the free-field stress tensor](https://journals.aps.org/prd/abstract/10.1103/PhysRevD.1.3437)

On a proper arc the same subtraction can give a negative result.
Let \(w\) be real, nonnegative, nonzero and supported on an arc
with open complement. For some \(k\ge2\) its normalized Fourier
coefficient \(w_k\) is nonzero, since a trigonometric polynomial
of degree one cannot vanish on that complement. Choose positive
\(m,n\) with \(m+n=k\). In the subspace spanned by the vacuum and
\(J_mJ_n\Omega/\sqrt{mn(1+\delta_{mn})}\), the subtracted square
has zero vacuum diagonal and off-diagonal magnitude
\(2\gamma\sqrt{mn/(1+\delta_{mn})}\,|w_k|\). Its two-by-two
determinant is strictly negative. A positive complete-circle
charge therefore leaves an explicit obstruction on finite cuts.

There is also a measurable order-of-limits effect for the *global*
charge, on the very same chain. Set \(\gamma=1\). Form the bare
full-bandwidth lattice derivative first, take its square, subtract
its vacuum expectation and average over all lattice sites. Denote
this translation-invariant observable by \(S_R^{(N)}\) for the
right current and by \(S_L^{(N)}\) for its reflected left counterpart.
On every fixed finite-energy subspace neutral at each Fermi edge,
the compressed observables have limits
\[
   S_R^{(N)}\ \longrightarrow\ -\frac{7H_R+H_L}{6},\qquad
   S_L^{(N)}\ \longrightarrow\ -\frac{H_R+7H_L}{6}.
\]
Here the energies \(H_R,H_L\ge0\) are the linear excitation energies
of the two edges. This is convergence of matrix compressions, with
a projection on **both** sides. It does not give a bound on
transitions out of the low-energy sector. A unit right-moving
particle–hole excitation gives \(+2\) with the current-mode limit
and \(-7/6\) with the full-band lattice prescription.

For the proof, the Slater expectation of the unsubtracted square is
\(\sum_{k,l} n_k(1-n_l) W(k,l)\), where
\[
 W(k,l)=\tfrac18[1-\cos(k+l)]
                   [1+(\sin k+\sin l)/2]^2 .
\]
Let \(\delta n=n-n^0\) relative to the sea. The difference is
\(\sum_k\delta n_k g_N(k)-\sum_{k,l}\delta n_k\delta n_lW(k,l)\).
One may use the smooth value of \(W(k,k)\) throughout, since each
unexpanded term \(n_k(1-n_k)\) vanishes. Pairing momenta under
reflection gives exactly
\[
 g_N(k)=\frac{\cos k}{8}
   \left[(1+\tfrac12\sin k)^2 C_0+\tfrac14 C_2\right],
 \qquad C_j=\sum_l|\cos l|\sin^j l .
\]
Since \(a C_0\to4,\ a C_2\to4/3\), the linear sum tends to
\(-(7H_R+H_L)/6\). The quadratic sum tends to the square of the
net right-edge charge and vanishes in the specified sector.
For off-diagonal entries the spatial average forbids a single
particle–hole replacement. Two replacements are proportional to
a two-by-two determinant of the one-body kernel with conserved
total lattice momentum. At the two Fermi points the kernel is
zero unless both entries are at the right edge; its limiting
matrix has rank one up to row and column phases. Thus each minor
vanishes in the limit, including momentum transfers by a full
reciprocal lattice vector. There are uniformly finitely many
states at any fixed excitation energy. Reflection proves the
second formula.

Consequently the two global lattice measurements do identify the
microscopic total energy and momentum in this neutral sector:
\(-3(S_R^{(N)}+S_L^{(N)})/4\to H_R+H_L\) and
\(-(S_R^{(N)}-S_L^{(N)})\to H_R-H_L\), in the same compressed sense.
Both current limits generate the same long-distance shear jump.
What fixes the composite observable needs a separate dynamical
condition even for this exactly solvable vacuum.
[Slater matrices, proper-arc witness and subtraction checks](scripts/tensor_null_clock_xx_focusing.py)

### The measured local stress tensor and its constraint commutator

The energy identification can be made locally and tested with a second
insertion. Take \(S^{(N)}_R(x)=D_R(x)^2-\langle D_R(x)^2\rangle_\Omega I\)
*before* spatial averaging, and take the left detector at the same
physical position. Keep the full forward-difference bandwidth. On
bounded-energy states neutral at each edge, compressing on both sides
gives, uniformly in lattice position,
\[
 S_R^{(N)}(x)\ \longrightarrow\ -(7T_R(x)+T_L(x))/6,\qquad
 S_L^{(N)}(x)\ \longrightarrow\ -(T_R(x)+7T_L(x))/6 .
\]
Here \(T_R,T_L\) are the normal-ordered chiral energy densities. Their
one-body entry within an edge is the mean of the incoming and outgoing
linear energies times the translation phase. The finite origin shift
of half a lattice spacing is immaterial for fixed edge labels.

One way to verify the local result is to include the smooth diagonal
of the one-body flux matrix \(b\) temporarily and subtract its sea
expectation. Restoring the omitted constant spatial mode then subtracts
a conserved diagonal operator \(Z=\sum b(k,k)(n_k-n_k^0)\).
Its symbol is constant at each edge up to \(O_E(a^2)\). Thus
\(\|ZP_E\|=O_E(a^2)\) on the separately neutral sector; the compressed
normal-ordered flux itself is \(O_E(1)\). Both definitions of the
square consequently give the same compressed limit, including their
vacuum subtractions. Wick expansion of the smooth version gives
the quadratic kernel \(b(1-2P)b\) and a normal-ordered quartic
kernel of two-by-two minors. At the two edges the one-body symbol
has rank one, so the quartic vanishes after compression. At \(x=0\)
the quadratic kernel is, up to the separable half-site phase,
\[
  \frac{\cos((p+k)/2)}{8}
  \left[C_0(1+\sin p/2)(1+\sin k/2)+C_2/4\right].
\]
The same reflection used for \(g_N\) gives this identity. Taylor
expansion for \(p,k\) at the same edge gives the two stress
coefficients above. A single inter-edge hop changes the edge charges.
Its large, spatially staggered coefficient explains why an
unprojected pointwise assertion would require additional control.
[Full microscopic-square matrix test with intermediate states](scripts/tensor_null_clock_xx_current.py)

For a fixed integer spatial Fourier label \(m\) and a fixed smooth
compactly supported time window \(w\), the conclusion is stronger.
Acting on each finite-energy, neutral input, the space-time smeared
ports converge **in vector norm**, including states outside the input
subspace. Use the normalized spatial sum with phase \(e^{+imx}\).
From a fixed Slater input, any one-replacement output has transfer
\(m\) exactly. Its changed orbitals are therefore within bounded
distance in momentum steps of a Fermi edge or a pre-existing
excitation. For two replacements the exact unsigned bound on every
amplitude is \(O(1)\), since they are minors of the unscaled flux
matrix. The number of possible final sets at excitation energy
\(\le r\) is \(O_E((1+r)^4)\), independent of lattice size. The
factor \(\widehat w(E_f-E_b)\) makes the total outgoing high-energy
norm uniformly small. At any fixed final energy, nonzero inter-edge
charge transfer by one is forbidden by the fixed Fourier momentum.
Two-pair transfer by a reciprocal lattice vector is allowed, but
its minor tends to zero. The fixed-sector limits and this uniform
tail estimate establish the assertion by taking the final energy
threshold to infinity.

Invert the two ports. The right stress is
\((S_L-7S_R)/8\), the left is \((S_R-7S_L)/8\). Divide the chosen
mode by its time-window Fourier factor, which must be nonzero
at the signed chiral frequency. Write \(L_{-m}\) for the right
stress mode of physical momentum \(+m\), \(m>0\). On the sea this
creates exactly \(m\) right particle–hole states with amplitudes
\(r+m/2\), \(r=-m+1/2,\ldots,-1/2\); its adjoint \(L_m\) kills
the sea. Therefore the vacuum commutator of the **microscopic
measurements** tends to
\[
     \langle[L_m,L_{-m}]\rangle_\Omega
        =\sum_{r=-m+1/2}^{-1/2}(r+m/2)^2=(m^3-m)/12.
\]
This is the familiar Virasoro central charge \(c=1\) of a chiral
complex fermion, recovered here using the two full-band square
measurements. The same computation on finite excitations gives
\([L_m,L_n]=(m-n)L_{m+n}+
\delta_{m+n,0}(m^3-m)I/12\): the one-body shifts
\(|r\rangle\mapsto(r-m/2)|r-m\rangle\) have the first bracket,
and fermion reordering contributes the vacuum term. For the
microscopic products the conclusion is in **matrix elements**:
write \(\langle\chi,A_NB_N\psi\rangle=
\langle A_N^\dagger\chi,B_N\psi\rangle\) and use vector-norm
convergence on both fixed test states.

There is an independent zero-mode check. With the normalization
above, the exact bare full-band square has vacuum mean
\[
  N^2\!\left(\frac{11}{256}+\frac{7}{48\pi^2}\right)
                      +\frac1{18}+O(N^{-2}),
\]
by expanding the finite-ring flux formula. Subtracting the exact
finite-ring mean sets the vacuum energy to zero. Subtracting only
the leading bulk term leaves \((1-7)/(8\cdot18)=-1/24\) per
isolated chiral stress, the cylinder Casimir energy in these units.

This also tests the putative constraint mechanism. For the two
independent chiralities define the energy and momentum modes
\(H_m=L_m+\bar L_{-m}\), \(P_m=L_m-\bar L_{-m}\). Then
\[
 [H_m,H_n]=[P_m,P_n]=(m-n)P_{m+n},\qquad
 [P_m,H_n]=(m-n)H_{m+n}+
       \delta_{m+n,0}(m^3-m)I/6 .
\]
The central terms cancel in the energy–energy bracket and add in
the mixed bracket. Shifting the zero of energy can change the
linear term in \(m\); the cubic term survives. The microscopic
chain thereby supplies genuine generators of local stress and a
specific obstruction to imposing both as first-class gauge
constraints on this sector. Its propagating degrees of freedom
are one-dimensional currents. A derivation of 4D gravity would
require physical tensor polarizations, quantum area dynamics and
the metric-dependent hypersurface brackets in that different theory.
[Smeared stress-mode checks](scripts/tensor_null_clock_xx_focusing.py)

There is a direct four-dimensional test of an assembly of independent
copies on angular patches. Write \(h_A\) for the normal generator
of patch \(A\), with the same radial smearing in every patch, and
\(H[N]=\sum_A N_A h_A\). Then exactly
\[
 [H[N],H[M]]
   =\sum_{A<B}(N_A M_B-M_A N_B)[h_A,h_B].
\]
For independent rays every term vanishes, including for \(N=1\)
and a spatially varying \(M\). The 3+1 hypersurface algebra on a
spatial slice would give a tangential displacement with component
\(q^{AB}\partial_B M\), which acts nontrivially on angularly
dependent data on a nondegenerate two-dimensional patch of that
slice. This excludes an additive, independent-ray construction
with only on-ray normal charges as a representation of that algebra
prior to imposing the spatial constraints. It gives a concrete
test for a coupled model: its adjacent-patch commutators must
have the tangential action with the same inverse metric that
propagates its excitations. Algebra within one ray does not
determine these inter-patch operator matrix elements.

The microscopic chain itself shows how neighboring terms can supply
a momentum current. For its actual hopping energy \(h_j\) on bond
\((j,j+1)\), the fermion anticommutators give
\[
 i[h_{j-1},h_j]=\frac{i}{4a^2}
 (c^\dagger_{j-1}c_{j+1}-c^\dagger_{j+1}c_{j-1}),\qquad
 a\sum_j i[h_{j-1},h_j]=\sum_k\varepsilon(k)\sin k\,n_k .
\]
The group velocity is \(\sin k\). Near the two Fermi points this
conserved energy flux approaches \(H_R-H_L\) above the sea, the same
momentum recovered independently from the two square measurements.
The lapse difference \(N_{j-1}M_j-M_{j-1}N_j\) in the exact bracket
is \(a(NM'-MN')+O(a^2)\) for smooth profiles. This provides an
explicit one-dimensional realization of the neighboring commutator
test with unit propagation speed. A metric operator multiplying
three-dimensional displacements is an additional requirement.

### What a constituent-spin refinement changes

These counts include all states of two elementary spin-\(s\) sites.
Two bosonic modes at fixed local occupation \(2s\) also realize exactly
this site Hilbert space by the Schwinger construction. A block of
\(2s\) *distinguishable* spins \(1/2\) contains additional representations
with multiplicity. Equal-strength exchanges from every constituent of
one block to every constituent of the other still give \(S_1\cdot S_2\).
Its unique ground state is the max-spin/max-spin singlet, since the
minimum in a block-spin sector \(s_A\ge s_B\) is
\(-s_B(s_A+1)\) in exchange units.

For the reference-spin readout, **every** large-site total singlet is
quiet. With distinguishable constituents there are exactly
\(\binom{4s}{2s}/(2s+1)\) such singlets, by subtracting the number of
states with magnetic quantum number one from the number with zero.
The microscopic Hamiltonian preserves this sector even if the exchange
energy depends on \(S_1^2,S_2^2\). Each copy contributes four reference
states at \(a^{-1}\). Hence this constituent refinement destroys the
uniform rank bound at any cap admitting the vacuum. For the two-site
quadrupole-difference readout above, the subspace with *both* block
spins zero already supplies such a counterexample when \(s\) is an
integer.

The extra dimer and bond tensor of the 64-state example also act
identically on every copy of the large-site total singlet, including
when different copies have different additive exchange energies.
Its cap \(2.10\) contains at least
\(16\binom{4s}{2s}/(2s+1)\) states in the distinguishable-spin
refinement. A nonzero vacuum tensor correlator alone does not cure
this multiplicity.

The missing states have a local diagnostic. On singlets of both blocks,
an operator supported on just one block commutes on those input states
with the cross-block exchange \(S_1\cdot S_2\), since the other block
has total spin zero. Take instead \(O_E=\sum E_{ab}s^a_i s^b_j\) on a
crossing pair of spin-half constituents, with real unit Frobenius-norm
symmetric traceless \(E\). This sends the block singlet pair to block
spins \(1,1\) and total spin two, an eigenstate of \(S_1\cdot S_2\)
with eigenvalue one. On the entire hidden block-singlet subspace
\(\|i[S_1\cdot S_2,O_E]\psi\|^2=\|\psi\|^2/16\). The identity follows
by compressing \(s_i^a s_i^b\) and \(s_j^a s_j^b\) to their respective
block singlets; each compression is \(\delta_{ab}I/4\).
This detects a constituent excitation with finite strength. It does
not supply a growing all-state cost or the gravitational constraints.
