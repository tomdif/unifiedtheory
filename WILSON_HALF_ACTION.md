# The half-charge action and a flat time collar

26 December 2026 · Proof for review · [Normalization and lower bound](WILSON_CUBICAL_CURVATURE.md) · [Twisted holonomies](WILSON_TWISTED_SHORT_BOXES.md#3-holonomies-at-zero-and-small-curvature) · [Long-cylinder comparison](WILSON_TWISTED_CHARGES.md#4-a-lower-integral-with-a-single-change-of-closing)

## 1. The geometric problem

Use a flat four-torus with unit period coordinates and an arbitrary positive constant metric. Take a rank-four alternating matrix $\omega$ over $\mathbb F_2$. For the traceless curvature of a unitary rank-two bundle with $c_1\bmod 2=\omega$ use the action
$$
           {\cal S}=\tfrac12\int|F|^2,\qquad |v|^2=-\tfrac12\operatorname{tr}(v^2)
$$
with the induced metric on two-forms. We need the following facts.

1. The infimum of $\mathcal S$ over these connections is $\pi^2$ for every flat shape.
2. For any spatial rectangle $X$ and $\eta>0$, there is a finite $T$ and a smooth connection on $X\times(\mathbb R/T\mathbb Z)$ with the prescribed bits, action $\le\pi^2+\eta$ and traceless curvature identically zero on an open time collar of positive width. It can therefore be extended to arbitrary longer times by insertion of a flat cylinder at zero additional cost.
3. The two assertions admit fixed finite families of near-minimizers on compact shape ranges for a given tolerance. The second can be discretized with the time-dependent region having bounded physical length independently of the length of the inserted flat cylinder.

The Chern number calculation in [the geometric estimate §4](WILSON_CUBICAL_CURVATURE.md#4-chern-numbers-in-quaternion-units) proves the lower bound. We give a construction for the reverse estimate. In particular we do not infer a charge-$1/2$ minimizer from moduli of bundles with integral charge. There is no appeal to a tunneling formula in the quantum theory here.

## 2. A complex structure for each generic metric

Lift $\omega$ to an integral two-class $\alpha$ with square $-2$. In fact the rank-four alternating forms in dimension four over $\mathbb F_2$ are all equivalent by symplectic basis reduction. A binary change of basis lifts to an orientation-preserving integral unimodular matrix, by elementary additions and signed permutations. Start from $dz_1\wedge dz_2-dz_3\wedge dz_4$ and pull back. In particular $\alpha$ is primitive. The wedge pairing on constant real two-forms has signature $(3,3)$. Write $\gamma_+$ for projection onto the self-dual three-plane of a metric.

There is a dense set of constant metrics with
$$
     \alpha_+\ne0,\qquad
     \gamma_+\notin\mathbb R\alpha_+\quad
       (\gamma\in H^2(T^4;\mathbb Z),\ \gamma\notin\mathbb R\alpha).  \tag{1}
$$
To see the density, the self-dual plane varies over an open set of positive three-planes locally. At a Euclidean frame trace-free symmetric metric variations give an isomorphism to the tangent space $\operatorname{Hom}(\Lambda^+,\Lambda^-)$ of dimension nine. For the kernel diagonalize the variation by an oriented orthogonal change. For a diagonal variation $h$ with trace zero, constancy of the star to first order on the sums and differences of complementary coordinate forms forces $h_i+h_l=0$ for every pair, hence $h=0$. This proves the local statement. For two independent forms $\alpha,\gamma$ failure of independence of their restrictions under pairing with a three-plane is a proper determinantal condition. Indeed on ordered triples the minors are polynomials and one can choose two test vectors with independent pairings by nondegeneracy. Vanishing cannot contain an open set of positive triples. The same argument excludes $\alpha_+=0$. Apply Baire to the countably many conditions.

Fix such a metric. Choose the oriented parallel complex structure with Kähler form
$$
                  \Omega=\sqrt2\,\alpha_+/|\alpha_+| .
$$
In an orthonormal frame any self-dual form of norm $\sqrt2$ is $e^{12}+e^{34}$ after orientation-preserving rotation. Thus this indeed gives a complex structure on the real quotient by translations, without any condition that the lattice be invariant under multiplication by $\mathrm i$. In complex dimension two the real $(1,1)$ forms are $\mathbb R\Omega\oplus\Lambda^-$. Consequently the integral classes of type $(1,1)$ are exactly $\mathbb Z\alpha$, and
$$
                      \int\alpha\wedge\Omega>0 .                      \tag{2}
$$
Here harmonic representatives for the flat metric are constant. This complex torus has no nonzero effective divisor. Such a divisor would have positive area, hence nonzero class, and its square would be negative. On a torus its intersection with a generic translate is nonnegative. Indeed for each irreducible component, translations making it equal to one of finitely many components lie in a finite union of cosets of proper closed stabilizers. Avoid these and use positivity of local complex intersection multiplicities. Translation preserves the homology class.

## 3. A stable extension of charge one half

Let $L$ be a holomorphic line bundle of first Chern class $\alpha$. Its existence is the integral $(1,1)$ case of the [Appell–Humbert theorem](https://math.stonybrook.edu/~cschnell/pdf/notes/abelian-varieties.pdf#page=18). Since the holomorphic tangent bundle is trivial, [Hirzebruch–Riemann–Roch for compact complex manifolds](https://www.numdam.org/item/CM_1977__34_3_279_0.pdf#page=3) gives
$$
                  \chi(L^{-1})=\tfrac12\int\alpha^2=-1 .
$$
In particular $H^1(L^{-1})\ne0$. Take a nonsplit extension
$$
                0\longrightarrow{\cal O}\longrightarrow E
                           \longrightarrow L\longrightarrow0.        \tag{3}
$$
It is locally free since both end terms are. Equivalently take a nonzero Dolbeault class in degree one in the upper-right entry of the triangular $\bar\partial$ operator.

This $E$ is slope stable. For a rank-one subsheaf use its double dual $D$, a line bundle. The inclusion extends to a nonzero map $D\to E$, by extension across isolated points in local frames, and the first Chern class is unchanged. If the composite to $L$ is zero then $D$ maps nontrivially to $\mathcal O$ and has degree at most zero. If nonzero, the section of $L D^{-1}$ has no zeros because there are no effective divisors. It would identify $D$ with $L$ and split (3). This is impossible. Since the slope of $E$ is positive by (2), the strict inequality follows for every subsheaf of intermediate rank.

Use the compact Kähler [Uhlenbeck–Yau existence theorem](https://onlinelibrary.wiley.com/doi/10.1002/cpa.3160390714) with its [subsequent note](https://onlinelibrary.wiley.com/doi/10.1002/cpa.3160420505). The Hermitian–Einstein connection has traceless curvature of type $(1,1)$ primitive with respect to $\Omega$, hence anti-self-dual. Since $c_1(E)=\alpha$ and $c_2(E)=0$, the charge in the first link is $Q=1/2$. Equality in (5) there gives $\mathcal S=\pi^2$.

For a nongeneric metric approximate it by (1) and measure each of these connections in the original metric. The quadratic action densities as forms on the fixed two-form space have relative error tending uniformly to zero, regardless of the size of the curvature of the chosen connections. This proves the infimum assertion. It avoids having to pass to a limit of the connections at a special metric.

## 4. An arbitrarily inexpensive flat collar

Fix $X$, use time circumference $T$ increasing, and use a generic metric arbitrarily close to the chosen rectangular one in relative norm on tangent vectors. Choose these relative errors tending to zero as $T\to\infty$. On each such metric the traceless curvature is anti-self-dual. In a time slab of width four the integral of $|F|^2$ is $O(1/T)$ by averaging. We give the details needed to flatten an interior slab with vanishing extra action.

### 4.1 Small curvature on an interior slab

Work first in the generic flat metric, using balls of a fixed radius smaller than the injectivity radius and the distance to the ends of this slab. These radii can be chosen independent of $T$. For $f=|F|^2$ the Bianchi and Yang–Mills equations give
$$
                        \Delta f\ge-C f^{3/2}                         \tag{4}
$$
with $\Delta$ the sum of second derivatives. Indeed apply a covariant derivative and sum in the Bianchi identity for $F_{ij}$, commute the other two second derivatives past the divergence and use zero divergence. Only brackets of curvature components remain in $\sum_k\nabla_k\nabla_k F_{ij}$. The differentiated norm square has the additional nonnegative gradient term.

On such a ball maximize $d^4 f$ where $d$ is distance to the boundary. If the maximum is positive and attained at $p$, then $f\le16 f(p)$ on the ball of radius $d(p)/2$ about $p$. By (4) the function $f+C' f(p)^{3/2}|x-p|^2$ there is subharmonic. Apply its mean value inequality at
$$
           r=\min(d(p)/2,c f(p)^{-1/4})
$$
with $c$ sufficiently small, to get $r^4 f(p)\le C\int f$. At small total integral the second term cannot attain the minimum, so the maximum of $d^4 f$ is bounded by $C\int f$. This gives $\sup |F|=o(1)$ on the middle slab of width two, also in the target metric.

### 4.2 A comparison to a flat connection on that slab

Use a slightly enlarged spatial fundamental box in the cover, in spatial coordinates of period one, times an interior closed subinterval of the slab. In a radial frame the traceless connection has maximum norm $O_X(\varepsilon)$ where $\varepsilon=\sup|F|$. This follows by integrating $t(x-p)^i F_{ij}(p+t(x-p))$ from the center $p$ in radial gauge. On each overlap of this box with a unit shift the projective frame transition has derivative $O_X(\varepsilon)$ by the transformation law. Lift these transitions on the contractible overlaps to $SU(2)$. The two orders on a coordinate square agree up to $(-1)^{M_{il}}$, where $M$ is the spatial submatrix of $\omega$. In fact lifting an $SO(3)$ trivialization through the square gives exactly the obstruction $w_2$ on that coordinate torus. In rank two complex bundles this obstruction is $c_1\bmod 2$, as is seen by removing square roots of the determinant transitions. The signs are constant on connected overlaps.

In rank four the spatial $M$ is nonzero. Evaluate the three transition functions at fixed points of their overlaps. They satisfy the signed commutations to $O_X(\varepsilon)$ by the derivative bound. The spatial quaternion estimate in [the holonomy argument](WILSON_TWISTED_SHORT_BOXES.md#3-holonomies-at-zero-and-small-curvature) gives exact constant transitions $h_i$ within $O_X(\varepsilon)$. These define a flat projective bundle. It is close to the original one in the following explicit sense.

Use translates of the enlarged box as charts and a partition of unity on the fixed spatial torus subordinate to small embedded subcharts. In each use the local identity between the two radial and constant frames. Express this local identification in any other overlapping frame as a unit quaternion $k h^{-1}$, where $k$ and $h$ are the actual and constant transition products along the same ordered coordinate shifts. Their simultaneous central discrepancies cancel on triple overlaps, so they define the transition law $q\mapsto k q h^{-1}$ on a real four-dimensional vector bundle of identifications. For clarity the inverse shifts use inverse transitions. Products for shifts in several directions can be taken through the intermediate translates containing the overlap point, since the enlarged box is a product. Interchanging adjacent different shifts contributes the same sign on both sides, and immediate reverse shifts cancel. These rules also prove the cocycle identity for the vector bundle. The partition can be chosen with bounded first derivatives independently of $T$.

All the local identity sections in a common chart are $1+O_X(\varepsilon)$ with derivatives $O_X(\varepsilon)$. Their weighted sum therefore stays nonzero and its normalization gives a projective isomorphism differing from the local identity by $O_X(\varepsilon)$ in $C^1$. In this identification the connection is $A_f+a$, where $A_f$ is flat and $\|a\|_\infty=O_X(\varepsilon)$. Replace it by $A_f+\theta a$ on the slab, with $\theta$ smooth, one near the two ends, zero on an inner collar and with bounded derivative. Its curvature is
$$
       \theta F+d\theta\wedge a+(\theta^2-\theta)a\wedge a .
$$
The changed action is $O_X(\varepsilon^2)$ on a domain of bounded physical volume. The determinant part can be left unchanged. This proves the second assertion by taking $T$ sufficiently large. In the middle of the flat collar the bundle is a spatial flat bundle times an interval in temporal gauge. Extending this interval changes neither action nor flux.

## 5. Discretization with fixed accuracy

Fix a positive compact set of spatial shapes, and a tolerance $\eta$. In the first assertion take also a compact set of aspect ratios. An arbitrarily small relative change of metric changes the action on any fixed smooth connection by an arbitrarily small relative amount. A change of lengths by coordinate rescaling preserves the center bits and the property of being flat on a product collar. Start with tolerance $\eta/4$ and take finite covers of the shape sets by these neighborhoods. This gives finitely many templates, with bounds on all derivatives needed below in fixed local frames, positive collar widths in the second construction and a uniform finite bound on the required nonflat time length. They can be rescaled slightly in time to fit an integer number of mesh ticks through the nonflat part and the two end collars. Thus for mesh $1/R$ and spatial sizes $N_i/R$ in the spatial set, there is a uniform family of discretizations for all sufficiently large $R$. In the second case allow any integer total number of time steps above a fixed constant times $R$, inserting extra time in the flat part.

We describe the link representation to specify the action estimate. Use projective parallel transport on edges in arbitrary vertex frames. Choose an $SU(2)$ lift for each edge. On each face choose the sign of its holonomy nearest to identity in $SU(2)$. These correcting signs form a closed background with periods $\omega$. For example use smooth local lifts over each small cell. Products of the local lifts give the near-identity choice, and the discrepancies of edge lifts are central. On each small cube this gives the cocycle identity. The face signs represent the obstruction to extending lifts from the one-skeleton over the two-skeleton, hence $w_2$ of the projective bundle. One can also parallel transport in $U(2)$, choose edge square roots of determinant transport and remove them. Around each face their product differs from the small square root obtained by integrating the determinant curvature by this sign. Multiplying over a coordinate sheet gives $(-1)^{\langle c_1,\text{sheet}\rangle}$. By edge signs move to the prescribed simultaneous seams. These choices do not change the signed curvatures.

In the cylinder construction cut inside the flat interval. On a flat product portion choose time links identity and one fixed signed flat spatial representative $R_{\rm sp}$ on every slice. This is possible in the seam convention by putting all temporal signs on a time cut in the bounded portion and using temporal gauge in the flat portion. The spatial signed flat equations then identify every slice in it with one of the two spatial orbits, constant in time. One can insert further copies of this flat slice exactly. Moving the temporal stack to another layer within the bounded portion uses spatial seam flips there.

On a cell the signed face has imaginary part $R^{-2}F_{il}+O(R^{-3})$ in a local frame, by integration around the square. It vanishes identically on the flat product region. For the regular stationary action of any depth $j$ as in [the saddle formula (3)](WILSON_ISOTROPIC_SADDLES.md#2-a-uniform-analytic-branch), the resulting field $V$ has
$$
             \max_p |1-\sigma_p V_p|\le C R^{-2},\qquad
             A_j(V)=\mathcal S+O(R^{-1}).                            \tag{5}
$$
Here $\mathcal S$ is the action of the chosen smooth field after any small coordinate adjustment. For the bare Wilson term this is Riemann summation. For the regular action, the sum of absolute values of the face insertions to power one is $O(R^2)$ and the sum of squares is $O(1)$, even for arbitrarily long inserted flat cylinders. A transported face differs from the corresponding orientation at the base by $O((1+l)R^{-3})$ for path length $l$, using the bounded covariant derivative and telescoping unit increments. The positive reference has a uniformly exponentially summable transport kernel whose constant-mode quadratic multiplier is the identity. To bound its energy error, one may apply the transported kernel to the face vector first. For each path term the $\ell^2$ difference of the shifted, transported array from the original is $O(l/R)$ by telescoping the unit-shift difference, since a unit difference has support on $O(R^4)$ sites and magnitude $O(R^{-3})$. The shifts with transport are isometries. Thus the squared reference contributes its constant-mode price up to $O(R^{-1})$. The three-insertion remainder costs $O(R^{-2})$ by retaining two insertions in $\ell^2$ and bounding the rest by the maximum chord in the convergent word norm. This proves (5) uniformly in $j$ and in the flat extension length.

It follows that in all these cases one can achieve $A_j(V)\le\pi^2+\eta$ with arbitrarily small maximum signed chord. In the long cylinder the action needed for the change is confined to a bounded physical time interval up to the exponentially decaying tails of the regular price. The argument is classical. A lower bound for a quantum integral requires control of the measure around this construction.

