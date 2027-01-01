# What would a Langlands correspondence for physics have to recover?

30 December 2026 (New York) · [Interactive rectangle](RECTANGLE_WITNESS.html) · [Finite examples](scripts/physics_correspondence.py) · [All 167 prime counts](data/physics_correspondence.json) · [Lean calculations](UnifiedTheory/Audit/WilsonInformationReconstruction.lean) · [Implication for Wilson theory](WILSON_SPARSE_DELAY_RIGIDITY.md)

A precise candidate is a correspondence between a spacetime carrying fields and a quantum theory carrying a state, a rule for composing local measurements, and dynamics. Two tests of such a proposal are **what can be reconstructed from the measurements** and **which changes of description the measurements cannot see**. There are already examples where both questions have exact answers. A universal equivalence including quantum gravity remains conjectural.

A concrete candidate is the [normalized quantum correlation between sites and its products around closed paths](LOCAL_QUANTUM_GEOMETRY.md). In a restricted free theory these recover the metric, a potential and a prescribed gauge connection. For a fluctuating gauge field the [law of closed walks](WILSON_SINGLE_WALK_SPECTRUM.md) leads to a [conditional test at one energy](WILSON_FINITE_WALK_WINDOW.md).

## 1. Two curves that pass exactly the same experiment

Consider the two curves over the rationals
$$
       E : y^2=x^3-x,\qquad E' : y^2=x^3+4x .
$$
They are distinct even as elliptic curves up to rational isomorphism. The three nonidentity points of order two on $E$ are rational, at $x=-1,0,1$. Only the point at $x=0$ on $E'$ is rational among its nonidentity points of order two. Nevertheless their projective point counts agree at **every odd prime**.

Here is a direct proof. Let $\chi$ be the quadratic character extended by zero at zero. For $x\ne0$ set $z=x-1/x$. Then $x^3-x=x^2 z$, and the fibre above $z$ has $1+\chi(z^2+4)$ elements by the discriminant of $x^2-zx-1$. Neither root is zero. Consequently
$$
 \begin{aligned}
 \#E(\mathbb F_p)-p-1
  &=\sum_x\chi(x^3-x)
    =\sum_z\chi(z)[1+\chi(z^2+4)]\\
  &=\sum_z\chi(z^3+4z)
    =\#E'(\mathbb F_p)-p-1 .
 \end{aligned}                                                      \tag{1}
$$
The sum of the character is zero. The same substitution gives the rational map $(x,y)\mapsto(x-1/x,y(1+1/x^2))$ off $x=0$, the usual degree-two isogeny after extension. The [LMFDB isogeny class 32.a](https://www.lmfdb.org/EllipticCurve/Q/32/a/) lists the curves as 32.a3 and 32.a4.

I independently counted both curves, including the point at infinity, and multiplied the formal power series
$$
 f(z)=\eta(4z)^2\eta(8z)^2
     =Q\prod_{n\ge1}(1-Q^{4n})^2(1-Q^{8n})^2,\qquad Q=e^{2\pi i z}.
$$
All 167 odd primes below 1,000 give $[Q^p]f=p+1-\#E(\mathbb F_p)=p+1-\#E'(\mathbb F_p)$. For example both counts at 5 are 8, giving $a_5=-2$. The [level-32 newform](https://www.lmfdb.org/ModularForm/GL2/Q/holomorphic/32/2/a/a/) and [the eta-product table](https://math.illinois.edu/system/files/2021-04/R.%20Dicks-3.pdf#page=1) identify the series. The finite computation tests the formula. Equation (1) proves equality between the two curves at all good primes independently of modularity.

This illustrates the scope of strong multiplicity one. The [specific GL(n) clause](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L23634) compares two isobaric families with isomorphic finite local components outside a finite set and concludes isomorphism of the families. One can omit a trillion primes and still have infinitely many agreements. Agreement at any particular finite list is a different premise. Even full agreement here leaves the two equations distinct. For the status of the much broader repository claims see [Sutherland's independent verification report](https://math.mit.edu/~drew/gln/). The arguments in this note do not depend on the claimed Riemann or reciprocity proofs.

## 2. The rectangle and one additional observer

The GL(n) [metric file](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/AbcConjecture/Preliminaries/Tensor/SpectralPoints/Metric.lean#L28-L34) defines a Boolean diagonal by equality of labels, then takes the base-two logarithm of its tensor value. The two-site version repeats the last site. Its [normalization bounds distance by one](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/AbcConjecture/Preliminaries/Tensor/SpectralPoints/Metric.lean#L120-L129), so the physical numbers 3, 4 and 5 require a scale. A shared bit in this construction is a diagonal tensor. It does not by itself define communication time or a gravitational field.

For the following finite result specify the rule exactly. A split partitions the observers into two nonempty sides and carries a nonnegative weight. The cost $W(S)$ is the sum of weights of splits meeting $S$ on **both** sides. Think of a shared binary label requiring payment once for every cut it crosses. This is a weighted cut diversity. The proof concerns this model. It does not identify every allowed tensor functional with a sum of cuts.

Place $A,B,C,D$ cyclically, with $AB=CD=3$, $BC=DA=4$, $AC=BD=5$. There are seven unordered splits. The six pair distances force precisely the following weights.

| Split | Weight |
|---|---:|
| Each of the four singletons against the other three | $s$ |
| $AB$ against $CD$ | $3-s$ |
| $AD$ against $BC$ | $2-s$ |
| $AC$ against $BD$ | $1-s$ |

To see this, subtract each pair of opposite distance equations. If the singleton weights are $a,b,c,d$, the equations give $a+b=c+d$, $b+c=d+a$ and $a+c=b+d$, so they are equal. Solving for the other three weights gives the table. Nonnegativity says exactly $0\le s\le1$. Every triple costs 6 since it omits one singleton split. The four-party cost is
$$
                W(A,B,C,D)=6+s=7-w,\qquad w=1-s.                  \tag{2}
$$
Thus the invisible degree of freedom is the weight separating the two diagonals.

**One extra observer suffices in this model.** Require a common extension of the same cuts to a point $O$ lying between the endpoints of each diagonal in the metric sense. For a cut separating $AC$ from $BD$, whichever side contains $O$, the other diagonal has its two ends together and $O$ opposite. That cut contributes twice its weight to the sum of the two triangle excesses. Every other cut contributes a nonnegative amount. Hence
$$
 0\le 7-W(A,B,C,D)
 \le \tfrac12\big[d(A,O)+d(O,C)-5+d(B,O)+d(O,D)-5\big].           \tag{3}
$$
Both excesses vanish at the center. The price is forced to be **7**.

The bound is sharp even with errors. If the four distances to $O$ are at most $5/2+\epsilon$, the price is at least $7-2\epsilon$. In the table put $O$ on the triple side of each singleton split and divide each two-against-two weight equally between the two placements of $O$. Each center distance is $5/2+(1-s)/2$, attaining the bound for $0\le\epsilon\le1/2$. At $s=1$ this also verifies feasibility of the exact center.

### More than four observers

For vertices of a strictly convex polygon in cyclic order, suppose the same weighted cut system extends to a common metric point for each pair of crossing chords, with triangle equality on both chords. A positive cut cannot alternate on any cyclic quadruple by (3)'s excess argument. Its labels therefore change exactly twice around the cycle. Each cut contributes twice to the perimeter and once to the total cost. It follows that every cyclic subset has price half its perimeter, including a pair whose segment is counted twice.

In fact the complete weights restricted to the vertices are determined. Index boundary gaps cyclically by $i$ between $i$ and $i+1$. For $i\ne j$, the weight with changes precisely at $i,j$ is
$$
   \frac{d(i,j)+d(i+1,j+1)-d(i,j+1)-d(i+1,j)}{2}.                 \tag{4}
$$
Check one cut at a time. The expression vanishes unless both gaps switch. With exactly two switches they have opposite directions and give one. This proves full recovery of the weights after merging identical restricted splits.

There is a related result with different hypotheses in [Arithmetic tensor geometry, Theorem 4.2](https://mathcommunity.github.io/oai-math-revised/papers/Arithmetic-tensor-geometry-December-11-2026/paper.pdf#page=10). If the **convex region** embeds isometrically in a spectral space, the diagonal cost equals normalized mean width. On the rectangle with vertices $(0,0),(3,0),(3,4),(0,4)$ the Gaussian maximum is $3(G_1)_++4(G_2)_+$. Multiplying its expectation by $\sqrt{2\pi}$ gives 7. The finite center proof requires the weighted cut model. The flat law uses the much richer geometry of the whole region.

## 3. A quantum measurement can supply the missing local scale

In smooth four-dimensional spacetimes that are future and past distinguishing, the chronological order determines the conformal class. Write $g=\Omega^2 g_0$ for one representative $g_0$ of that class. The missing positive function $\Omega$ matters for proper times and curvature. A volume measure fixes it since $dV_g=\Omega^4dV_{g_0}$. The [causal set review, §2](https://link.springer.com/article/10.1007/s41114-019-0023-1) gives the precise order theorem. The statement does not promise that an arbitrary finite order has a unique continuum realization.

A quantum version of this scale measurement is available under concrete field assumptions. Use signature $(-,+,+,+)$, natural units, a canonically normalized free scalar in a Hadamard state, and its Wightman two-point function $W_2$. For a smooth curve $\gamma$ from $x$ with spacelike tangent $v$, the short-distance singularity implies
$$
 \lim_{\epsilon\downarrow0}4\pi^2\epsilon^2 W_2(x,\gamma(\epsilon))
       =\frac1{g_x(v,v)}.                                         \tag{5}
$$
Indeed twice the world function is $\epsilon^2g_x(v,v)+O(\epsilon^3)$, the leading transport coefficient tends to one, and the logarithmic and smooth terms disappear after multiplication by $\epsilon^2$. See [Perche and Martín-Martínez](https://arxiv.org/abs/2111.12724) and [Saravani, Aslanbeigi and Kempf](https://arxiv.org/abs/1510.02725). If $v$ is chosen unit spacelike for $g_0$, (5) measures $\Omega(x)^{-2}$. With order already given, one such calibrated limit per point suffices.

The calibration carries physical content. Rescaling the field changes the inferred length. The leading singularity leaves many different states possible. This result assumes a smooth spacetime, known point correspondence and a specific field normalization. It gives a test of what the quantum correlations encode while leaving the origin of spacetime and of the field law open.

## 4. Two time separations recover quantum dynamics on a dense domain

Here is an exact reconstruction statement on the quantum side. Assume a Hilbert space, a self-adjoint Hamiltonian $H\ge0$ and a common labelled linear family of vectors $v_F$ with dense span, for example states created by local words on a cyclic vacuum. Suppose we know **all** matrix entries
$$
 C_t(F,G)=\langle v_F,e^{-tH}v_G\rangle
                    \quad\text{at just }t=s,u,\quad 0\le s<u .     \tag{6}
$$
Physical time units are calibrated. Then the labelled vectors and $H$ are determined up to a common unitary. This is an infinite-data version of the [generalized eigenvalue method for correlation matrices](https://arxiv.org/abs/0902.1265).

Take the vector space on the labels, quotient by the null space of $C_s$ and complete. The map $[F]\mapsto e^{-sH/2}v_F$ is isometric onto a dense subspace, because $e^{-sH/2}$ is bounded, injective and has dense range. It extends to a unitary. The second form satisfies $0\le C_u\le C_s$, so it represents a unique bounded positive contraction $T$ on this completion. Under the unitary, $T=e^{-(u-s)H}$. The spectral calculus recovers $H=-\log T/(u-s)$, even when zero belongs to the continuous spectrum of $T$. The original vectors are $T^{-s/(2(u-s))}[F]$ on their natural domain, guaranteed by the assumed realization. This inverse can be arbitrarily unstable. If labels include a specified bounded operator algebra acting by left multiplication on word vectors, its action is recovered on a dense set and hence throughout the space.

For the gap, use $B_t=C_t-C_{t+a}$ for any fixed $a>0$. The same construction maps labels to $e^{-sH/2}(1-e^{-aH})^{1/2}v_F$, with dense range on $(\ker H)^\perp$. If this space is nonzero the lower positive spectral edge is
$$
 g=-\frac1{u-s}\log
       \sup_{B_s(F,F)>0}\frac{B_u(F,F)}{B_s(F,F)}.                  \tag{7}
$$
This follows by the variational principle applied to $T$ on that subspace. A finite set of probes gives a **lower** bound on the supremum, hence an **upper** bound on the gap. A missed weakly coupled state can lower the true edge. Keeping every labelled pairing at two delays is a demanding premise even if a trillion other delays are discarded.

## 5. Which local measurements determine a Wilson law?

On a fixed ordinary periodic four-dimensional $SU(2)$ lattice with all sides at least five, every set of up to three distinct unoriented links is a forest. Its variables have exactly independent Haar law at every Wilson coefficient. To prove it, average over independent Haar gauges at the vertices of the forest. At any fixed starting field the transformed edges are independent Haar by removing leaves successively. Gauge invariance of the original law gives the claim. In particular the collection of all these small marginals contains no information about the coefficient.

In contrast, in the specified one-parameter isotropic Wilson family even a single averaged plaquette observable identifies the coefficient on the cube. Put $S=\sum_f\operatorname{Re}\operatorname{Tr}(U_f)/2$ and use weight $e^{bS}$. By symmetry the mean of any one face is $\mathbb E_b S/\#\{f\}$. Its derivative in $b$ is $\operatorname{Var}_b(S)/\#\{f\}>0$. The strict inequality follows from full support and nonconstancy of $S$. This uniqueness at a known cutoff says nothing about the computational difficulty of finding the spectrum or its stability as the cutoff is removed.

The [new Wilson test](WILSON_SPARSE_DELAY_RIGIDITY.md) uses a different kind of local data, the probabilities of the **same event** in reflected pairs of small spacetime boxes. Five delays allow one violating direction. More generally a fixed list of $2r+1$ delays can tolerate $r-1$ exceptional frequencies. The proof uses a positive spectral measure, the freedom to form local linear combinations, and Lorentz symmetry to exclude the possibility that a finite set of exceptional energies accounts for a relativistic low-mass sector. The required probability bound on the actual Wilson law remains open.

## 6. What a correspondence would need to preserve

A candidate dictionary would match regions to algebras of observables, a preparation to a state, gluing of regions to composition of amplitudes, and translations to quantum evolution. Recovering a geometry would mean recovering it up to the appropriate diffeomorphisms and gauge changes. Recovering a quantum description would mean recovering transition amplitudes and the representation of the labelled operators up to unitary equivalence. The dictionary must specify which regions are available as input and which are to be inferred. Supplying a full coordinate system with a metric in the labels would assume part of the sought conclusion.

There are two useful precedents. [Maldacena's AdS/CFT proposal](https://arxiv.org/abs/hep-th/9711200) relates certain theories of gravity to lower-dimensional quantum field theories. [Ryu and Takayanagi](https://arxiv.org/abs/hep-th/0603001) give a concrete entropy and area relation in a static semiclassical setting. [Kapustin and Witten](https://arxiv.org/abs/hep-th/0604151) connect geometric Langlands directly to electric-magnetic duality in twisted supersymmetric gauge theory. None of these statements establishes a duality for general spacetime and quantum mechanics or a gap for pure four-dimensional Yang–Mills.

For our [causal clock construction](CAUSAL_ORDER_CLOCK_BRIDGE.md) a useful next test is to compare local scale recovered from volume with scale recovered from a specified correlation singularity, on the same continuum family. Matching the two would test a shared geometry. The further problem is to recover the composition law and the allowed states, and to prove their consistency under refinement. The rectangle shows why adding an appropriate compatibility relation can accomplish more than adding another table of marginal measurements.

## 7. Checks and scope

The [replay](scripts/physics_correspondence.py) uses integer series multiplication, direct finite-field counts and exact fractions. It covers 33 rectangle examples, all 1,009 nontrivial splits up to complement for polygon sizes four through ten, sparse polynomial tests, two atom examples and four matrix recoveries in a nonorthogonal basis. Run it with the following command from the repository root.

~~~sh
python3 -B scripts/physics_correspondence.py
~~~

The [Lean file](UnifiedTheory/Audit/WilsonInformationReconstruction.lean) checks 15 selected deductions including the solution of the six distance equations, the diagonal witness bound given the split sums, the discriminant and curve substitutions, and the one-mode and two-mode determinants. It does not formalize the analytic reconstruction, all-primes counting proof or the Wilson limits. The standalone check uses the existing project verifier.

~~~sh
python3 -B - <<'PY'
import os, sys
sys.path.insert(0, "scripts")
import check_wilson_invariant_return as replay
replay.AUDITS = ("InformationReconstruction",)
replay.verify_lean(os.environ.copy())
PY
~~~
