# One noisy bit per sample can see the whole finite Wilson transfer spectrum

25 December 2026 AST · Proof for review · [One-link wall detector](WILSON_SLICE_DETECTOR.md) · [Observation rates](WILSON_PIN_INFORMATION.md) · [Posterior decay at large coupling](WILSON_PIN_TRANSMISSION.md)

## 1. Precise reduction

Use the stationary Wilson cylinder, $SU(2)$ in four dimensions, any $0<b<\infty$, finite periodic spatial sides at least three. Write $Q$ for the one-tick Markov transfer on the gauge-invariant cut space in the stationary measure. Write $\gamma$ for its log gap in all sectors. Fix any integer stride $d\ge1$, however large, and $0<\epsilon\le1$. The following are two separate experiments. All coins are independent conditional on the field. Use real unit quaternions, $\tau=\mathrm{Tr}/2$.

* At time $dt$ report a single sign $Y_t$ of conditional mean $\epsilon \tau(U_{C_t})$, using one prescribed spatial loop. The list cycles in a deterministic known order with period $p$. It needs at most $21M+3$ entries for $M$ spatial sites. Each entry is a **simple loop of length four or six**, except for one straight winding around each of the three axes.
* Alternatively at every $dt$ report one sign per positive spatial link $e$ of mean $\epsilon\Re U_e$. Use the ordinary ungauged cut variables for these emissions. This experiment is homogeneous with $p=1$.

At one phase take any bounded past word function $F$ ending at sample 0 and future word function $G$ starting at sample 0. Here and below arbitrarily long **fixed finite** windows are allowed. Translate the future by $np$ samples. Then
$$
 \boxed{\displaystyle
    \inf_{F,G}\liminf_{n\to\infty}
         -\frac1{ndp}\log|\operatorname{Cov}(F,\tau_{np}G)|=\gamma .}       \tag{1}
$$
The translation symbol in (1) is separate from the half trace. Zero correlations count as infinite rates. For every nonconstant positive eigenvalue $\lambda$ of $Q$, at sufficiently large fixed window widths the coefficient of $\lambda^{ndp}$ in the matrix of centered joint word probabilities has rank exactly its multiplicity. Window lengths need not be uniform over eigenvalues or lattice sizes.

There is a third form of the test. It suffices to treat ordinary correlations between **products** of the indicated loop half traces at distinct scheduled times, allowing gaps between insertions. The infimum in (1) is unchanged. Each individual time carries at most one loop. No coincident-time powers or sources from a full continuously varying family of walls need be estimated. For the second experiment one can choose any one of the same loops per time.

For a family with $D$ fine ticks per physical unit, take $d=D$ when $D$ is integral. A common bound $C_{F,G,b,M}\exp(-a np)$, $a>0$, on these correlations at large separations implies $D\gamma\ge a$. Conversely this gap implies that correlation bound by Cauchy–Schwarz. The prefactors and the onset of the asymptotic bound can depend on the entire finite test. Establishing the common rate is still open. A single two-point function of the reported signs need not attain the gap.

## 2. Why the small loops suffice on one cube

Here is an elementary separation argument allowing us to use very few traces. In this section generic means outside a null set in product Haar. The stationary spatial Wilson law is equivalent to product Haar at fixed lattice by strict positivity. Two configurations with the same indicated traces, in the generic set, are gauge equivalent.

Label cube vertices by subsets of $\{1,2,3\}$, writing $O$ for the empty set, $A,B,C$ for the three singletons, $P=AB,D=AC,R=BC$ for the pairs and $H=ABC$ for the last vertex. First take the subdivision of a tetrahedron with spokes from $O$ to $A,B,C$ and rim
$$
                    A\,P\,B\,R\,C\,D\,A .
$$
Use the three triangles through $O$ and the rim triangle in the unsubdivided graph, and its three quadrangles. These are seven actual loops of length four or six. Tree gauge makes all three spokes identity, and intermediate gauges on the two-edge sides leave just the products $a,b,c$ in cyclic order around the rim, up to common conjugation. The seven readings are
$$
             \Re a,\ \Re b,\ \Re c,\ \Re(ab),\ \Re(bc),\
                     \Re(ca),\ \Re(abc).
$$
The first six give all real parts and the Gram matrix of the three imaginary vectors since $\Re(ab)=\Re a\Re b-\Im a\cdot\Im b$. The last gives the signed scalar triple product by quaternion multiplication. Thus the vectors coincide up to a common proper rotation, implemented by a unit quaternion. In rank below three one can choose a proper extension. This establishes gauge equivalence on the starting subgraph.

Two additions finish the cube. First add the two-edge path $P\,H\,D$ and use its four closures with these already known simple paths from $P$ to $D$,
$$
          PAD,\quad PAOCD,\quad PBOAD,\quad PBOCD.
$$
Then add the last edge $R\,H$ and use these four paths from $R$ to $H$,
$$
          RBPH,\quad RCDH,\quad RBOADH,\quad RCOAPH .
$$
All the closures are simple and have length at most six. For an added path its four new traces are the four Euclidean inner products of its quaternion with the known path transports. Once the product is determined, any interior vertex gauge on the new path is free. The count is $7+4+4=15$ per cube.

**Independence of four paths.** Any four distinct simple paths between the same two different vertices give linearly independent transports in $\mathbb R^4$ generically. To check this, take their four unoriented incidence vectors over $\mathbb F_2$. They are distinct since the endpoints specify the order on a simple path. Translate the first vector to zero. If the remaining three have rank two they are all the nonzero vectors of their plane. If they have rank three send them independently to the three nonzero elements of $\mathbb F_2^2$. In both cases extend to a linear map on edge space separating the four vectors. Assign each edge one of $1,i,j,k$ representing the image of the edge in the quaternion group modulo its two central signs. Each product then lies on a different coordinate axis, independent of the path orientations. So the analytic determinant is nonzero somewhere, and its zero set has Haar measure zero. The argument applies to each of the two lists above. We need only a finite intersection of full-measure conditions.

## 3. Joining cubes and accounting for the center

Take two cubes across a common face. Use two further $1$ by $2$ perimeter traces, one for each of two adjacent edges on that face. Each perimeter compares the three-step detour from one endpoint to the other through one cube with the corresponding detour through the other. These loops are simple even at period three. In aligning two configurations agreeing on the readings, choose gauge on the common face so a fixed three-edge tree is identity and the fourth side is the same quaternion $h$ in both configurations. We may suppose $h$ noncentral. The gauge ambiguity on the face is a **constant** quaternion commuting with $h$. Thus after aligning the first cube the relative alignment on the face of the second one acts by a rotation $R_\theta$ about $\Im h$.

Write $x_i,y_i$ for the imaginary parts of the two detours in the original field for each chosen edge $i$. Equality of the new traces requires
$$
        (\cos\theta-1)x_i^\perp\cdot y_i^\perp+
           \sin\theta\, x_i^\perp\cdot (u\times y_i^\perp)=0,
                   \qquad u=\Im h/|\Im h| .                            \tag{2}
$$
Here the superscript projects off $u$. In product Haar, condition on the face, its tree gauge and the links orthogonal to the face. The four far edges of the detours are distinct free links. Hence the four detour products are independent Haar given these data. The two rows in (2) are independent as vectors generically, for example by the independent continuous azimuthal angles. Therefore the only remaining ambiguity is the center. The two cubes can be aligned with the same gauges on the common face by flipping the sign of every gauge on one cube if needed.

On a generic cube the stabilizer is just the simultaneous center. In tree gauge two noncommuting holonomies already force this, and the original rim variables are generically noncommuting. Our pairwise argument consequently shows that **any** fixed choices of aligning gauges on individual cubes agree modulo center on overlaps of neighbors. All cubes through a vertex are connected across faces through that vertex. Choose one lift at each vertex. The configurations now differ by edge signs $\sigma_e$. On every elementary plaquette their product is one, since the chosen lifts on that cube differ from an exact alignment by vertex signs. There are $3M$ shared faces so the extra cost is at most $6M$ traces.

Equality on the three chosen windings gives sign product one on each, since all three winding traces are generically nonzero. These tests are necessary to exclude flat central twists using contractible loops alone. All closed words now have sign product one by commuting steps with square moves, removing backtracks and using the three periods. Transporting signs from one root gives vertex signs implementing $\sigma$. This proves separation up to gauge on the whole grid. A full-measure invariant set of such configurations can be taken Borel, using the finitely many nonvanishing tests above.

In particular polynomials in these finitely many trace functions are dense in the invariant $L^2$. To see this without an inversion assumption at exceptional fields, use the compact metrizable orbit space (distance minimized over vertex gauges), approximating invariant functions there by bounded continuous ones. By regularity take a compact subset of the generic orbit set with complement of arbitrarily small stationary probability. The trace map is a continuous injection on this compact set. A bounded continuous target there is continuous on its compact image and extends with the same bound to the trace box. Approximate the extension uniformly by ordinary polynomials. The error off the compact subset is controlled by the bound and the small omitted probability. Equivalently the traces generate the invariant sigma algebra modulo null sets.

## 4. The word span and separated insertion times

The normalized transfer $Q$ is positive self-adjoint and compact and has **zero kernel on the invariant space**. One verification before the Perron transform uses $M_0\Pi D_b\Pi M_0$ as in the [wall proof](WILSON_SLICE_DETECTOR.md#2-transfer-identity), with $M_0$ the half magnetic weight, $\Pi$ the site-gauge projection and $D_b$ the product kernel $\exp(b\sum_e x_e\cdot y_e)$. Strict positivity as a quadratic form for $D_b$ follows also by expanding every exponential. All tensor moment squares have positive coefficients, and polynomials are dense on the product of spheres. Multiplication by the positive invariant $M_0$ is invertible. Restriction to the invariant subspace and Perron conjugation give the asserted properties. Constants span the top eigenspace.

Let $P=Q^d$ acting on that space. For the scheduled loop experiment denote the loop functions by $h_i$, $i$ modulo $p$, and write $M_i$ for multiplication by $h_i$. For each phase $i$ let $\mathcal V_i$ be the closed linear span of conditional expectations of all finite future sign words, given the current physical cut in that phase, including the empty word and allowing the current sign. This contains constants. Ignoring the current sign, or multiplying by it, gives
$$
                  P\mathcal V_{i+1}\subset\mathcal V_i,\qquad
            M_i P\mathcal V_{i+1}\subset\mathcal V_i .                 \tag{3}
$$
Use independence given the field and divide out $\epsilon$. In particular $P^p\mathcal V_i\subset\mathcal V_i$. A closed invariant subspace for the self-adjoint $P^p$ reduces it, hence is invariant for its positive root $P$ by polynomial approximation. On this subspace $P$ has dense range by self-adjointness and injectivity. Thus the first inclusion of (3) implies $\mathcal V_{i+1}\subset\mathcal V_i$ and cyclically **all are equal**. The second inclusion and dense range imply invariance under every $M_i$. Since constants belong to this common space, §3 gives the entire invariant space. Running time backwards gives the same conclusion for past words. This argument never applies an unbounded inverse to an individual reading.

For the per-link experiment the gauge-averaged moments of any simple loop of length $l$ are
$$
     \mathbb E\left[\prod_{e\in C}Y_e\mid [U]\right]
                         =\epsilon^l\,4^{1-l}\tau(U_C).               \tag{4}
$$
Indeed orientation does not change half trace on a single link. Integrate the independent site gauges along the cycle using
$\int\Re(Aq)\Re(q^{-1}B)\,dq=\Re(AB)/4$, by the second moments of the unit sphere. At the last vertex the trace is conjugation invariant. The gauge average is independent between slices conditional on the physical cuts, by the gauge projection of the one-step transfer at both ends. In particular extra unused signs integrate to one. With $p=1$ apply (3) using (4) for each generator. The coefficients can be extremely small on long windings, but are nonzero.

## 5. Spectral rates and ranks

If $v_F,w_G$ are the centered past and future conditional expectations at the phase cuts, the Markov property gives
$$
 \operatorname{Cov}(F,\tau_{np}G)=\langle v_F,P^{np}w_G\rangle
         =\sum_{0<\lambda<1}\lambda^{ndp}
                                      \langle v_F,\Pi_\lambda w_G\rangle .       \tag{5}
$$
Here $\Pi_\lambda$ is the eigenspace projection of $Q$. Absolute summability of the coefficients follows from Cauchy–Schwarz. For each fixed positive eigenvalue, the past and future projected spaces are both dense by §4 and hence span the entire finite-dimensional eigenspace at some finite widths. Widths can be increased by ignoring extra entries. Word indicators span the functions on every finite word alphabet. Thus the matrix of coefficients of the centered word table factors through two full-column-rank matrices in an orthonormal eigenbasis, giving the exact rank assertion. Each coefficient is identifiable in the infinite sequence by successively extracting the largest remaining exponential. In particular the first nonconstant eigenvalue occurs and no slower decay is possible. This proves (1).

Products of signs on subsets of the slots span word functions. In the first experiment each such product is replaced in expectation by the product of the corresponding loop traces times a known nonzero scalar. The same replacement works in the second experiment on the subclass using (4) at each occupied slot. This subclass alone was sufficient in (3). Equation (5) and bilinearity prove the version using only products of ordinary loop traces.

## 6. The cost of reducing the observation

A phase schedule can pass through only one reading per physical tick or even one reading per enormous number of ticks. The density argument works at **fixed** $b$, spatial grid and stride before the separation goes to infinity. It gives no condition number on the required combinations of words. In particular making the coin bias smaller or sampling less often cannot by itself improve the gap in (1). Positivity and attenuation of the means alone are insufficient. The theorem offers a specific target for a proof by inequalities on restricted loop insertions. A bound on probabilities in finite boxes requires additional quantitative work, as in the [four-arm criterion](WILSON_PIN_SCREEN.md).


## 7. Geometry checks

[Replay](scripts/wilson_mirror_loops.py) · [Record](data/wilson_mirror_loops.json)

The replay checks simplicity and adjacency for the specified list and gives explicit quaternion-unit assignments for the two four-path determinants. At lengths four and six it contracts the gauge average with the eight quaternion units, exact for the needed second moments, obtaining $1/64$ and $1/1024$ in (4) before the bias factors. With $N^3$ sites the derivative of all local readings reaches rank $6N^3$ at $N=3,4$, the full generic orbit dimension. Integer quaternion coordinates are divided by their lengths only in principle, since this divides each row by its own nonzero scalar. The script verifies minors after removing those factors by reduction modulo $1000003$. This local rank check cannot distinguish the discrete twists. Their separation uses the additional winding traces in §3.
