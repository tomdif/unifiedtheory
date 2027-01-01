# Selecting Haar integrations by the face incidence matrix

25 December 2026 (New York) · Proof for review · [Exact checks](scripts/wilson_surface_pivots.py) · [Record](data/wilson_surface_pivots.json) · [Earlier circuit count](WILSON_SLICED_CIRCUITS.md)

## 1. A smaller intersection factor

Use finite sets of square faces in the cubic lattice, or on periods at least five. Let $D$ be the matrix over $\mathbb F_2$ with one column per occupied face and one row per used link. Entries record incidence. Call a collection $I$ of rows sufficient if it spans the row space. Equivalently a subset of faces has even degree on all links as soon as it has even degree at $I$.

Take a nonempty even set $C$, so $D{\bf1}=0$. Use the fundamental Wilson activity
$$
 z_1(C)=(2u)^{|C|}\int \prod_{p\in C}\operatorname{Tr}U_p\,dU .
$$
Let $a(C)$ be the largest number of nonempty even pieces in a partition of $C$. On a circuit $a=1$. For $i=2,4,6$ let $D_i$ consist of the rows of degree at most $i$, and put
$$
 r_4=\operatorname{rank}D_4-\operatorname{rank}D_2,\qquad
 r_6=\operatorname{rank}D-\operatorname{rank}D_4.
$$
Then
$$
 \boxed{\displaystyle
     |z_1(C)| \le 4^{a(C)} u^{|C|} 2^{r_4}5^{r_6}.}                \tag{1}
$$
The same estimate applies upon fixing arbitrary values on all links outside an optimizing $I$. In particular if the graph of faces joined across degree-two links is connected, the bound is $4u^{|C|}$ regardless of how many cycles the intersection graph contains. In general if that graph of faces has $s$ components and $C$ is a circuit, $r_4+r_6=s-1$ by the equality constraints and the one-dimensional kernel of $D$.

**Proof.** Choose a basis from $D_2$, extend it through $D_4$, then extend it to a basis of the whole space of rows. Fix the other link variables, keeping all their matrices in the integrand. Each face still has at least one selected link because no column of $D$ is zero and $I$ is sufficient. In a face trace combine the fixed transport between consecutive selected sides into a unitary corner matrix.

Apply the [quaternion Haar formula](WILSON_SLICED_CIRCUITS.md#7-the-integral-at-intersections) on the selected links only. A link with $2m_e$ occurrences contributes $1/(m_e+1)!$ per pairing. Each pairing system glues the reduced polygons to closed surfaces, allowing orientation reversals and counting a separate vertex at each circle of corners. Their components partition the faces into sets even on all selected links, hence even on **every** link by row sufficiency.

Write $V$ for the number of vertex circles, $E=\sum_{e\in I}m_e$, $F=|C|$. Euler gives $V-E+F\le 2a(C)$. Every circle gives the trace of a product of unitary matrices, including the skew forms, transposes and the fixed corner transports. Its modulus is at most two. The absolute estimate after summing pairings is therefore
$$
 4^{a(C)}u^F\prod_{e\in I}
       \frac{2^{m_e}(2m_e-1)!!}{(m_e+1)!}.
$$
The three factors are $1,2,5$. The chosen basis minimizes the cost because the degree-two and degree-at-most-four spans each have maximal possible dimension in the chosen basis. This proves (1).

In the [forest argument](WILSON_SLICED_CIRCUITS.md#7-the-integral-at-intersections) the complement of any forest of links is sufficient. Indeed a mod-two face boundary supported in a forest vanishes. Thus (1) always gives at least the previous saving. It can save more even when the intersection graph has cycles.

## 2. Consequence for the rooted sum and a test case

For the 4D periods and roots of [the sliced-circuit estimate](WILSON_SLICED_CIRCUITS.md#1-statement), the conclusion
$$
        \sum_{C\ni p} t^{|C|}|z_1(C)|<.186
       \qquad (tu\le .26046)
$$
now holds for the class of circuits satisfying
$$
        2^{r_4}5^{r_6}\le 3^{h_4/4}15^{h_6/4},                     \tag{2}
$$
where $h_i$ are the full link counts of degree $i$. Indeed apply (1) before using the same count. This does not presume (2) on other circuits.

Here is an explicit test in $\mathbb Z^4$, with coordinates $x,y,z,w$. For each of the four unit $xy$ cells of the $2\times2$ square at $z=w=0$, take the product of the cell with a path of three unit edges in the $zw$ plane. If the two lower coordinates of the cell have even sum, use directions $z,w,z$, otherwise $w,z,z$. Also use each reversed-sign direction list from the same start. Take the mod-two boundary of the resulting sum of 24 cubes.

The checker gives 88 faces, 152 links of degree two, 12 of degree four and rank 87 already on the degree-two rows. Hence this is a circuit. The degree-four graph has two links outside a maximal forest. The forest estimate gives $16u^{88}$, (1) gives $4u^{88}$ and the exact signed integral is **$u^{88}/2$**. This is a strict improvement in the activity bound on this example. The example itself also passed the old counting condition.

For an independent check of the integral, fix one of two different spanning forests of the intersection graph to the identity. In the four fundamental matrix entries around each face use row and column bits $a,b$. A reversed side is $(-1)^{a+b}U_{1-b,1-a}$. A Haar pairing imposes that the two row bits are opposite and the two column bits are opposite, with the signs of the two skew forms. The code sums each resulting system of bit constraints component by component, retaining the parity of the sign. For the first forest six of the nine pairings contribute $2^{64}$ each and three contribute $2^{66}$ each before division by $2^{152}6^2$ and multiplication by $2^{88}$. Both choices give the same final value. The checker also recovers $4u^6$ for a cube and $16u^{12}$ for two cubes meeting in a link.

## 3. A bound with arbitrary representation labels

Give each face in the support a positive integer $k_p$ indicating the representation $\operatorname{Sym}^{k_p}\mathbb C^2$ of dimension $k_p+1$. Let $N=\sum_p k_p$. Write $c_j$ for any nonnegative normalized central coefficients, in particular $c_j=I_{j+1}(b)/I_1(b)$ for Wilson. Define
$$
 z(k)=\left(\prod_p (k_p+1)c_{k_p}\right)
       \int\prod_p \chi_{k_p}(U_p)\,dU .
$$
The support incidence matrix $D$ still has one column per face, irrespective of its multiplicity. A link with odd total multiplicity forces $z(k)=0$ by center symmetry. Also if one label at a link exceeds the sum of all the others there, its invariant tensor vanishes. This follows from the highest possible weight in the product of the other representations.

Suppose the total at every link is even. For $e\in I$ let $2m_e=\sum_{p\ni e} k_p$. Let $P_e(k)$ be the number of pairings of these labelled strands with no pair from the same face. For a partition into nonzero vectors of nonnegative integers $k=\sum_{\ell=1}^a k^{(\ell)}$, impose on every summand

* even total on each row of $D$,
* the largest-label condition at every link of $I$, so no label exceeds the sum of the others there.

Write $a_I(k)$ for the maximum possible number of summands. If there is no such decomposition the integral vanishes. Then
$$
 \boxed{\displaystyle
 |z(k)|\le 4^{a_I(k)}
  \prod_p\left[(k_p+1)c_{k_p}\frac{\binom{2k_p}{k_p}}{4^{k_p}}\right]
  \prod_{e\in I}\frac{2^{m_e}P_e(k)}{(m_e+1)!}.}                   \tag{3}
$$
This also applies conditionally with arbitrary fixed transports on the other links, provided that the selected links satisfy the even condition. In that case evenness on the rest already follows from sufficiency. A largest-label failure solely on a fixed, unintegrated link need not kill a conditional integral.

To prove (3), realize each face representation on parallel fundamental copies, inserting a symmetrizer between every two selected sides on that face. They commute with tensor powers of the fixed matrices. At a selected link apply the Haar pairing formula. If two copies from one face are paired, their antisymmetric contraction with a symmetric tensor is zero. In more detail, one can put symmetrizers on **both ends of each link occurrence** by idempotence before applying Haar. This allows all such terms to be discarded simultaneously, also for reversed sides since the same skew identification acts on every copy of that face.

Expand the remaining symmetrizers as independent uniform permutations. On a given face their product around the trace is uniform. Each of its cycles of length $r$ makes a polygon going $r$ times around that reduced face. If the number of these polygons is $F'$ and no other terms have been discarded, then for any pairing the number of connected surface components is at most $a_I(k)$. In fact the number of copies used by each component is even in total on every selected link. Its mod-two profile is therefore even on every link by sufficiency. Within a component all pairs still involve distinct faces, giving the second condition on the summands.

Euler bounds $2^V$ by $4^{a_I(k)}2^{E-F'}$ as before. For a uniform permutation $\sigma$ of $j$ objects
$$
 \mathbb E\, 2^{-\#\mathrm{cycles}(\sigma)}
 =\frac{(1/2)(3/2)\cdots(j-1/2)}{j!}
 =\frac{\binom{2j}{j}}{4^j}.
$$
This follows by inserting one object into an existing cycle or as a new cycle. Averaging independently over faces now proves (3). At all labels one it recovers the first proof, with the same component count.

The checker enumerates all permutations through degree 8. It independently compares the pairing recursion with direct enumeration for every partition of an even integer through 10 into at most six parts. Some resulting link factors are

| Incident labels | $1,1$ | $1,1,1,1$ | $2,2$ | $1,1,2$ | $2,2,2$ | $3,2,1$ |
|---|---:|---:|---:|---:|---:|---:|
| Factor | $1$ | $2$ | $4/3$ | $4/3$ | $8/3$ | $2$ |

## 4. Two bounds on the number of components

Let $O=\{p:k_p\text{ is odd}\}$. With $a(\varnothing)=0$,
$$
      a_I(k)\le\min\left\{\left\lfloor N/6\right\rfloor,\
                        a(O)+\sum_p\lfloor k_p/2\rfloor\right\}.  \tag{4}
$$

For the first bound a summand with nonzero parity profile contains at least six distinct faces. A root in a nonempty even set needs at least four distinct neighbors. Five faces alone would require every pair of faces to share a link since each has four sides and two distinct faces share at most one. The neighbors along opposite sides of the root cannot share a link, by the unit square geometry. A summand with zero profile has all positive entries at least two. It cannot be supported on only one or two faces. With one face there is an incident selected link, and with two faces their distinct incidence columns must be distinguished by a selected row. In either case the largest-label condition would fail. This proves the first bound.

For the second, pair the copies of each face arbitrarily, leaving one unpaired if its label is odd. Make a multigraph with one vertex per summand and an edge for each such pair, allowing loops. In each connected block the unpaired copies form an even subset of $O$ by summing the parity equations. The nonempty ones partition $O$. A block with at least one unpaired copy has at most one more vertex than edges by connectedness. In a block without any unpaired copy, each vertex has at least two incidences since each summand has at least two copies. There are then at least as many edges as vertices. Summing gives (4).

~~~sh
python3 -B scripts/wilson_surface_pivots.py
~~~

The exact checks concern local factors and the explicit finite sets. This argument does not sum (3) over arbitrary intersecting and repeated surfaces and does not establish a convergent four-dimensional cluster expansion at $b=1.020$.
