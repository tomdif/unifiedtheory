# Angular witnesses and induced paths of Wilson plaquettes

26 December 2026 · Proof for review · [All-orientation estimate](WILSON_MIXED_FACE_PRODUCTS.md) · [Exact verifier with witnesses](scripts/wilson_angular_face_tails.py) · [Results](data/wilson_angular_face_tails.json)

## 1. Sufficient couplings

Use ordinary isotropic four-dimensional $SU(2)$ Wilson theory in the normalization of the first link. Call a face occupied if its angle is at least $\delta$. The following entries are **sufficient lower endpoints** for $b$, including equality. They are not estimates of a critical coupling.

| $\delta$ | Edge, no infinite component | Edge, summable animals | Vertex, no infinite component | Vertex, summable animals |
|---|---:|---:|---:|---:|
| $\pi/2$ | **4.39** | **5.60** | **5.91** | **7.08** |
| $\pi/3$ | 9.65 | 12.07 | 12.70 | 15.00 |
| $\pi/4$ | 17.00 | 21.03 | 22.10 | 26.10 |

For the path columns we get an exponential bound on the probability of reaching graph distance $l$ from a fixed plaquette through occupied faces. The animal columns give exponential decay in $m$ of the sum of joint probabilities over all distinct connected sets of $m$ faces containing the specified face. Bounds are uniform on rectangular periodic tori of periods at least three and pass to their infinite-volume limits. There is no hypothesis on any renormalization step. The question of slow modes of the gauge field remains.

For each cell of the table the proof gives the following estimate for arbitrary distinct prescribed faces $D$ in any orientations:
$$
             \Pr(\theta_p\ge\delta,\ p\in D)\le R^{-|D|},
       \qquad R=12.72,\ 33.62,\ 43.57,\ 119.65                       \tag{1}
$$
respectively in the four columns. At $b=8$, $\delta=\pi/2$, an additional certificate gives $R=264$.

## 2. Verifying a single polynomial

Take an endpoint $b_0$ and $c\ge\cos\delta$, specifically $0,1/2,707107/10^6$ for the three rows. The last is rounded **up**, as checked by squaring. With $U_j$ the Chebyshev polynomials of the second kind, the integer vector in the verifier gives
$$
     f(x)=10^{-14}\sum_{j=0}^n m_j U_j(x).
$$
We verify
$$
 \begin{aligned}
     f(x)&\ge0 &&(c\le x\le1),\\
     f(x)\sum_{k=0}^{24}\frac{[b_0(c-x)]^k}{k!}&\ge1 &&(-1\le x\le c),\\
     R e^{b_0c}10^{-14}|m_j|&<
     \sum_{k=0}^{60}\frac{(j+1)(b_0/2)^{j+2k}}{k!(j+k+1)!}
                         &&(0\le j\le n).                            \tag{2}
 \end{aligned}
$$
In the second inequality the truncated polynomial lies between 1 and $\exp(b_0(c-x))$. Hence $v(x)=e^{b_0 c} f(x)$ is a nonnegative majorant of $w_{b_0}(x){\bf1}_{x\le c}$. The final sum is a lower bound on the coefficient of $\chi_j=U_j$ in $w_{b_0}$, equal to $2(j+1) I_{j+1}(b_0)/b_0$ before truncation. Dividing both coefficients by the dimension gives exactly the multiplier test in [the mixed estimate (2)](WILSON_MIXED_FACE_PRODUCTS.md#2-removing-faces-through-one-family-of-cuts).

There is no scan in $b$. For $b\ge b_0$ use the majorant $v(x) w_{b-b_0}(x)$. Its absolute character coefficients are bounded termwise by $1/R$ times those of $w_b$, since $w_{b-b_0}$ has nonnegative character coefficients and character products decompose with nonnegative multiplicities. This argument also handles $b=b_0$ with multiplier one in the trivial representation. Thus (1) follows from the product estimate.

For reproducibility the search used floating point linear optimization on a grid, followed by rounding and a small increase of the constant coefficient. That search can be discarded. The verifier starts directly from the integer witnesses. For a polynomial rescaled from $[a,b]$ to $[0,1]$ with monomial coefficients $z_k$, the degree-$n$ Bernstein coefficient of index $i$ is
$$
            \sum_{k=0}^i z_k \binom{i}{k}\big/\binom{n}{k}.
$$
Clear positive denominators and bisect by de Casteljau until every coefficient in each leaf is nonnegative. This proves the continuum of inequalities on both intervals, including the endpoints. To upper bound $\exp(x)$ in the third line of (2), $x=b_0c\ge0$, the verifier uses terms through 125 plus term 125 times $x/(126-x)$. All calculations in the verifier use integers or exact rational numbers.

## 3. Induced path histories

Represent the center of a plaquette by twice its coordinates, exactly two odd entries. For edge adjacency its four relevant objects are the edge midpoints, obtained by adding $\pm1$ in one odd coordinate. For vertex adjacency use the four vertices, adding independent signs to both odd coordinates. Two plaquettes are adjacent when they have a common such object. Generate neighbors of a face by reversing this rule at each incident object, omitting the face itself and deduplicating.

Keep the last $h$ faces on a path. Require each new face to be adjacent to the last and to have **no incident object in common with any earlier retained face**. This also forbids returning to any of those faces. It relaxes the induced condition by forgetting older faces. To compress the list of states, quotient by lattice translations, signed permutations and nothing else. For each coordinate column subtract its last entry and choose the lexicographically lesser of the resulting column and its negative. Sort the columns separately by parity of their old last entry, put the two even columns first and restore 1 in the two odd columns. The subtracted translations after restoration are even in the doubled coordinates, so this uses graph symmetries. Every state ends at $(0,0,1,1)$. The canonical forms coincide for two histories in the same orbit. The multiplicity of a transition counts actual choices of the next face from one representative.

Starting with the single face, generate all canonical histories of length $h$ and let $A$ be the resulting nonnegative transition matrix under extension and truncation. For $x=A^{16}{\bf1}$ the verifier checks $x>0$ and $10^6 A x\le H x$ entrywise, with the following values.

| Adjacency | $h$ | Rooted histories before symmetry | States | $H/10^6$ |
|---|---:|---:|---:|---:|
| edge | 5 | 44,020 | 888 | 12.700045 |
| vertex | 4 | 138,560 | 2,550 | 43.410379 |

Thus the total number of continuations by $l$ steps is at most $C(H/10^6)^l$. A shortest occupied path is induced. On a torus lift the path starting at the chosen lift of its root, making a deterministic choice of shared incident object at each step if needed. Any adjacency between nonconsecutive lifted faces would project to an adjacency on the torus between distinct nonconsecutive faces. The lift is injective on paths since it projects back to the original list. We can therefore use the infinite graph counts even for paths with winding. Applying (1) proves the path columns since $H/10^6<R$.

## 4. Connected sets with branches

A breadth-first tree of a rooted animal, with fixed order to break ties, gives induced paths from its root to every vertex. Regard that tree as a subtree of the tree of all histories allowed by the preceding test. The distinct possible next faces are distinct child slots even when their suffixes are symmetry equivalent. There is an injection from animals to these subtrees. In fact choose fixed isometries to the canonical forms at each prefix so the choices decode to actual lattice faces. Their union recovers the animal. For periodic boxes lift using the unique parent on each path and then project to decode. We can overcount by allowing overlaps between decoded branches.

For these columns it suffices to use smaller memories. For a state $i$ of length $h$ let $y_i$ include a factor $1/r$ for its root. A sufficient supersolution for summability at weight $1/r$ per face is
$$
            y_i\ \ge\ \frac1r\prod_j (1+y_j)^{A_{ij}} .             \tag{3}
$$
The empty child is the term 1. Induction from the empty list bounds every finite-depth sum by $y$, and monotone convergence gives the infinite sum. The first $h-1$ levels leading to these states have bounded finite branching, so the same summability holds starting at the single root.

| Adjacency | $h$ | States | $r$ | $R$ |
|---|---:|---:|---:|---:|
| edge | 4 | 88 | 33.55 | 33.62 |
| vertex | 3 | 80 | 119.50 | 119.65 |

Starting at zero one may iterate the right side of (3) rounding **up** to multiples of $10^{-9}$. The verifier finds a fixed vector of the rounded map and separately checks (3) by integer products. Since $r<R$, the sum for sets of $m$ faces with the actual bound in (1) is at most $C(r/R)^m$. This proves the animal columns.

Run the verifier without arguments to check the saved numerical data or with the write option to regenerate them. The analytic transfer inequality and the path and tree encodings are mathematical steps outside those integer checks.
