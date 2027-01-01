# Transport through a three-dimensional family of paths

29 December 2026 · Proof for review · [Four-direction estimates](WILSON_CURVATURE_AVERAGES.md) · [Coulomb application](WILSON_COULOMB_FORCE_SQUARE.md) · [Prediction](WILSON_COMPACT_PLAQUETTE_PREDICTION.md)

## 1. An averaged path at each slot

Use the isotropic four-dimensional periodic $SU(2)$ Wilson measure with $B=\sqrt b$, $1\le R\le\sqrt B$ integral, even periods at least $C_* R\log(2b)$, and $b$ sufficiently large. A fixed enlargement of every patch below fits if $C_*$ is large enough. Fix a face orientation $(\mu,\nu)$ and use $\mu$ as the clock. Work first in a transverse slice. For a root $o$ and target $x$ at distance at most $C R$, we need a probability on paths from $o$ to $x$ in that slice with
$$
 \text{length}\le C'R,\qquad
     \max_e n_e\le3,\qquad
     \sum_e p_e^2\le C',\qquad p_e=\mathbb E_{\rm path} n_e,          \tag{1}
$$
where $n_e$ counts visits to an unoriented edge with both traversal directions combined. Here and below the path randomness is independent of the Wilson links.

Take $v$ uniformly on $\{0,\ldots,R\}^3$. Draw a path from $o$ to $o+v$ through the points $o+\lfloor jv/R\rfloor$ for $j=0,\ldots,R$, moving the three coordinates in fixed order at each step. Join $o+v$ to $x+v$ in coordinate order, then reverse the analogous path from $x$ to $x+v$. Each part is monotone and has no repeated edge. In the first part, at stage $j\ge1$ the probability of visiting a given edge is at most $C j^{-3}$, since $\lfloor jv/R\rfloor$ must be one of boundedly many triples and each coordinate atom has mass at most $C/j$. At distance $d$ from $o$ only stages $j\ge d-O(1)$ can contribute. Thus the load is at most $C(1+d)^{-2}$. The third part has the same bound about $x$. The middle path has load $O(R^{-2})$ per edge since each of its $O(R)$ positions specifies at most one translation. The square of each bound sums to a constant on the three-dimensional slice. This proves (1).

## 2. The change across one step

For a transverse link field $X$ let
$$
          A_x(X)=\mathbb E_{\rm path}\operatorname{Ad}(U_{o\to x}(X)).
$$
The matrix is an average of rotations, of norm at most one. In temporal gauge on one $\mu$ step, with consecutive transverse fields $X,Y$, for every fixed finite $p$,
$$
                 \|A_x(X)-A_x(Y)\|_{L^p}\le C_p/B .                 \tag{2}
$$
To see this apply [the polynomial strip inequality (1)–(2)](WILSON_LONG_STRIPS.md#1-the-strip-estimate) to each real entry. Each path gives a product and a conjugate product of quaternions, with inverses on the unit sphere extended by quaternion conjugation. The polynomial is invariant under internal vertex rotations even off the spheres. Only the two endpoints require exemption. A first ambient derivative at $e$ costs at most $2p_e$ in supremum norm by (1). At order $j\ge2$ a specified ordered derivative is a sum over choices of distinct factors. For a fixed path the sum of squared suprema over the ordered coordinate lists is at most $(C R)^j$. Indeed there are at most $(C R)^j$ factor and coordinate choices, each contributing norm at most one, and at most $6^j$ choices for a given coordinate list by the multiplicity bound. Absorb that factor in $C$. Minkowski gives the same bound after averaging. Hence the higher order contribution to the strip parameter is at most $(C\sqrt R/B)^j=O(B^{-1})$ uniformly over $j\ge2$. The first order parameter is $O(B^{-1})$ too. This proves (2). The cancellation in the first derivative used the square of the **mean load**.

## 3. Removing the logarithm for the averaged frame

At each layer take the same transverse root and transport the roots along the clock to a common base point. For a face $i$ let $T_i$ be the average rotation from its base to that point using this common clock prefix followed by the path of §1 in the initial slice. Put $F_i=B\operatorname{Im}U_i$ with base at the face. For any deterministic weights on the indicated orientation in a box of side $O(R)$,
$$
       |w_i|\le C R^{-4}\quad\Longrightarrow\quad
       \boxed{\displaystyle
         \left\|\sum_i w_i T_i F_i\right\|_{L^p}\le C_p R^{-2}}
                      \quad (1\le p<\infty).                       \tag{3}
$$
In temporal gauge the face vector before the transverse transport is $B\operatorname{Im}(Y_e X_e^{-1})$ for a slot $e$ with tail $x$. The reversed convention changes only the sign. First use $(A_x(X)+A_x(Y))/2$ on each vector. For **any** fixed choices of the paths, the [skew insertion estimate (7)](WILSON_CURVATURE_AVERAGES.md#4-adding-many-layers) bounds this symmetrized sum by
$$
         C_p\left(\sum_j
               (\|w_j\|_2+(\sqrt R/B)\|w_j\|_1)^2\right)^{1/2}
             \le C'_p(R^{-2}+B^{-1}),
$$
where $w_j$ is the weight list in layer $j$. There are $O(R)$ layers, each with $O(R^3)$ entries. The paths have the required length and bounded multiplicity in every word. Take the average of this estimate by Minkowski. Changing the symmetrized matrix back to $A_x(X)$ costs at most $C_p/B$ by (2), single-face moments and $\sum|w_i|=O(1)$. The norms used in this comparison are unchanged by the common gauges on the slots. Since $R^2\le B$, this proves (3).

The frame here is an average, so (3) does not itself remove the logarithm in [the bound for a single ordered tree](WILSON_CURVATURE_AVERAGES.md#1-a-bound-in-the-original-law). [Passing to a Coulomb representative](WILSON_COULOMB_FORCE_SQUARE.md) lets us use the average in a local integration by parts.
