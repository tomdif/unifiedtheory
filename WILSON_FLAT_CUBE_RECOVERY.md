# Recovering two flat cube connections from their link sums

29 December 2026 (New York) · Proof for review · [Exchange coordinates](WILSON_EXCHANGE_DIRECTIONS.md) · [Probability argument](WILSON_EXCHANGE_OVERLAP.md) · [Exact minor](scripts/wilson_exchange_direction_checks.py) · [Record](data/wilson_exchange_direction_checks.json)

## 1. One-dimensional kernel at generic flat data

On the twelve positive links of the elementary three-cube take two unit quaternion connections $X,Y$. Extend to reverse links by conjugation. Put $S=(X+Y)/2$ and $D=(X-Y)/2$ on links. For a face in cyclic order $a,b,c,d$ use the real-linear map
$$
 L_{ac}(S)D
   =D_{ab} S_{bc}+S_{ab}D_{bc}
                      -D_{ad}S_{dc}-S_{ad}D_{dc}.                   \tag{1}
$$
Use also the same formula with $(a,b,c,d)$ cyclically shifted one place, obtaining the other diagonal. Stacking the six faces gives a $48$ by $48$ real matrix $L(S)$. The unknowns are all four real coordinates at each positive link. Conjugation is applied on a reversed edge also to unknowns off the unit sphere.

By expanding,
$$
 L_{ac}(S)D=\tfrac12(X_{ab}X_{bc}-X_{ad}X_{dc})
                         -\tfrac12(Y_{ab}Y_{bc}-Y_{ad}Y_{dc}).
$$
The two terms vanish for two flat connections. Use independent Haar gauges on the vertices of each flat connection. Then almost surely
$$
                 \operatorname{rank} L(S)=47,\qquad
                     \ker L(S)=\mathbb R D .                       \tag{2}
$$
In particular the sums determine the unordered pair on the whole cube. Indeed the separate norms $|D_e|^2=1-|S_e|^2$ are known. No independent choice of the sign at each link is left.

For proof of (2), simultaneous vertex gauges act by orthogonal maps on the domain and range of (1). A flat assignment is a pure gauge, as the cube with faces attached is simply connected. Set $X=1$, leaving $Y_{ab}=\bar g_a g_b$ with independent Haar $g_a$. Almost surely every $D_e$ is nonzero. It remains to exhibit a nonzero order-47 minor, since a nonzero real analytic function on the connected product of spheres has null zero set.

Use the following rows for $3g_a$ at vertices in lexicographic order on $\{0,1\}^3$, last coordinate fastest,
$$
 \begin{pmatrix}
 0&-1&2&2\\-2&1&0&-2\\-2&-2&0&1\\2&0&1&2\\
 0&2&-1&-2\\1&-2&0&2\\1&0&2&2\\-3&0&0&0
 \end{pmatrix}.
$$
Order positive edges by base vertex then increasing axis, and faces by base vertex then increasing pair $i<j$. For a face start at the base, take steps $+i,+j,-i,-j$ and use the two diagonals in the order in §1. Use the quaternion components in scalar, $\mathbf i,\mathbf j,\mathbf k$ order. In $18 L(S)$ delete the last row and first column. The verifier computes the determinant
$$
             -3433953882000262070865870890297063953661952
                     \equiv 76\pmod {101}.
$$
It also carries out separate elimination modulo 101. This witness only involves the diagonal equations, without adding the orthogonality equations $\langle S_e,D_e\rangle=0$.

## 2. Stability without a global choice of frame

Order singular values decreasingly. Fix $0<\eta<1$. On a cube suppose
$$
            s_{47}(L(S))\ge\eta,\qquad \min_e|D_e|\ge\eta .
$$
Let $(\widetilde X,\widetilde Y)$ be any other pair with the same sums and define $\widetilde D$ similarly. Suppose all plaquette products in all four connections differ from the unit quaternion by at most $\delta\le\eta^2/100$. The norm of the difference of the products along two length-two paths is exactly the chord distance of the corresponding plaquette from one. Thus $\|L(S)D\|,\|L(S)\widetilde D\|\le\sqrt{12}\,\delta$. Their distances to a common least singular line are at most $\sqrt{12}\delta/\eta<\eta/16$. Both vectors have the same norm. Choose a sign $\varepsilon$ aligning the two projections on the line. Two equal-length vectors within distance $h$ of a line and with aligned projections are at distance at most $4h$, by moving each to the point of that length on the chosen ray. Hence
$$
     \|D-\varepsilon\widetilde D\|<\eta/4,\qquad
     \varepsilon\,\langle D_e,\widetilde D_e\rangle/|D_e|^2>19/20
                          \quad\text{on all twelve links}.         \tag{3}
$$
The second assertion follows by the equal-length squared distance formula on the link. On neighboring cubes the signs agree because an edge of their common face occurs in both tests.

## 3. Uniformly small failure probability after random gauge rotation

Given any $\xi>0$ one can choose $\eta>0$ sufficiently small and then $\delta>0$ sufficiently small, $\delta\le\eta^2/100$, so the following is uniform in the pair of input connections on one cube. If the two inputs have all plaquette errors at most $\delta$, after independent Haar vertex gauge rotations the probability of $s_{47}<\eta$ or $\min_e |D_e|<\eta$ is at most $\xi$.

Indeed at exact flatness the common distribution is that of §1, so choose $\eta$ with failure probability below $\xi/2$ at threshold $2\eta$. By compactness, sufficiently small plaquette errors put each configuration arbitrarily close to the compact flat set. Independent gauge rotations preserve the uniform distances between compared inputs. Singular values and the twelve edge lengths are uniformly continuous, proving the assertion. On any collection of vertex-disjoint cubes these rotations can be made independently. This argument does not yield a practical numerical value for the bare coupling needed in the probability estimate.

