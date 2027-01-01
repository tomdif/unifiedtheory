# Removing the three winding bits on an ordinary Wilson cube

27 December 2026 (New York) · Finite Wilson proof for review · [Earlier slab exchange](WILSON_INCREMENT_DYNAMICS.md) · [Quotient test](WILSON_QUOTIENT_GAP.md) · [Short adjoint loops](WILSON_LOCAL_LOOP_FRAMES.md)

## 1. A bounded number of layers as the cutoff is removed

Take the periodic four-dimensional $SU(2)$ Wilson law on the even $s^4$ torus with Haar links and density proportional to $\exp(-b\sum_p s_p)$, $s_p=1-\operatorname{Tr}U_p/2$. Fix an integer $k\ge3$, $s\ge64k$. In the closed slab
$$
               C=\mathbb T_s^3\times[-8k,8k]
$$
include all links with both ends there, including spatial links in the boundary slices. Let $R$ consist of the **exact adjoints of just those links**, as $SO(3)$ matrices. Let $X$ be the spatial cut at zero modulo vertex gauge transformations and the three independent spatial center flips. Let $E$ be the whole raw exterior, i.e. the links outside the slab. For large enough $b$ there is an absolute constant such that
$$
      \boxed{\quad \mathbb E_R\|\mathcal L(X,E\mid R)
            -\mathcal L(X\mid R)\mathcal L(E\mid R)\|_{\rm TV}
                     \le C_1 s^3 k\,e^{-bk/2} .\quad}             \tag{1}
$$
The law of $R$ is the original law, without imposing an acceptance event. In particular for $b\ge c\log s$ the right side is $O_k(s^{-A})$ for any fixed $A>0$ on choosing $k\ge 2(A+3)/c$ once. No rejection of whole paths or sampling with any magnetic twist is required.

The quotient is essential here. For an arbitrary raw cut one would also have to preserve winding information as in [the finite-record proof](WILSON_INCREMENT_DYNAMICS.md). We use only the adjoint data and will give a [finite-precision form](WILSON_ROUNDED_LOOPS.md).

## 2. The disagreement set

Given $R$, draw two independent full configurations $U,V$ from the true conditional law. On each slab link write $U_e=(-1)^{\xi_e} V_e$ with $\xi_e\in\mathbb F_2$. Let $D$ consist of the slab faces with $(d\xi)_p=1$, i.e. the ones with opposite plaquette signs between the copies. Join faces sharing a link or belonging to a common elementary three-cube. Each component of $D$ is closed since the faces in any three-cube have even parity and belong to one component if present.

A connected set $F$ of $k$ disagreeing faces satisfies
$$
         \sum_{p\in F}[s_p(U)+s_p(V)]=2k .
$$
At least one of the two sums is at least $k$. For the original law and each prescribed face set of that size,
$$
     \Pr\left(\sum_{p\in F}s_p\ge k\right)
                     \le \exp[-bk+C k\log(2+b)].                  \tag{2}
$$
For completeness, multiply by $e^{b\sum_F s_p}$ and erase those prices. The [cell reflection proof](WILSON_INCREMENT_DYNAMICS.md#probability-of-failure) applies with this threshold: split each face price equally among the four incident four-cells, and use the site-plane Wilson chessboard bound on an even torus. At most $4k$ cells are altered. Their fully repeated integrals are at most one, and restricting every link to an identity cap of radius $(2+b)^{-1/2}$ bounds the ordinary integral below by $\exp(-C s^4\log(2+b))$. Each altered cell costs at most $\exp(C\log(2+b))$ in the ratio after the cell root. This proves (2).

Both full marginals are Wilson after averaging over $R$. A component of size at least $k$ contains a connected set of exactly $k$ faces. There are at most $6s^3(16k+1)$ roots and at most $C^k$ possible sets per root by a traversal of a spanning tree of the bounded-degree graph. A union bound proves that the chance of any such component is at most the right side of (1). The argument does not require that the copies remain independent after averaging.

## 3. A sign exchange without a reference lift

When all components are small, take the union $D_*$ of components meeting a spatial face of the central cut. Every such component lies in a nonwrapping rectangular box with a layer of padding, strictly interior in time. One can lift along a spanning tree, since adjacent face anchors differ by at most one in each coordinate. The box can have sides at most $2k+4$.

The indicator of each component has a one-cochain primitive in that box vanishing on its boundary. Indeed it is a closed relative two-cochain, and the relative cohomology of a four-ball modulo its boundary vanishes in degree two. Equivalently the quotient by the boundary is a four-sphere. Extend the primitive by zero. Fix a deterministic choice depending only on the component, and let $a$ be the mod-two sum of these primitives. Then $da$ is the indicator of $D_*$.

Multiply the links of **both** paths by $(-1)^a$. Their common adjoint record and the entire exterior are unchanged. On faces of $D_*$ the two plaquettes exchange, while on all other faces their values stay fixed. Thus the two-copy density is unchanged. At fixed adjoints the reference counting law on the lift signs is uniform. The map is an involution because $\xi$ and hence $D_*$ and $a$ are unchanged. This proves preservation of the conditional weight on the small-component event.

On the central cut $\xi+a$ is closed. Its three periods may be nonzero. Subtract a representative seam flip for each nonzero period. The remaining cochain is a vertex coboundary, as seen by integration along paths from a base point, using elementary squares and the three fundamental cycles. Thus the new first middle cut equals the original second cut in the **specified quotient**, and conversely. No sign information needs to accompany $R$.

Compare the two laws of $(X(U),E(U))$ and $(X(V),E(U))$ given $R$. The latter is the product of the conditional marginals. On the exchange event the two integrals of an event indicator agree by the involution, so the conditional TV distance is at most the conditional probability of failure. Integration proves (1).

## 4. Four separate kernels

On four disjoint slabs with a gap between each consecutive pair use $R_i,X_i$ and let $K_i$ be the true kernel of $X_i$ given its own $R_i$. Then
$$
  \left\|\mathcal L(R_1,\ldots,R_4,X_1,\ldots,X_4)
            -\mathcal L(R_1,\ldots,R_4)\prod_i K_i(R_i,dX_i)
                               \right\|_{\rm TV}
                               \le4 C_1 s^3 k e^{-bk/2}.           \tag{3}
$$
Indeed remove the last middle variable by (1) with the other records and middle variables included as functions of its exterior. Iterate on the remaining true marginal, composing with the kernels already removed. No independence of the $R_i$ is assumed.

For the lags in [the physical test](WILSON_QUOTIENT_GAP.md#1-statement), the slabs fit about the four observation times at all sufficiently fine cutoffs for fixed $k$. The estimate holds for the full supremum over independently center-invariant measurements. When $b\to\infty$ more slowly than $\log s$, one may take $k$ growing to make $s^3 k e^{-bk/2}\to0$, provided $k=o(s)$.
