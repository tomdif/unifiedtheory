# Flatness seen from the resampling energy of a critical Wilson reading

28 December 2026 · Analytic proof for review · [Moment identities](WILSON_CRITICAL_LINK_MOMENTS.md) · [Two-link law](WILSON_TILTED_PAIR_LIMIT.md) · [Color consequence](WILSON_CRITICAL_LINK_COLOR.md)

## 1. A Wilson-specific conclusion on large tori

Use the full periodic four-dimensional $SU(2)$ Wilson law with density proportional to $\exp(\beta\sum_p\operatorname{Re}U_p)$ in unit quaternions. Write $S_p=1-\operatorname{Re}U_p$, $P_i$ for conditional integration of one link and $Q_i=1-P_i$. Assume $\beta,R\to\infty$, periods greater than $4R+8$, and the [critical hypotheses (1)](WILSON_CRITICAL_LINK_MOMENTS.md#1-hypotheses-and-conclusion). Thus $a_i=Q_i h$, $E=\sum\|a_i\|^2>0$. Let $n$ be the number of sites. Impose
$$
                    |h|\le1,\qquad \log(16n/E)=O(\beta).             \tag{1}
$$
For each fixed $m$ we obtain
$$
 \boxed{\displaystyle
     \frac1E\sum_i\mathbb E\!\left[|a_i|^2
                \sum_{p:\ \operatorname{dist}(p,i)\le m}S_p\right]\to0.} \tag{2}
$$
Any fixed convention for distance of faces to links is equivalent here. Thus choosing a link and a field jointly with probability $|a_i|^2\,d\mu/E$ gives flatness in every fixed neighborhood in probability. This probability may differ considerably from the ordinary Wilson law. No uniform bound on the largest plaquette in the box and no polynomial relative moment hypothesis on $a_i$ is used.

In particular (1) allows $R=ad$, $\log d=O(\beta)$, fixed physical period at a time and $\liminf R^2 E>0$. It also allows further diagonal limits if the total logarithm in (1) remains controlled. The critical ratios are additional hypotheses. This theorem does not show that such readings exist, or that the system has a gap.

## 2. Removing a conditional average in a local test

For cofacial ordered pairs $i,j$ and real functions $F_{ij}$ of the links, bounded and uniformly Lipschitz in link $i$ alone, we claim
$$
            \sum_{i,j\sim i}|\mathbb E F_{ij}a_i P_i a_j|=o(E).      \tag{3}
$$
The Lipschitz bound here is fixed through the limit. Let $r_i=\beta|\Sigma_i|$, where $\Sigma_i$ is the sum of the six unit staples in the convention that the conditional exponent is $\beta U_i\cdot\Sigma_i$ in $\mathbb R^4$. By $P_i a_i=0$ and Cauchy–Schwarz it suffices to show
$$
       \sum_{i,j\sim i}\mathbb E[(P_i a_j)^2\operatorname{Var}_i F_{ij}]
                                                                    =o(E).
$$
For $r_i>L$, the conditional variance is $O(1/L)$ since the tilted sphere concentrates at its pole. This follows, for example, by integrating $1-t$ in density $e^{rt}\sqrt{1-t^2}\,dt$ or by the [tilted-spin bound](WILSON_LINK_RESOLVENT_COMPARISON.md#2-sharp-tilted-spin-estimate). It remains to prove for each fixed $L$ that
$$
        \sum_{i,j\sim i}\mathbb E[1_{r_i\le L}(P_i a_j)^2]=o(E).     \tag{4}
$$
One cannot assume the individual conditional tilt is large in a measure reweighted by the reading.

For each pair take a third link $k$ parallel to $i$, shifted transversely by a unit vector on an axis outside the plaquette of $i,j$. Then $k$ shares a plaquette with $i$ and is noncofacial and nonconsecutive with $j$. The choices have bounded multiplicities. Use the event
$$
        G=\{|\operatorname{proj}_{U_k^\perp}\Sigma_k|\le\delta\}
$$
for fixed small $\delta>0$. Under conditional sampling at $k$, $P_k 1_{G^c}=o_\delta(1)$ uniformly in its exterior as $\beta\to\infty$. Indeed if $|\Sigma_k|\le\delta$ the assertion is exact. Otherwise the tilt is at least $\beta\delta$ and failure requires the sine of the angle from the pole to exceed $\delta/6$. Consequently
$$
 \sum_{i,j\sim i}\mathbb E[1_{G^c}a_j^2]
 \le 2\sum_{i,j\sim i}\|Q_k a_j\|^2+
                         2o_\delta(1)\sum_{i,j\sim i}\|a_j\|^2=o(E)
$$
by [the separated difference estimate (2)](WILSON_CRITICAL_LINK_MOMENTS.md#1-hypotheses-and-conclusion).

Now integrate at $i$, keeping $k$ fixed. Exactly one term of $\Sigma_k$ involves $U_i$, through an orthogonal map of $\mathbb R^4$ since quaternion inversion and unit multiplication are orthogonal. Hence on $r_i\le L$,
$$
 P_i 1_G\le e^{2L}\omega(\delta),\qquad
 \omega(\delta)=\sup_{v\in\mathbb R^3}
       \mathbb P\{|\operatorname{proj}_{\mathbb R^3}U-v|\le\delta\}
                       \longrightarrow0
$$
for $U$ Haar on $S^3$. The projected law has no atoms and compact support, which gives the uniform limit by compactness of centers. Split $P_i a_j$ over $G$ and $G^c$. The sum in (4) is bounded by $36 e^{2L}\omega(\delta) E+o_\delta(E)$ by conditional Cauchy–Schwarz and the preceding display. First let the mesh refine, then $\delta\downarrow0$, then $L\to\infty$ for (3). This argument permits $F_{ij}$ to depend on both links of the pair.

## 3. A spatial identity for the weighted law

For any uniformly bounded scalar list $f_i$ uniformly Lipschitz in $U_i$, the first two row identities of [the moment estimate](WILSON_CRITICAL_LINK_MOMENTS.md#1-hypotheses-and-conclusion), tested against $f_i a_i$, now give
$$
 \sum_i\mathbb E f_i\left(a_i^2+
             \sum_{j\sim i}|d_{ij}|^2 a_i a_j\right)=o(E).          \tag{5}
$$
Indeed remove each $P_i a_j$ by (3) and average the full and opposite-only rows. The squared distances are $1$ for opposite and $1/2$ for perpendicular neighbors. Likewise for a vector list $v_i$ of the same regularity, the moment row gives
$$
 \sum_{i,j\sim i}\mathbb E [(v_j-v_i)\cdot d_{ij}]a_i a_j=o(E) .     \tag{6}
$$
Here and below the expectation acts on the whole product. This follows by swapping $i,j$ in half the sum, since $d_{ji}=-d_{ij}$. The tests can have large bounds depending on a fixed auxiliary radius, since the mesh limit will come first.

Fix an orientation of plaquettes and let $S_y$ be the price of that plaquette based at $y$. For $L>4$ let $\chi_L(r)$ equal one up to radius $2$, zero beyond $2L$ and decrease linearly in $\log r$ between the two. Use shortest displacements and set
$$
 f_i=\sum_y\chi_L(|x_i-y|)S_y,\qquad
 v_i=\sum_y (x_i-y)\chi_L(|x_i-y|)S_y .
$$
These are admissible for each fixed $L$. For $j\sim i$,
$$
      |v_j-v_i-d_{ij} f_i|
          \le\frac{C}{\log L}\sum_{|x_i-y|\le 2L+2}S_y .
$$
Indeed the error per summand is bounded by $|x_j-y|$ times the cutoff difference times $S_y$. The derivative of the varying part is at most $1/(r\log L)$ and the displacement is at most one. Relevant periodic images are unique for sufficiently large periods. By (5)–(6) and $2|a_i a_j|\le a_i^2+a_j^2$,
$$
   0\le \frac1E\sum_i\mathbb E f_i a_i^2
       \le \frac{C'}{\log L}\frac1E
            \sum_i\mathbb E a_i^2\sum_{|x_i-y|\le 2L+4}S_y+o_L(1).  \tag{7}
$$
In particular the vector field has removed the part with a constant spatial derivative. The remaining loss has the small factor $1/\log L$.

## 4. Why the right side vanishes

Take a uniformly random positive link independent of the ordinary Wilson field as base law. Its change of density to the energy-weighted law is $4n a_i^2/E\le16n/E$. Thus relative entropy is at most $\log(16n/E)$. The [simultaneous Wilson bound](WILSON_FACE_LAPLACE_ORDER.md#1-bound) at weight $1/4$ on the indicated plaquettes gives a log moment at most $C(1+L)^4$ for $(\beta/4)\sum_{|x_i-y|\le 2L+4}S_y$, uniformly in the root. By Jensen applied after the change of density,
$$
   \frac1E\sum_i\mathbb E a_i^2\sum_{|x_i-y|\le 2L+4}S_y
       \le \frac4\beta\big(\log(16n/E)+C(1+L)^4\big).
$$
The mesh upper limit is bounded independently of $L$ by (1). In (7) take that limit and then $L\to\infty$. The cutoff tends uniformly to one on each fixed neighborhood. Sum over the six orientations to obtain (2).

The entropy estimate by itself would only give bounded total price and would permit a fixed large face at the root. The local first moment and the third-link argument are what exclude that concentration. Equation (2) gives no estimate at the finer normalization $\beta S_p$ and no uniform control of all plaquettes on a physical patch.
