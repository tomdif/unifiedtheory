# Exact transport of a positive metric along regular stationary histories

27 December 2026 · Proof for review · [Flat metrics](WILSON_SUCCESSIVE_TANGENT_METRICS.md) · [Whole-history series](WILSON_STATIONARY_WORDS.md) · [Global extension](WILSON_METRIC_EXTENSION.md)

## 1. Result

Consider the classical Wilson stack of [the stationary theorem](WILSON_ISOTROPIC_SADDLES.md#1-statement-and-scope), with the isotropic 79 paths, $\alpha=12$, $c=1/401$. For output $V$ at level $j+1$, let $Z_j(V)$ be the preceding level in its regular minimizing history, with the simultaneous tree convention. Denote its derivative by $A_j(V)$ in the link frames $U_e\exp(t a_e)$, including zero tree rows. With the flat adjustment from [the preceding proof](WILSON_SUCCESSIVE_TANGENT_METRICS.md), use
$$
          M_j(V)=A_j(V)+G_{Z_j(V)} T_j[V],\qquad
          (G_U\phi)_e=\phi(t_e)-\operatorname{Ad}_{U_e^{-1}}\phi(s_e).
$$
Thus pairing against the full gradient of a gauge-invariant reading at $Z_j(V)$ is unchanged by the adjustment. A fine vertex is assigned the frame of its upper cell in the section. Use the ordered path substitution of that proof, assigning each link to its terminal vertex. Write $\delta(V)=\max_p|1-V_p|$.

There are real symmetric, gauge-covariant tangent metrics $\mathsf B_j(U)$ with constants $r_*,C>0$ independent of $j$ and of the periods. On $\delta(U)\le r_*$ they have
$$
   \tfrac12 I\preceq\mathsf B_j(U)\preceq C I,\qquad
              \|\mathsf B_j(U)- B_j(U)\|\le C\delta(U)                \tag{1}
$$
where $B_j(U)$ is [the positive baseline (8)](WILSON_SUCCESSIVE_TANGENT_METRICS.md#4-the-two-local-factorizations). On $\delta(V)\le r_{**}$ for a smaller fixed $r_{**}>0$, one has the exact identity
$$
 \boxed{\displaystyle
 \tfrac14 M_j(V)^*\mathsf B_j(Z_j(V))M_j(V)+
        \eta D_V^*D_V+C_j[V]^* C_j[V]=\mathsf B_{j+1}(V),\qquad
                    \eta=1/80.}                                      \tag{2}
$$
The metrics are local uniformly in the depth, with the quantitative approximation and derivative bounds of §4. The adjoint star on real arrays means transpose. Complex continuations of expressions with this star use the bilinear transpose.

For example, let $V=U^s$ have sufficiently small maximum curvature and let $U^i$ be its minimizing history. Every intermediate output is in the domain of (2) by [curvature decay](WILSON_ISOTROPIC_MINIMUM.md#1-results). For $a_s$ any vector and $a_i=M_i(U^{i+1})a_{i+1}/2$,
$$
 \langle a_l,\mathsf B_l(U^l)a_l\rangle+
 \sum_{i=l}^{s-1}\left(\eta\|D_{U^{i+1}}a_{i+1}\|^2+
                          \|C_i[U^{i+1}]a_{i+1}\|^2\right)
                  =\langle a_s,\mathsf B_s(V)a_s\rangle .             \tag{3}
$$
There is **no depth bound** in this deterministic assertion. The unnormalized product therefore has norm at most $C2^{s-l}$. This statement concerns the stationary fields. A draw from the conditional distribution includes fluctuations even on a flat output.

## 2. The defect at a single step

Use $\widehat M_j=M_j/2$ and define
$$
 R_{j+1}(W)=\widehat M_j(W)^* B_j(Z_j(W))\widehat M_j(W)
         +\eta D_W^*D_W+C_j[W]^*C_j[W]-B_{j+1}(W).                   \tag{4}
$$
It vanishes at identity by the exact flat factorization. For real regular data it satisfies
$$
                    \|R_{j+1}(W)\|\le C\delta(W).                     \tag{5}
$$
The same bound holds on the complex neighborhoods used below with $\delta$ defined by maximum matrix norm of the plaquette differences from identity. We detail the locality argument, since a norm bound alone could hide a large nonlocal derivative.

On the cover, matrix elements in (4) can be written as sums of connected expressions in the links of $W$. They have absolute bounds with spare exponential in the total number of steps and spare radius for face insertions, uniformly summed over columns at each row and over rows at each column. Here a matrix element can equivalently be tested against one vector at either endpoint. An expression uses paths, products, conjugations, real and imaginary projections, and vector insertions at the indicated sites, with all factors joined by the paths. These operations are those of the [closed word algebra](WILSON_SYM27_CLASSICAL.md#2-algebra-of-closed-paths-with-insertions). Some details ensuring the uniform bounds follow.

* The one-step links $Z_j(W)$ have the [stationary word representation](WILSON_STATIONARY_WORDS.md#2-one-step-series-with-spare-radius). Their derivatives are obtained by a mark at one ordinary step or one of the four steps of a face, leaving a vector in the proper terminal frame. Multiplying by $Z_j^{-1}$ gives the derivative in that frame. A polynomial in the number of steps and insertions absorbs the mark count, using fixed reductions of weight and radius. The column sum has the same estimate by translation on the cover with just 16 lower offsets per cell.
* Each substituted convolution uses a path of length bounded by a constant times one plus its displacement, with a real scalar coefficient having a fixed exponential bound. In substituting $Z_j$ into $P_j[Z_j]$, use the open-link estimate of [the whole-history theorem (1)](WILSON_STATIONARY_WORDS.md#1-result) at small enough radii so a step costs at most $e^{\sigma+C r}$, including the corresponding inverse for reversed paths. The spare convolution exponent absorbs this cost. The finite products and sums in (4) preserve these bounds by concatenation or contraction at a shared vertex. Contractions through an intermediate adjoint basis are finite sums. Only a bounded number of these operations are needed at one step.

For clarity, to use flat vanishing, in each expression replace any face insertion by zero with cost bounded by a constant times $\delta(W)$ and the spare length and radius bounds. For terms left, compare the path factors with transports along fixed ordered paths from the row to every vertex used. In row frames one can equivalently compare each edge to the product of the inverse route to its start and the route to its end. A swap in sorting the paths costs a plaquette difference. A closed walk of length $m$ needs at most $C m^2$ swaps and cancellations. For complex fields with every link and inverse of norm at most $e^{\xi}$ the cost is at most $C(1+m)^2 e^{C\xi m}\delta(W)$ for comparing two paths of total length $m$.

To avoid a spurious quadratic length in that exponential, one may do the comparison directly on the complete ordinary paths between vector endpoints. In a quaternion word expand conjugation by reversal and projections by the sum or difference with the reversed word. Products involving contractions can be written as scalar traces of a product with the two test vectors, or products of such traces, using the scalar pairing and the intermediate basis completeness. For example contraction of two imaginary projections uses $\operatorname{Re}(ab)$ and $\operatorname{Re}(a)\operatorname{Re}(b)$ for the two words $a,b$. The number of joins between operators is bounded, and the projections within a word have absolute coefficient sum one. All ordinary loops and paths between the remaining test vectors have **total** length bounded by a constant times the original length. Reduce loops to identity and paths to the ordered transport between the two endpoints, choosing the reverse for the return. The same argument applies if both vectors are at the same site. The polynomial and $e^{C\xi m}$ losses are absorbed by the exponential for sufficiently small fixed $\xi$. The constant contributions give exactly the flat entry with common endpoint transport, hence sum to zero. This proves (5) by the row and column bounds. Use the cover before periodization, keeping all endpoint images separate.

## 3. Recursion and uniform bounds

For a level $s$ output use its regular history $U^s=V$. Put
$$
   P_{i:s}=\widehat M_i(U^{i+1})\cdots\widehat M_{s-1}(V),
                  \qquad P_{s:s}=I .
$$
This symbol is separate from the single-level precision factor $P_j$ used in $B_j$. Define
$$
       E_s(V)=\sum_{i=1}^s P_{i:s}^* R_i(U^i) P_{i:s},\qquad
            \mathsf B_s=B_s+E_s,\qquad E_0=0 .                        \tag{6}
$$
These expressions are gauge covariant, since the stationary maps respect rotations extended constantly to the corresponding cells, so that intermediate frame changes cancel. Every shorter prefix of the history is the minimizing prefix at its output. Thus splitting off $i=s$ gives
$$
             E_s=R_s+\widehat M_{s-1}^*E_{s-1}(U^{s-1})\widehat M_{s-1}.
$$
This is (2) wherever both definitions use their regular histories.

For real $V$ the summands of (6) are bounded using just the baseline forms. Equations (4)–(5) give
$$
       \widehat M_j(W)^* B_j(Z_j(W))\widehat M_j(W)
                            \preceq(1+C\delta(W))B_{j+1}(W).
$$
By the whole-history estimate, $\delta(U^i)\le C4^{-(s-i)}\delta(V)$. Consequently $\|P_{i:s}\|\le C$ by multiplying and using the bounds on $B_j$. Apply (5) again in (6). The geometric sum gives $\|E_s\|\le C\delta(V)$. Choose $r_*$ small enough for (1), then choose $r_{**}$ so all the necessary lower data are in that domain. We may always work inside smaller open charts.

## 4. Local approximation with constants independent of the depth

The following stronger facts justify extending (6) to unrestricted data. On the cover, use row and column labels at level $s$. All estimates hold on any sufficiently small fixed regular neighborhood of the real data with a uniformly small complex displacement of each link.

1. Each entry of $E_s$ is bounded by $C e^{-\rho d(x,y)}$.
2. If two fields agree throughout a box of radius $R$ about a row $x$, corresponding entries differ by at most $C e^{-\rho R}$, for columns within half that radius. For the comparison one may also take two periodic extensions with different periods, always using individual cover entries.
3. Both assertions hold for every fixed number of link derivatives with constants depending on that number, when the displacements on the common box are matched in the second assertion. For a derivative with specified links the entry bound is exponential in the joint diameter including those links.

We give details of two bounds used together. First, perturb all final links by complex exponentials of norm at most $\xi$ in the Lie algebra around real regular data with $\delta(V)\le\xi$. Use the [marked bounds and complex continuation (7)](WILSON_STATIONARY_WORDS.md#5-complex-evaluations-and-marks). Each intermediate link and inverse has norm at most $e^{C\xi}$, is within $C\xi$ of the corresponding real link, and the complex curvature at level $i$ is at most $C\xi 4^{-(s-i)}$. These bounds allow (5) throughout. The change of each single $\widehat M_j$ from the matching real value has operator norm at most $C\xi$ by the single-step marked bounds with a sum over derivative locations. For the complex product use the **real baseline metrics** at the corresponding unperturbed fields. The induced norm of each factor between them is at most $1+C\xi$ by the real estimate and uniform equivalence. Hence, with $h=s-i$,
$$
 \|P_{i:s}^* R_i(U^i) P_{i:s}\|
                    \le C\xi\,4^{-h}(1+C\xi)^{2h}
                    \le C\xi\, 2^{-h} .                             \tag{7}
$$
The bilinear transpose has the same spectral norm also over the complex field. The value of $\xi$ can be fixed after the single-step constants. The proof works on an infinite cover for periodic coefficients by first testing finitely supported vectors in larger repetitions and using absolute summability at fixed $s$. More explicitly the periodic operators in (4)–(6) are periodizations of the individual cover entries. At fixed $s$ these entries are summable by the bound below, and inner products of finitely supported vectors extended to larger tori tend to their cover inner products. This gives the same operator bounds on the cover.

Second, an entry of the $h$-th summand in (6) admits a sum of expressions in the last field, with absolute cost at most $C_2^{h+1}$ including a weight $e^{\rho_0 m}$ for their reach $m$ from the row. This includes summation over the column. To check the claim, take the single-step expressions of §2 for each factor evaluated on the corresponding intermediate field. Substitute the **whole-history** link and face representations into each such expression directly. Each lower ordinary step costs at most $e^{\sigma+C r}$ and each face insertion at most $Cr$, with $\sigma,r$ common and chosen sufficiently small for every factor. This uses the upper words for the entire remaining prefix, avoiding successive reductions of the exponent at every step. When a one-step derivative is present first mark in the one-step variables, then substitute the links in its coefficients. The vector labels stay at the assigned cells.

For an explicit reach bound, each intermediate endpoint projects to its level-$s$ ancestor by iterated floor. Projecting endpoints of a path of length $l$ increases their separation to at most $l+4$ in the final coordinates. The substituted paths have their prescribed projected endpoints. All visited final links lie within the sum of the substituted lengths plus twice the number of remaining insertions and $C(h+1)$ of the row, by connectivity through shared indices. Retain a fixed fraction of the spare one-step path weight as well for projected endpoints, and a fraction of the final word weights for the substituted paths. This gives the reach factor after evaluation. The sum over intermediate indices costs at most a fixed constant per matrix factor using absolute row or column sums at its own scale, including for transposes. No conversion of the total fine volume into an additional factor per step is used. This proves the claimed exponential-in-$h$ cost and applies also to matchings on different repetitions.

It follows that each entry of this summand, or its difference when the fields agree on a radius-$R$ box, is bounded by
$$
               C\min\{\xi\,2^{-h},\ C_2^{h+1}e^{-\rho_0 t}\},         \tag{8}
$$
using respectively $t=d(x,y)$ or $t=R$ up to fixed additive constants. For a difference all expressions of smaller reach agree. Use a small positive power $\theta$ of the second bound and power $1-\theta$ of the first, with $2^{-(1-\theta)}C_2^\theta<1$. Summing over $h$ gives both assertions with a bound $C\xi^{1-\theta}e^{-\rho t}$. The constants can be fixed uniformly as $\xi$ decreases.

For derivatives one can either mark in the second estimate or apply Cauchy on the common complex neighborhood. In the bound with specified derivative sites, expressions missing a marked location contribute zero, so $t$ in the second estimate can be taken as the maximum distance of the column and all marks from the row. Use Cauchy on the first estimate with a fixed smaller displacement radius. This proves the third assertion. All comparisons at a given cross-section use the same choice of the cover word series before periodization. In particular the proof needs no path between the two regular fields which keeps the entire torus regular.

The sum (6) would give an exact identity by algebra alone even if its norm grew without bound. Estimates (5), (7) and (8) are the steps ensuring a uniformly positive metric with uniform spatial localization.
