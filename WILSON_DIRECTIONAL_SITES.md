# Marking locally parallel directions on a Wilson seam

24 December 2026 AST · Proof for review · [Trace test](WILSON_FLAT_PATHS.md) · [Typical lowest eigenvalue](WILSON_SEAM_EDGE.md) · [Island estimate](WILSON_ISLAND_SURFACE.md) · [Exact checks](scripts/wilson_directional_sites.py)

## 1. Result

Use the two consecutive time slices, positive Wilson weight and coupling bounds $B,G$ in [the flat path estimate](WILSON_FLAT_PATHS.md). The seam transport along an oriented edge is $O_{xy}q=U_{0,xy}q U_{1,xy}^{-1}$. For a spatial face $p$ incident to $x$ let $H_{x,p}$ be the product around it based at $x$, acting on $\mathbb R^4$. Inverting the circuit does not affect the following test. Set
$$
 M_x=\sum_{p\ni x}(I-H_{x,p})^\top(I-H_{x,p}),\qquad
                 r_x=\lambda_{\min}(M_x).
$$
There are twelve terms. Mark $x$ if $r_x\le\epsilon$, and let $\Omega$ be the unmarked sites. This tests whether **one and the same direction** nearly returns under all twelve circuits. For example identical spatial fields on the two sheets have $r_x=0$ everywhere even if the individual plaquette traces vanish. This configuration defeats a test based only on those traces.

**Theorem for review.** In either row below the connected components $\mathcal C(x)$ of marked sites have exponential size tails, uniformly on the periodic boxes:
$$
       \Pr(|\mathcal C(x)|\ge m)\le C e^{-c m}.
$$
Take the size to be zero at an unmarked site. Moreover pointwise on the complement,
$$
            (6I-T)_\Omega\succeq(\epsilon/64) I,                 \tag{1}
$$
where $T$ is the covariant adjacency and the subscript is a principal submatrix (zero extension). In particular on an even torus $\|T_\Omega\|\le 6-\epsilon/64$ by the bipartite sign change.

| $B$ | $G$ | $\epsilon$ | Lower bound in (1) | Exponential parameter $t$ |
|---:|---:|---:|---:|---:|
| $2.30$ | $0.94$ | $0.21$ | $0.00328125$ | 18 |
| $2.30$ | $2.30$ | $0.17$ | $0.00265625$ | 22 |

**Scope.** The gap in (1) is for a quadratic operator on a subset. The [Wave 50 nonlinear criterion](mass_gap_swarm_20261221/route_d_rg_bridge/WAVE50_FRUSTRATED_SEAM_AND_COUPLED_ECOVER.md) at $g=0.94$ asks for a lower bound greater than $6-\sqrt{12}/0.94>2.31$. The present estimate does not reach that threshold. Its role is to separate a region with a deterministic spectral floor and a collection with a controlled size distribution, simultaneously for the true finite-coupling measure.

For (1), telescope $f(x)-H_{x,p}f(x)$ around the circuit. The squared norm is bounded by four times the sum of the four squared bond differences, since all transports are isometries. Each edge belongs to four squares, each with four possible base vertices. Sum over $x,p$ and extend by zero off $\Omega$. This proves
$$
        \sum_x r_x |f(x)|^2\le 64\langle f,(6I-T)f\rangle .
$$

## 2. Paying for the unknown direction

Let $D_{x,p}(q)=|(I-H_{x,p})q|^2$ for a unit quaternion $q$. If $r_x\le\epsilon$, then for $t>0$
$$
   \int e^{-t\sum_{p\ni x}D_{x,p}(q)}d\sigma(q)
       \ \ge\ e^{-t\epsilon} Z_t,\qquad
   Z_t=\frac2\pi\int_0^\pi\sin^2\theta\,e^{-32t\sin^2\theta}d\theta . \tag{2}
$$
Indeed let $q_0$ be a minimizing unit vector, and $c_0,c_1$ the scalar parts of the two plaquette products. The single summand in $\operatorname{tr}M_x$ equals $8-8c_0c_1$. Since
$$
     D_{x,p}(q_0)=|P_0 q_0-q_0 P_1|^2
                     \ge(c_0-c_1)^2\ge-4c_0 c_1,
$$
we have $\operatorname{tr}M_x\le96+2r_x$. At fixed angle $\theta$ from $q_0$, the mean of $q^\top M_x q$ around the latitude is
$$
     r_x\cos^2\theta +(\operatorname{tr}M_x-r_x)\sin^2\theta/3
                       \le r_x+32\sin^2\theta .
$$
Jensen and the angular density prove (2). A convenient lower bound is
$$
              Z_t\ge z_t=
   \frac{1-3/(64t)}{\sqrt{22/7}\,(32t)^{3/2}}.                    \tag{3}
$$
Use $x=\sin\theta$ on the first half, double it, and lower bound $x^2/\sqrt{1-x^2}$ on $[0,1]$ by $x^2(1-x^2)$. Extending the latter to infinity with the Gaussian only subtracts a tail. Evaluate the two Gaussian moments and use $\pi<22/7$.

## 3. A conditional return estimate with both pivot links moving

For any fixed axis and any family of faces parallel to it, use the order by increasing upper coordinate of [the ordered face argument](WILSON_FLAT_PATHS.md#3-an-ordered-test-for-faces-parallel-to-an-axis). The two upper transverse links of the current face, one per sheet, have not been read by any preceding face. For this calculation condition on all other links.

For a fixed corner $x$ and a fixed quaternion $q$, $D_{x,p}(q)$ can be written $|1-UV|^2$, each factor an isometric change of one pivot link by fixed left and right multiplication and possibly inversion. The pivots share just the temporal plaquette across the seam. Thus their log density is
$$
          h\cdot U + h'\cdot V + a\, U^\top R V,
            \qquad |h|,|h'|\le5B,\quad |a|\le G,\quad R\in O(4).
$$
Write $W=UV$. Along a unit-speed geodesic $W(t')=e^{t'Z}W$ carry each point in the fiber to
$$
         U(t')=e^{t'Z/2}U,\qquad V(t')=U^{-1} e^{t'Z/2} U V .
$$
The product is $W(t')$, the Haar fiber measure is preserved, and both component paths are geodesics of speed $1/2$. The second derivative of the field part is bounded below by $-5B/2$. For the shared term the two acceleration terms cost at most $|a|/2$ together and the mixed velocity term at most $|a|/2$. By the radial argument of [the spherical comparison](WILSON_FLAT_PATHS.md#2-a-spherical-estimate-for-a-product-of-fresh-links), the angle of $W$ from one is stochastically at least the angle with density proportional to
$$
                      \sin^2\theta\, e^{-s\theta^2/2},\qquad s=5B/2+G .
$$
This holds separately for every choice of $x,q$.

Suppose $j$ of the sites under test belong to this face. For their specified directions, Hölder with $j$ equal factors bounds the conditional mean of
$$
                   \exp\left[-(3t/2)\sum_x D_{x,p}(q_x)\right]
$$
by the single-site bound at exponent $3jt/2$. Thus it is at most
$$
                 L_j=\frac{1}{1-1/s}
                            \left(\frac{s}{s+3jt}\right)^{3/2}.   \tag{4}
$$
For the numerator replace $e^{-s\theta^2/2}$ by $e^{-s(1-\cos\theta)}$. With $y=1-\cos\theta$ integrate $\sqrt{2y-y^2}\,e^{-(s+3jt)y}$, bounded above by the full integral with $\sqrt{2y}$ on the positive half-line. For the denominator use $\sin^2\theta\ge\theta^2-\theta^4/3$ up to $\pi$, and extend the polynomial lower bound to infinity where it is negative. (For $\theta\le\sqrt3$ square $\sin\theta\ge\theta-\theta^3/6$.) The two Gaussian integrals give (4). The constants here have $s>1$.

## 4. Paths and blocks

Fix $m$ sites of an induced path in a liftable box. A face can have $j=1,2,3$ of their corners, with counts $n_j$. In particular
$$
             n_1+2n_2+3n_3=12m,\qquad n_3\le m .
$$
Each three-site face requires a turn at a different interior vertex of the path. For fixed $q_x$, split the exponential with coefficient $t$ in (2) into a product over the three coordinate axes, including each face in its two parallel axes with coefficient $t/2$. Hölder with exponent three leaves ordered products of the type in §3. For each axis remove faces from last to first, conditioning on all links except its two current pivots. Equations (2)–(4), integrated over the $q_x$, now give
$$
   \Pr(\text{all marked})\le
    (e^{t\epsilon}/z_t)^m
                   ( L_1^{n_1} L_2^{n_2} L_3^{n_3})^{2/3}
                 \le (e^{t\epsilon} L_2^3 L_3^{2/3}/z_t)^m .       \tag{5}
$$
The last step uses $L_1^2\le L_2,\ L_2^{3/2}\le L_3$ and the two counting bounds. Exactly the same estimates multiply for paths in separated boxes, by using a common coordinate system and ordering each group independently.

The number of induced paths of $m$ sites starting at a specified root is at most $C (106/25)^m$. Indeed give weight one to a straight step, $81/100$ to a turn. After a straight step the sum of child weights is at most $1+4(81/100)$ and after a turn at most $1+3(81/100)$, because closing a square is forbidden. Both are at most $106/25$ times the incoming weight, counting the first step as straight. The exact upper bounds on
$$
               \frac{106}{25}\frac{e^{t\epsilon}L_2^3L_3^{2/3}}{z_t}
$$
are $0.917$ and $0.985$ in table order. The [rational replay](scripts/wilson_directional_sites.py) checks sixth powers, upper bounding the exponential by terms through degree 39 plus twice the next term. The [record](data/wilson_directional_sites.json) also covers the geometric constants of the surface and low-eigenvalue estimates. The [separated-block proof](WILSON_FLAT_PATHS.md#6-from-path-length-to-component-volume) therefore gives the asserted uniform tail in the **number** of sites.

This argument also gives a less sharp estimate for arbitrary sets of $m$ sites in liftable boxes. Allow $j=4$ and use $L_j\le L_4^{j/4}$, verified for these parameters in the same replay. The probability is at most $(e^{t\epsilon} L_4^2/z_t)^m$, useful only when the base is less than one. For decreasing $\epsilon$ at fixed finite $B$ and $s>1$, taking $t=1/\epsilon$ gives a base $O_s(\epsilon^{3/2})$ by (3)–(4) (the four inequalities on $L_j$ hold for all sufficiently large $t$). This explains the extra logarithm in a rare-region estimate. The [direct count of low modes](WILSON_SEAM_EDGE.md) works for all fixed finite $B$ without any directional threshold.


[The Lean file](UnifiedTheory/Audit/WilsonFlatPaths.lean) and [axiom check](scripts/CheckWilsonFlatPaths.lean) cover 24 finite estimates shared by the four notes on paths, island boundaries, low modes and directional marks. The probability, geometry and spectral arguments remain analytic.
