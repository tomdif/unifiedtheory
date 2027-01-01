# Marked squares with part of a polygon held fixed

25 December 2026 (New York) · Proof for review · [Verifier](scripts/wilson_marked_faces.py) · [Record](data/wilson_marked_faces.json) · [Algebra](UnifiedTheory/Audit/WilsonMarkedFaces.lean)

For the **same complement** $B_8$ as in [the orbit test](WILSON_LOOP_ORBITS.md), I obtain
$$
 \boxed{B_8(|k|<200)\le .04476\quad\Longrightarrow\quad
   U(4;6^3)<.01030\quad\Longrightarrow\quad g_{\rm lattice}\ge .0102.}
$$
Here $B_8$ is in raw $A=H^2/Z_2$ units. The allowance was $.017411$. The hypothesis remains **open**. The last step concerns the specified lattice coefficient on all rectangular spatial periods at least six. This is separate from a physical lower bound on a continuum trajectory.

## 1. Scope and order of integration

The six-cube is at Wilson $SU(2)$ coefficient $b=1.020$. Use the notation of [the twelve orbits](WILSON_LOOP_ORBITS.md), including $a=2u,\ w=u^4,\ t=2u^5,\ c=1+4u^6$. The marked trace for a skew polygon in [Route A, Hunt 1G §1.2](mass_gap_swarm_20261221/route_a_pressure/MECHANISM_HUNT1G_219_LIFT_AND_2LINK_BLOCKS.md) needs care. Conditioning on all its original links, then taking the absolute value of the marked contraction, allows the **original** $\chi_\gamma^2$ by Cauchy. The small bound of [link dilation §6](WILSON_LINK_DILATION.md#6-retaining-the-angular-information-for-a-simple-polygon) instead estimates the square **after** integrating the active links. Its arguments are field directions and it includes radial factors. In general $\chi_\gamma(X)^2$ under the original law has no such estimate. For example on Haar a simple fundamental polygon has second moment one. A mark can also share a spatial interaction with the polygon even with no common link. I do not use the claimed $.002228$.

Here is a repair. For a marked face $f$ disjoint from the polygon links choose a subset $A$ of its sides. Let $H$ be the polygon links sharing **no spatial face** with any side of $A$. Only the links of $H$ will be smoothed. Count the faces with $j$ sides of $H$ by $n_j$, and their double contacts per link by $d(e)$ as in the dilation. For a polygon of length $n$ put $l=n-|H|$. After dividing by $\lambda$, a valid price per mark is
$$
 \frac{1.080704}{.967086}\frac{w}{c^2}
 M^{(4-|A|)/2} J^{|A|/4}\,
 u^l g^{n_3}\left(\prod_{e\in H}a_{d(e)}
                     +3\prod_{e\in H}b_{d(e)}\right).                 \tag{1}
$$
Here $M=(2-a)v(I)$. The dilation row is arbitrary, $J$ uses exactly the increased-coupling estimate of [§4.2 of the orbit proof](WILSON_LOOP_ORBITS.md#42-deleting-the-square), with $S=B_3$ when $n_3>0$ and $B_2$ otherwise. These polygons have no face of type four.

To prove (1) delete both copies of $f$ and use the $T/c$ normalization there. Conditional on all other links the matched pairs on $A$ have no dependence on the links of $H$ and are mutually independent. This uses the deletion, the definition of $H$ and the exclusion of extra factors touching any polygon link. Integrate the marked insertion on $A$, retaining the **signed** result, which depends on no link of $H$. In the dilation of $H$, each inactive link remains a fixed unitary in the ordered character. After integrating the active spatial links take the absolute value of the marked factor and use the square inequality on the two smoothed polygon factors. Restoring $A$ to the measure is harmless since its integrated factor is independent of $A$.

The angular average still has scalar part one and a single degree-two trace. In that trace only the active matrices require averaging, with the same bounds in either orientation. Every other matrix has norm one. Thus the price of an inactive link is just its original $u$. In the enlarged law no coefficient directly incident to $A$ has changed. The Hölder estimate for the exterior multiplier in the orbit proof applies, proving (1). There is no locality assumption on the partition function.

For each of 12 representative polygons and each allowed face minimize over the 11 subsets of size at least two and the eight rows. The resulting upper bounds for the marked traces are $.002379$ for the skew polygon orbit and $.005960$ for the full twelve-orbit family. The selection is made at the level of the individual summands, before bounding their sum.

## 2. The two-face diagonal from Parseval

Use the $B_r^\pm,\Phi_r$ of [the magnetic hexagon estimate](WILSON_MAGNETIC_HEXAGONS.md#2-splitting-the-dressed-residual). As in [Route A's diagonal calculation](mass_gap_swarm_20261221/route_a_pressure/MECHANISM_HUNT1G_219_LIFT_AND_2LINK_BLOCKS.md), in $\mathbb E_\nu\Phi_r^2(B_r^\pm)^2$ remove the two linear factors on each face touching the polygon, then delete the two faces $p,q$. The normalized prefactors cost at most one by §3 of the magnetic estimate. In particular all the three remaining staples of any outer link have coefficient precisely $b$. The following argument avoids computing the individual tensor harmonics.

Write $U=(x,\vec x)$ for a unit quaternion and put
$$
 d(U)=(x-u,\vec x),\qquad A(U)=2v(U)d(U)d(U)^T .
$$
For either sign the numerator on the two deleted faces is the Frobenius product of $A(U)$ with $S A(V) S$, $S=\operatorname{diag}(1,\pm1,\pm1,\pm1)$ with a common choice of sign. Write $A_0$ for the Haar mean, diagonal of form $(a_0,a_1,a_1,a_1)$, and set
$$
 I=\|A_0\|^2,\quad J=\|\Pi_1 A\|_2^2,\quad
 K=\|A\|_2^2-I-J,\quad V=\|\langle A-A_0,A_0\rangle\|_2^2 .
$$
The spatial integrals here are one-quaternion Haar integrals. The fundamental subspace has orthonormal basis twice the four coordinates. Thus for the normalized one-face Wilson expectation $E_b$,
$$
\begin{aligned}
 a_0&=2E_b(x-u)^2,& a_1&=\tfrac23 E_b(1-x^2),\\
 P&=2E_b[x(x-u)^2],& Q&=\tfrac23 E_b[x(1-x^2)],\\
 J&=4[P^2+3Q^2+6(Q-u a_1)^2],&
 \|A\|_2^2&=4\int v^2(1+u^2-2ux)^2.
\end{aligned}
$$
The last line uses the six symmetric off-diagonal positions meeting coordinate zero. For $V$ integrate $[2v(a_0(x-u)^2+a_1(1-x^2))]^2$ and subtract $I^2$. Multiplication of the fundamental characters to powers at most four computes all these integrals. We obtain $I<.885002,\ J<.110305,\ K<2.778907,\ V<.055024$.

Select $k$ outer links on one face, condition on all others, and denote by $m_i$ their conditional fundamental mean lengths. Their fields have length $\le3b$. For $j\ge1$ the degree-$j$ coefficient of the product law, in operator norm, is at most $\prod m_i$ times $(c_j(3b)/c_1(3b))^k$. This uses the increasing adjacent Bessel ratios, or the scalar comparison in [the earlier magnetic proof](WILSON_MAGNETIC_HEXAGONS.md#4-the-magnetic-matrix-for-j_0). Inversion and fixed transports preserve the norm. By Parseval the conditional density has $L^2$ norm on degree one at most $2\prod m_i$ and on degrees two and up at most $h_k\prod m_i$ where
$$
 h_k^2=\sum_{j\ge2}(j+1)^2(c_j(3b)/c_1(3b))^{2k},\quad
 h_2<.571436,\quad h_3<.245112 .
$$
Indeed the squared Hilbert–Schmidt norm of a matrix is at most its dimension times the squared operator norm. Sum through eleven and bound $I_{13}(r)$ by $(r/2)^{13}e^{r^2/56}/13!$ for $r=3b$. Successive Bessel ratios are at most $r/28$ from there, by the series.

Expand the product about $A_0$. For either linear term integrate all three outer links of its own face. They are independent at fixed exterior, even on the bent shape, since only the opposite face's links remain fixed. The expected absolute size **after conditioning** is at most
$$
        \sqrt{V(4+h_3^2)}\,D^{3/4},\qquad D=.0486 .
$$
Here and below the fourth moment bound $\mathbb E m_i^4\le D$ is the single-link bound of the magnetic proof, valid with further deletions and fewer linear factors. In the bilinear term choose all three on both faces in the planar case. In the bent case choose the middle link on each and one side on each, on opposite ends of the hinge. No retained face meets two chosen links. The conditional mean of $A-A_0$ has Frobenius norm at most $(2\sqrt J+h_k\sqrt K)\prod m_i$ by orthogonality and Cauchy–Schwarz. Use Hölder on four links and the maximum on the rest. Consequently the full diagonal is at most
$$
 I+2\sqrt{V(4+h_3^2)}D^{3/4}
    +(2\sqrt J+h_k\sqrt K)^2 D\,c_1(3b)^{2k-4}.
$$
This gives $1.001307$ for planar and $1.109897$ for bent, rounded up. Repeat [the magnetic rows](WILSON_MAGNETIC_HEXAGONS.md#4-the-magnetic-matrix-for-j_0) with the larger diagonal. An untouched insertion there also has norm $\le(1-u)v(I)(1+2t)$ since $(1+u^2-uX)e^{bX}$ is increasing up to $X=2$. The resulting unweighted matrix is bounded by
$$
 \begin{pmatrix}5.025339&20.462109\\10.231055&57.667348\end{pmatrix}.
$$

## 3. Two-face marks by conditional integration

I reproduce the method of [Route C, Hunt 3K §1.3](mass_gap_swarm_20261221/route_c_crossover/MECHANISM_HUNT3K_BEAT_219_DILATION221_AND_HK0928.md) with an independent enumeration, a slightly more conservative locality check on the bent pairs and direct summation in normalized units. Delete $p,q,f$ in (5) of [the hexagon proof](WILSON_MAGNETIC_HEXAGONS.md#5-paying-for-nonempty-rotated-subsets), with the same cost $T/c^3$. The mark $f$ may meet the common hinge but no outer link. Choose any subset $A$ of its sides excluding the hinge. Retain in the two outer paths all matched link pairs not cofacial with $A$. When both members of a spatial corner between the paths are retained use the [Gaussian corner split](WILSON_BENT_PATHS.md#2-separating-the-two-corners-exactly). If only one is retained its corner is just one of three ordinary staples.

The retained pairs and the chosen sides are independent given the exterior and the splitting variables. Bound the two-path integral by the product $\mathcal Q$ of the Hilbert–Schmidt norms of the two conditional path matrices, each including both layers. This is a **nonnegative function**, not a bound by their signed means. Restore all integrated variables in the probability, keeping the splitting Gaussians with their conditional shifts. If a path has $j$ ordinary retained links and $k$ retained links in split corners, its norm has $L^2$ bound
$$
 C(j,k)=\sum_{s,t\ge1}L_s L_t
       [(s+1)^{3-j-k}(t+1)^{3-j-k} M_{st}^{j} E_{st}^{k}]^{1/6}.
$$
These are the multipliers and sixth moments for [the dressed calculation](WILSON_BENT_PATHS.md#5-higher-representations-and-the-path-contraction). Unretained links in the matrix product are unitary, accounting for the dimensions. Use Schatten Hölder on the three factors and ordinary Hölder with the same exponents, and sum by the triangle inequality. The moments are in the full probability after the three deletions. The extra deletion touches none of the six outer links, and the recursion for their three-staple fields permits deletions elsewhere. For $j=k=0$ replace the formula by $2(1-u)^2v(I)^2$, by the same monotonicity as in §2. In particular $C(3,0)<.088256$ and $C(1,2)<.195089$. The first value uses the ordinary middle-link bound for all three links. No corner is present in that case.

Thus $\mathbb E\mathcal Q\le C(j_1,k_1) C(j_2,k_2)$ by Cauchy–Schwarz. To estimate the marked factor under the probability reweighted by $\mathcal Q$, take Hölder with exponent four for each $e\in A$ as in (1). A zero mean of $\mathcal Q$ gives a zero contribution directly. Its possible dependencies, including those of the Gaussian shifts, are contained in

* the spatial links of $p,q$ and every spatial face incident to a retained path link, on both layers,
* the temporal links at the endpoints of the retained path links.

Write these forbidden sets as $N,V$. A conditional link group avoiding them has exactly the old conditional law. Formally one may integrate the Gaussian shifts out in the nonnegative weight before this argument. This also explains why we restore the original variables after deriving the conditional bound. Averaging under the original law without the weight could give an invalid estimate.

For $e\in A$, the function $W_e$ from the orbit proof has expectation under this weighted law bounded by the following tiers.

| Tier | Conditions | Upper bound |
|---|---|---:|
| 0 | Always | .123319 |
| 1 | The nine links of the three surviving spatial detours avoid $N$ | .058388 |
| 2 | Tier 1 and some endpoint $x$ of $e$ outside $V$ | .054240 |
| 3 | Tier 2 with the further exclusions below | .042080 |

For tier 3 require, for $e$ and each detour link, that its full cofacial spatial neighborhood avoid $N$ and its endpoints avoid $V$. Also the six spatial links at $x$ avoid $N$ and its six neighboring vertices avoid $V$.

Here are the details of the depth check, using [the staple recursion](WILSON_SQUARE_PRODUCTS.md#b-the-recursion). Tier 0 is the exterior supremum from the hexagon proof. At tier 1 the pairs and singles used in $s_*,t_*,z_*$ in (11) can all be taken in the detours. Use the uniform pair estimates (10) at squared length and dot product $(4+x_*)^2$ and the single estimates at $5b+4e_*$ with $e_*=.0144$, $x_*=4e_*/b$. In the six different-offset terms of $z_*$ condition only on two spatial pairs, using $R$ in place of $\sqrt{PH}$. At tier 2 orient the link from $x$ and use its initial temporal transport as a third group as in [the signed term](WILSON_WINDING_MOMENTS.md#4-moments-for-a-spatial-link-across-time). Use $H=c_1(6b)^2$.
 
At tier 3 the additional groups needed for an update of the spatial means all lie on detour links, on cofacial neighbors, or on temporal links at their endpoints. This includes the complementary pair, the spatial detours of either member and the time detour with a copy of that spatial link. The additional groups needed to improve $H$ lie on the six incident spatial links and the time transports at the six neighbors. Thus a second conditioning is valid. For the outer temporal pair bound use (2) of the signed proof at field lengths $4+x_*,5$ with error $L_4$. Use **previous** pair estimates for every input to the update, even the three single-link moments. In every tier use the perturbation $\delta$ in the fourth root from the orbit proof. The passage to fourth roots after averaging is Minkowski on the fourth moments. The function *tower* implements these formulas.

For each of the 628 planar or 630 bent marks take the least of the products
$$
 C(j_1,k_1)C(j_2,k_2) M^{(4-|A|)/2}\prod_{e\in A} W_{\mathrm{tier}(e)}^{1/4}.
$$
The sums times $w/c^2$ are bounded by $.002561911$ and $.008105696$ respectively. The [record](data/wilson_marked_faces.json) lists every winning pattern and multiplicity. The total trace instead uses $C(3,0)^2$ and $C(1,2)^2$, respectively, with no mark.

## 4. Combined test

Retain exactly the orbit-test features. In [the quadratic estimate for the shared link](WILSON_EIGENVALUE_BUDGET.md#3-a-shared-edge-costs-very-little-extra) use
$$
 (\sigma_4,\epsilon_4)=(.785,.011),\qquad
 (\sigma_8,\epsilon_8)=(1.72,.012).
$$
The reduced quadratic forms have first entries above $.5383,.2864$ and determinants above $.00210,.000359$, respectively. Multiply column $k$ of the matrix in §2 by $u^6(1+1/\sigma_k+\epsilon_k)/.97796^2$. The larger eigenvalue is below $.022504$. In the trace estimates of §3 multiply each shape by
$$
 \frac{1296(k/4)u^6\,1.080704}{c^2\, .967086}
    (1+1/\sigma_k+\epsilon_k).
$$
The resulting bounds in the notation of [the orbital comparison](WILSON_LOOP_ORBITS.md#5-the-cubic-bound) are

| Family | Empty reading divided by $z$ | Total trace | Nonempty trace |
|---|---:|---:|---:|
| Two-face residual $J$ | .022504 | .043084 | .009815 |
| Other short polygons $K$ | .03215 | .04667 | .005960 |

The square comparison uses $\omega=(1,.55,.415,.345,.026,.035,\ldots)$, constant from the sixth entry. Take
$$
       p=.010622,\quad q=.000507,\quad r=.024420,\quad m=.16270 .
$$
In increasing order of slope take $J_0$, square degrees 1 and 2, $K_0$, then degrees 3 through 5. Use slope $.24$ beyond this, up to $.31858$. The inequality for all 648 slopes and the two cubic comparisons for all vertices are checked with outward rounding. With $B_8(|k|<200)\le.04476$, the usual [flux bound](WILSON_EIGENVALUE_BUDGET.md#6-a-cubic-inequality-and-the-flux-split) applies since $2(.004532)/3+.000454+.05/1.67219<m$. The assumed failure would then give
$$
\begin{aligned}
 .01030\le {}&p\cdot .191773+q\cdot .043084+(m-q)\cdot .009815\\
   &+r\cdot .04667+(m-r)\cdot .005960\\
   &+m\left(.00146+\frac{.04476+.000876}{1.67219}\right)
     +.004532^2/3 < .01030 .
\end{aligned}
$$
Here $.000876$ is the unchanged [high-degree tail](WILSON_OCCUPIED_TAIL.md). The constants for the single replacements at a vertex and simple higher representations in $.00146$ do not depend on the new weights.

~~~sh
python3 -B scripts/wilson_marked_faces.py
~~~

The verifier uses the interval records of the preceding proofs. The 160-bit and 256-bit replays agree. The Lean file checks the listed finite algebra, the marked sum, the rounded matrix, vertices and final comparison. The integration and interval estimates and the enumeration are separate from Lean. The remaining problem includes products with several nonsquare loops, additional invariant directions at repeated vertices, and higher degrees on more general graphs.

