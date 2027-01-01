# Six-link polygons in pairs, with shared vertices allowed

25 December 2026 (New York) · Proof for review · [Verifier](scripts/wilson_six_pairs.py) · [Record](data/wilson_six_pairs.json) · [Algebra](UnifiedTheory/Audit/WilsonSixPairs.lean)

## 1. Result and correction

At Wilson $SU(2)$ coefficient $b=1.020$ on $6^3$ there are **11,313,594** unordered pairs of edge-disjoint simple length-six polygons. [Route A MH1G](mass_gap_swarm_20261221/route_a_pressure/MECHANISM_HUNT1G_219_LIFT_AND_2LINK_BLOCKS.md) has the correct count. The $7,647,642$ in [Wave 126 §3](mass_gap_swarm_20261221/route_e_redteam/AUDIT_WAVE126_RIGOROUS_221_CLOSURE_AND_NGAMMA.md) counts only the planar, bent and winding rows. The discrepancy is **3,665,952** pairs involving skew polygons. Even before enumerating, each of the 648 links belongs to 45 of the 4860 polygons by symmetry. Thus $\binom{4860}2-648\binom{45}2=11,165,850$ is a lower bound. The magnetic estimates below do not need the higher-degree cutoff of that audit.

For a pair with $h$ common vertices count all $2^h$ invariant directions on its twelve-edge union, then their products with compatible fundamental squares. Before selecting directions or projecting, the sum of trace bounds for all these lists, allowing duplicates, is below $.015538$ in units of $\lambda$. We can charge substantially less in the [marked test](WILSON_MARKED_FACES.md) by keeping the empty coordinate for pairs with no cofacial contact.

Here is the convention for the resulting complement $B_{66}$. Retain all previously selected electric directions. At any new degree vector given by a six-link pair and a product of fundamental squares with all links disjoint, select one such decomposition. Take the full space on the pair multiplied by that square product. These directions are Haar orthonormal since their link sets are disjoint and each square has norm one. On a previously used degree vector also allow this selection if its subspace contains the old selections, retaining the old basis and adding an orthogonal basis for the difference. Charge the full new subspace in this case. All estimates are upper bounds on positive operators, so excess charges are safe. In particular at total degree twelve **all** directions on every union of two such polygons can be included. At higher degrees no claim of spanning the full space at a multiply represented support is needed.

In raw $A=H^2/Z_2$ units for the remaining **uncentered** diagonal trace we obtain
$$
 \boxed{B_{66}(|k|<200)\le .02820\quad\Longrightarrow\quad
       U(4;6^3)<.01030\quad\Longrightarrow\quad g_{\rm lattice}\ge .0102.}
$$
The hypothesis remains open. As before the last implication on all rectangular spatial periods at least six uses [the period comparison](WILSON_WINDING_MOMENTS.md#7-six-cube-propagation-and-an-endpoint-detail).

## 2. Enumeration and the full invariant trace

A rooted length-six simple cycle either lifts closed or winds straight. Use [the orbit enumeration](WILSON_LOOP_ORBITS.md#2-geometry) for the former and add the straight winding orbit. Representatives in signed axis notation are $(1,1,2,-1,-1,-2)$, $(1,2,-1,3,-2,-3)$, $(1,2,3,-1,-2,-3)$ and six copies of 1. Write P, B, S, W for these families of size 1296, 2592, 864, 108. Fix a representative in the first orbit, range over every cycle of the second orbit, discard shared edges and multiply by the first orbit size, dividing by two within one orbit. The counts are of pairs, not distinct supports.

| Pair | $h=0$ | $h=1$ | $h=2$ |
|---|---:|---:|---:|
| PP | 758160 | 37584 | 8424 |
| PB | 3032640 | 155520 | 20736 |
| PS | 1005696 | 62208 | 0 |
| PW | 125712 | 7776 | 1296 |
| BB | 3036528 | 168480 | 24624 |
| BS | 2016576 | 124416 | 10368 |
| BW | 251424 | 10368 | 2592 |
| SS | 335232 | 20736 | 2592 |
| SW | 82944 | 5184 | 0 |
| WW | 5130 | 648 | 0 |

There are no larger intersections. At degree one on every occupied edge the squared feature sum of [the vertex pairing estimate](WILSON_ALTERNATING_LINKS.md#4-passing-from-the-two-slices-to-walks) is an **equality** before putting a bound on the characters. Indeed each edge symmetrizer is the identity, the normalized Haar projection at a vertex of valence $2m$ is the sum of the pairing outer products divided by $(m+1)!$, and each link contributes its dimension two. There are three pairings at every valence-four vertex, whose invariant space has dimension two by $2\otimes2=1\oplus3$ in dimension notation. At the remaining vertices of the graph there is just one pairing. Consequently
$$
 \sum_\alpha \Psi_\alpha(U)^2
   =(2/3)^h\sum_\pi\prod_{L\in\pi}\chi_1(U_L)^2.               \tag{1}
$$
A circuit $L$ may revisit vertices. It cannot repeat an edge, and distinct circuits of the pairing have no common edge.

Use [the dilation](WILSON_LINK_DILATION.md) on the union $F$ of the two polygons with all compatible extra factors. As in that proof first integrate the active links, then bound the product of the two smoothed feature vectors by the average of their squared norms. Apply (1) at the field directions. Expand every $\chi_1^2$ into $1+\chi_2$. Since each edge occurs once, the conditional temporal Gaussian averages apply separately. In each term bound the surviving degree-two traces by three, apply the spatial Cauchy–Schwarz product estimate and sum. Put
$$
 A(L;F)=\prod_{e\in L} a_{d_F(e)}+3\prod_{e\in L} b_{d_F(e)} .
$$
Each degree and each contact count uses the **whole union**. Including all square products, a trace bound for one pair in normalized units is
$$
 \frac{1.080704}{.967086} (2/3)^h g^{n_3} h_4^{n_4}
          \sum_\pi\prod_{L\in\pi} A(L;F),                         \tag{2}
$$
where $h_4$ is the four-link price of the dilation row. The count $h$ in (1) is unrelated. A single row is used for all pairings of this pair. Minimize over the eight verified rows. The factor preceding $(2/3)^h$ uses the [dressed normalization](WILSON_DRESSED_UNITS.md) once.

Call two polygons separated if no face touches both. For edge-disjoint polygons this implies that they have no common vertex, since four distinct incident links always give a perpendicular pair using one from each polygon. Let $\mathcal P$ consist of the **9,450,648 separated pairs formed from P, B and S**. The trace upper bounds from (2) give the following allowances.

* $\mathcal P$ has trace below $.012044$. This bound also accommodates the separated neutral WW pairs, which are charged together with $\mathcal P$ in this trace calculation only.
* The remaining neutral pairs with a cofacial contact cost below $.003352$, including all shared vertices.
* The sum for nontrivial flux is below $.000144$. This includes two straight windings in different directions.

In the operator calculation leave **all** WW pairs outside $\mathcal P$. The second allowance includes adding back the entire $h=0$ WW bound, below $.000000167$, with room to spare. Thus no winding pair relies on the operator improvement, even when its flux vanishes.

## 3. The marked trace for separated pairs

Rotate the eligible square products as in [the orbit test](WILSON_LOOP_ORBITS.md), enlarging to all subsets avoiding the two polygon boundaries. Write $Y_0,Y_+$ for the resulting empty and nonempty positive sums, with the usual scale and projection. For $Y_+$ mark one of the rotated squares as in [the partial integration proof §1](WILSON_MARKED_FACES.md#1-scope-and-order-of-integration). Given a polygon $R$ and face $f$, put $H=H_f(R)$ equal to the links of $R$ that are cofacial with **no** side of $f$. If $f$ shares a link with $R$ set $D_f(R)=0$. Otherwise put
$
 D_f(R)=u^{6-|H|}g^{n_3(H)}
   \left(\prod_{e\in H} a_{d_H(e)}+3\prod_{e\in H} b_{d_H(e)}\right).
$
Apply the cited estimate using all four sides of $f$. The angular part factors into $D_f(R)D_f(S)$ for a separated pair $R,S$. Indeed the active links have no contacts between the two groups, and after smoothing one has a product of the two squared characters as in (1). Inactive matrices are fixed unitaries. The common mark price $d$ is the larger of the two four-side entries for this dilation row in [the orbit record](data/wilson_loop_orbits.json), so it includes $w/c^2$ and the change in couplings.

It is now safe to enlarge the resulting **nonnegative numerical sum** to all ordered pairs divided by two. The enlarged terms need not estimate integrals for nonseparated pairs. Cubic symmetry makes $\sum_R D_f(R)$ independent of $f$. Therefore
$
 \operatorname{Tr}Y_+\le
 \frac{1.080704}{.967086}\frac{d}{2\cdot648}
    \left(\sum_{R\in\mathrm{P,B,S}}\sum_f D_f(R)\right)^2 < .002065.
$
The checker uses one representative per shape and all 648 possible marks. Row 40 suffices.

## 4. The magnetic matrix without enumerating quadruples

For any edge set $E$ define the single-layer score
$
  D(E)=W^{|E|} f^{n_2(E)} g^{n_3(E)} h_4^{n_4(E)}
$
using [the magnetic estimate for the orbits](WILSON_LOOP_ORBITS.md#3-the-empty-coordinate-matrix), row 45 of *prices_e8*. Here $f$ denotes a price, with no mark in this section. Let $n(L)$ count faces incident to a link of $L$ and set
$
 A_L=D(L)c^{-n(L)/2},\qquad
 q_R(L)=\frac{D(R\triangle L)}{D(R)D(L)} .
$
Two polygons are in conflict, written $R\sim L$, if some face touches both. This includes equality. In the absence of conflict $q_R(L)=1$.

In the magnetic expectation of the two empty coordinates for separated pairs $(R,S),(L,U)$ the absolute value is bounded by
$
 16 A_R A_S A_L A_U q_R(L)q_S(L)q_R(U)q_S(U).                 \tag{3}
$
In fact apply the same single-layer dilation as in the orbit proof to links occurring in exactly one pair, keeping the others fixed. The character cost is now at most $2^4$. The ratio of normalizations contributes the four powers of $c$ in the $A$ factors. For each face there is at most one member of the row and one member of the column meeting that face. Hence the change in its score from taking the symmetric difference is accounted for by exactly the corresponding factor $q$, if both meet the face. The same holds for the edge-count factor. This proves (3). No partition function is factored across the two polygons.

Use the positive Schur vector $A_R A_S t_R t_S$, where $t$ takes values $(100,100,108)$ on P, B, S. Put
$
 w_L=A_L^2t_L,\quad x_L=w_L q_R(L)q_S(L),\quad
 \mathcal B(x,y)=\sum_L\sum_{U\sim L} x_L y_U .
$
The row bound on $\langle h,Y_0h\rangle/z$ in the notation of the eigenvalue test is
$
 \frac{8u^{12}}{.97796^2 t_Rt_S}
    \left[\left(\sum_L x_L\right)^2-\mathcal B(x,x)\right] .       \tag{4}
$
Indeed the sum over separated unordered columns is half the sum over ordered nonconflicting columns, and the magnetic comparison costs $1/.97796^2$.

For this row choice $q_R(L)\ge1$ on **every** orbit pair, verified directly using one root per orbit. Decompose
$
 x=w+y_R+y_S+d,\qquad y_R(L)=w_L(q_R(L)-1),\quad
 d_L=w_L(q_R(L)-1)(q_S(L)-1).
$
All pieces are nonnegative. With $b_*=\min_L\sum_{U\sim L}w_U$ and $v=\sum_L(w_L+y_R(L)+y_S(L))$, one gets
$
 \mathcal B(x,x)\ge \mathcal B(w,w)
   +\sum_{J=R,S}[2\mathcal B(w,y_J)+\mathcal B(y_J,y_J)]
   +2b_*\left(\sum_L x_L-v\right).
$
Each term in brackets uses one root at a time, and only the sum of $d_L$ requires both roots. The resulting bound in (4) increases in $\sum x_L$ since $\sum x_L\ge\sum w_L>b_*$. Hence rounding that sum upwards is valid even in the subtraction. Count the signatures of $L$ meeting both roots by enumerating all $S$ separated from a fixed $R$. The six shape pairs PP, PB, PS, BB, BS, SS have respectively 159, 214, 72, 409, 145, 64 distinct histograms of the joint contribution. With the above subtraction the upper bounds in (4), in units of $10^{-10}$, are
$
   (91746719,\ 91071073,\ 88702618,\ 93494355,\ 90887963,\ 93148826).
$
Thus $\langle h,Y_0h\rangle\le .00935 z$ for the actual scaled compression.

## 5. Cubic test

Use the same square gains and two-face weights as in [the marked calculation §4](WILSON_MARKED_FACES.md#4-combined-test). Price the squares, $J_0,K_0,Y_0$ and the residual at
$$
      p=.011025,\quad q=.000507,\quad r=.02348,\quad
      t=.04410,\quad m=.16888
$$
respectively. The initial segments in order are $J_0$, square degree 1, $K_0$, square degree 2, $Y_0$, square degrees 3 through 5, then slope $.24$. Use the rounded upper square gains through degree 5, which only relaxes the bound. The slope from degree 6 onward follows from the monotonicity check for the original gains. All vertex inequalities hold.

Write $b_*=.004532/3$ here for the allowance for each known short-winding sector, and $e=.000144$ for the **sum** of all new nonneutral traces. The sum of squared sector bounds, before other allocations, is at most $3b_*^2+2b_*e+e^2\le3(b_*+e)^2$. Additional trace in these sectors costs at most $m$ per unit since $2(b_*+e)+.000454+.04/1.67219<m$. The neutral test and the flux argument thus contradict failure by
$$
\begin{aligned}
 .01030\le {}&p\cdot.191773+q\cdot.043084+(m-q)\cdot.009815\\
 &+r\cdot.04667+(m-r)\cdot.005960+t\cdot.012044+(m-t)\cdot.002065\\
 &+m\left(.00146+.003352+\frac{.02820+.000876}{1.67219}\right)
   +3(.004532/3+.000144)^2 <.01030.
\end{aligned}
$$

~~~sh
python3 -B scripts/wilson_six_pairs.py
~~~

The 160-bit and 256-bit calculations agree. The Lean module checks the scalar parts of the count, subtraction, flux argument, cubic vertices and last inequality. The geometry, analytic estimates, character and pairing expansions and interval arithmetic are distinct mathematical and computational inputs. This is a conditional lattice result. It supplies neither the final remainder inequality nor a continuum theory.

