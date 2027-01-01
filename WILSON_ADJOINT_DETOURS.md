# Adjoint detours for the neutral degree-ten space

26 December 2026 (New York) · Proof for review · [Integer calculation](scripts/wilson_adjoint_detours.cpp) · [Verifier](scripts/wilson_adjoint_detours.py) · [Record](data/wilson_adjoint_detours.json) · [Scalar checks](UnifiedTheory/Audit/WilsonAdjointDetours.lean)

## 1. Scope

Consider four-dimensional Wilson $SU(2)$ at $b=1.020$ on a spatial six-cube. The previous [shortest return estimate](WILSON_SHORTEST_RETURNS.md) reduces one fixed-coupling gap test to an uncentered trace bound on a specified remainder. In that calculation the entire neutral sector consisting of one connected component of degree ten and compatible square products cost over $.015$ in units of $\lambda$. We obtain a smaller contribution by estimating the norm of the magnetic matrix before multiplying by the positive transfer. Let $B_{\ge22}$ bound the raw trace in $A=H^2/Z_2$ on the uncharged directions with at least one connected component of degree $\ge22$ and a site of strand valence at least four **in that component**. Bounding the entire trace on such degree vectors suffices. The new sufficient inequality is
$$
  \boxed{ B_{\ge22}(|k|<200)\le .03002\quad \Longrightarrow\quad
    U(4;6^3)<.01030\quad\Longrightarrow\quad g_{\rm lattice}\ge .0102 .}
$$
Here $|k|$ counts strands in all components together. The trace bound remains **open**. In normalized units it would suffice to prove $.01795$, up from $.00876$. The second implication is [the period estimate](WILSON_WINDING_MOMENTS.md#7-six-cube-propagation-and-an-endpoint-detail) on spatial periods at least six. The new step integrates a link carrying the adjoint representation in that matrix.

Use $u=I_2(b)/I_1(b)$, $v=I_3(b)/I_1(b)$, $c=1+4u^6$. We keep [the same projection, scale and eigenvectors](WILSON_EIGENVALUE_BUDGET.md#2-scaling-the-actual-compression). The conclusion concerns a fixed lattice spacing. A continuum field construction and a lower bound in physical units are separate problems.

## 2. Six families

Work after [peeling off the square products](WILSON_BRANCH_PRODUCTS.md#2-covering-the-directions). Include all subsets of the faces avoiding the links of the given component, with the usual square weights. This includes also the extra subsets used for a polygon times a rung in [the previous comparison](WILSON_SHORTEST_RETURNS.md#5-multiplying-a-simple-polygon-by-a-rung). At a single vertex joining a square and a six-cycle, the product direction has already been charged. Keep just the unit traceless direction there. All other cases use the entire invariant space on the component.

Write $i$ for the number of doubled links. Each component has electric coefficient $d=u^{10-2i}v^i$. The number $M$ in the table bounds the sum of the squared features at any configuration of unit quaternions.

| Component | File label | $i$ | Supports | Orbits | $M$ |
|---|---|---:|---:|---:|---:|
| Simple polygon | polygon | 0 | 520992 | 73 | 4 |
| Square and hexagon meeting once | leaf | 0 | 124416 | 14 | $16/3$ |
| Four paths between two sites | four | 0 | 2592 | 1 | 32 |
| Two squares connected by one doubled link | bridge | 1 | 41472 | 8 | $16/3$ |
| Two fundamental paths and one doubled link | theta | 1 | 69984 | 10 | 12 |
| Two fundamental paths and a longer doubled path | chain | 2 or 3 | 18144 | 4 | 12 |

Indeed the [one-tour argument](WILSON_SHORTEST_RETURNS.md#2-counting-the-graphs-and-all-their-routings) supplies a cyclically nonreversing traversal. Neutrality forces zero displacement in the lift since a nonzero multiple of 12 would require at least twelve steps. Generate all such ten-step words with the axes first used in positive direction and in increasing order. At each step discard a prefix if its Manhattan distance to zero exceeds the moves left. Quotient the **multisets of links** by signed coordinate permutations and torus translations. The verifier checks directly that the visits per vertex and the uses of each link are at most two, and that the numbers of twice visited vertices are $0,1,2$ at $i=0$ and $i+1$ otherwise. The counts also agree with the independent connected and simple censuses.

For $i=0$ two four-valent sites must give four joining paths. The alternative with a loop at each end and two joining paths costs at least twelve. The four paths carry four fundamental matrices. The [routing inequality](WILSON_BRANCH_TRACE.md#3-bounding-a-routing) before any averaging gives $(2/3)^2(6\cdot4+3\cdot16)=32$, since the matchings at the ends either differ or agree. With repeated links the degree-two representations form [one path](WILSON_EDGE_REMOVALS.md#3-a-doubled-path-of-arbitrary-length). Two separate loops connected by this path are possible only for $i=1$ and two squares, recognized by a square of singles. Otherwise the singles form a simple cycle. The other $M$'s follow from the [explicit unit directions](WILSON_BRANCH_TRACE.md#5-alternative-invariant-bases). In particular a doubled path in the last two rows enters the feature through a product of adjoint rotations.

## 3. Integration of an adjoint link

Use the spatial exponential mixture and the deletion of the linear factors in [the fundamental detour argument](WILSON_LINK_DETOURS.md#1-which-term-is-being-bounded). Fix the mixing variables for now. Consider a link $x$ occurring in one adjoint matrix and nowhere else in the two features. Take $D(x)w=xwx^*$ on the imaginary quaternions and put $D(x,y)w=(xwy^*+ywx^*)/2$. Both arguments use quaternion norm. The output of the latter map is imaginary and its operator norm is at most $|x||y|$.

For a field $H$ let $Z(|H|)=\int_{S^3}e^{x\cdot H}\,dx$, with probability Haar measure. One has the identity
$$
       \int D(x)e^{x\cdot H}\,dx =
       \frac{D(H)}{24}\int_0^1\int_0^1 4t^3\,6s^5 Z(ts|H|)\,dt\,ds .       \tag{1}
$$
To verify (1), put $r=|H|$. For $r>0$ the left hand side is $D(H/r)\,2I_3(r)/r$ by character integration. In the series for $Z$ the coefficient of $(r^2/4)^j$ is $1/(j!(j+1)!)$. Its multiplier under the two scalar integrals divided by 24 is
$$
           \frac1{24}\frac4{4+2j}\frac6{6+2j}
                     =\frac1{4(j+2)(j+3)} .
$$
This gives the series for $2I_3(r)/r^3$ multiplying $D(H)$. At zero both sides vanish.

Here $H=\sum_{p\ni e} a_p V_p$ with unit quaternion detours $V_p$ and current coefficients $a_p$. Use unordered pairs of incident faces $p,q$. Replace the adjoint by $D(V_p,V_q)$ and charge
$$
                \frac{(2-\mathbf1_{p=q})a_p a_q}{24}.
$$
Reinsert the integrated link and attenuate its incident coefficients by $ts$. There are ten branches including the four with $p=q$. In the fundamental case use a single face with price $a_p/4$ and attenuation $t$ against $4t^3\,dt$. Inversions are real linear on quaternions. Transposes of adjoint matrices use the transpose of (1).

The bounds $M$ still apply. For a feature linear in a given adjoint replace the rotation by any real three-dimensional contraction. A contraction is a convex combination of orthogonal matrices by singular value decomposition and the decomposition of a diagonal contraction into sign matrices. In dimension three each orthogonal matrix is a rotation or its negative. Every rotation has an $SU(2)$ lift. Thus the Euclidean norm of the feature vector has the same bound by linearity, the triangle inequality and the irrelevance of an overall sign. Apply this successively at different doubled links. Each new occurrence in an input $V_p$ or $V_q$ is a fundamental matrix. Even when $p=q$, count both occurrences. This permits use of the fundamental identity on any link then occurring only once.

The terminal price after the scalar factors from the history are set aside is
$$
        \sqrt{M_aM_b}\min(1,W^{|F|}f^{n_2}g^{n_3}h^{n_4}).                     \tag{2}
$$
Here $F$ consists of just the current single occurrences, and $a,b$ now index the two supports. For (2) use any of the eight [detour rows](WILSON_LINK_DETOURS.md#3-a-terminal-bound-for-an-arbitrary-history). At the root the [original rows](WILSON_LOOP_ORBITS.md#3-the-empty-coordinate-matrix) are also available. Each active link enters linearly, and after extracting its radial multiplier the new input is a unit quaternion. This works also inside the two inputs of a bilinear map. For more than one feature at either support, apply this argument to the product of two unit linear combinations. It bounds the operator norm of the rectangular magnetic block.


## 4. Integrated histories and the magnetic matrix

Keep the polynomial $P_d$ of [the partition comparison](WILSON_LINK_DETOURS.md#4-restoring-the-incident-coefficients). There is one attenuation $r_i$ per move, with $r_i=t$ in degree one and $r_i=ts$ in degree two. If $d_i$ is the number of previously untouched incident faces, the ratio of partition functions is bounded pointwise by $\prod_i P_{d_i}(r_i)/P_{d_i}(1)$. The proof restores the attenuations in reverse order using only $0\le r_i\le1$, so it needs no modification. The power $m_i$ counts subsequent appearances of a face incident to the chosen link, counting twice if the two faces of an adjoint move coincide there. Take
$$
 I_k(d,m)=\frac{\sum_{j=0}^3 [r^{2j}]P_d(r)
     \frac4{4+m+2j}\left(\frac6{6+m+2j}\right)^{k-1}}{P_d(1)}
 \qquad(k=1,2).
$$
Multiply the original face prices for each move by $I_{k_i}(d_i,0)$. For every later face appearance multiply also by $I_{k_i}(d_i,m_i+1)/I_{k_i}(d_i,m_i)$, then increment $m_i$. This telescopes to the integral of each power with its partition majorant. Use the original upper coefficient $b+(2-d_p)\delta$ on face $p$, where $\delta=.0141$ and $d_p$ counts the **original** two supports meeting it. A face first reached by a detour and meeting neither original support uses $b+2\delta$. The verifier resets all 648 coefficients on every pair.

The policy takes adjoint moves first, only on an untouched adjoint of the original supports, then fundamental moves. Stop earlier whenever the corresponding terminal bound is cheaper. The maximum numbers of moves are

| Family | Adjoint | Fundamental |
|---|---:|---:|
| polygon | 0 | 0 |
| leaf | 0 | 4 |
| four | 0 | 7 |
| bridge | 2 | 0 |
| theta | 2 | 1 |
| chain | 3 | 0 |

The history uses the integer conventions of [the fundamental calculation](WILSON_LINK_DETOURS.md#6-integer-comparison) with the following changes. The second face multiplies the first price by its own one-quarter coefficient times $2/3$ on a diagonal branch or $4/3$ on an off-diagonal branch. All products round upwards. Each multiplier charged to a child is at most one. Even the sum of ten children in the integer scale is at most $10^{19}<2^{64}$. At most $20+16$ occurrences remain as one fundamental move adds two net occurrences and one adjoint move adds four. No adjoint link introduced by a detour is needed in the eligible set. The terminal table uses a 128-bit product. The maximum total number of charged faces along a path is seven and the verifier allows eight. A second calculation on immutable sets checks one representative pair from every orbit of rows. For this check only, test the polygon policy also at four fundamental moves. It recomputes each coefficient directly from the two original multisets.

Within a family, for row orbit $a$ and column orbit $b$ let $R_{ab}$ be the sum over the columns of the scalar prices from (2) and the histories, omitting $\sqrt{M_aM_b}$. Write $l_a$ for the number of faces meeting a representative of $a$, $n_a$ for its orbit size. Compute the upper triangle and define $R_{ba}=n_a R_{ab}/n_b$ for the opposite direction. Indeed the sum of the actual norms over a rectangular block equals that for the transpose, and all actual row sums in it are the same by symmetry. For the four-path family this uses the norm of a block on the whole invariant space, independent of its chosen orthonormal basis.

After multiplying the column of the ordinary Schur test by $\sqrt{d_bM_b}$ times its orbit variable, the comparison matrix is
$$
                 C_{ab}=\frac{d_b M_b}{.97796^2}
                         c^{-(l_a+l_b)/2} R_{ab}.                         \tag{3}
$$
The power of $c$ is the normalization price from [the orbit proof](WILSON_LOOP_ORBITS.md#3-the-empty-coordinate-matrix). The scaled compression then gives $\langle h,L_0 h\rangle\le z\,d^*$ where $d^*$ bounds the Schur ratios of (3), and $L_0$ is the empty square coordinate of the family after rotation. This uses Cauchy–Schwarz on $T_\mu h$ for the **actual** operator, as in [the eigenvalue proof](WILSON_EIGENVALUE_BUDGET.md#2-scaling-the-actual-compression).

## 5. All square coordinates and the marked ones

For a support $O$ use any subset $H\subset O$ for active integration. For a distinguished square $p$ avoiding $O$, first choose two, three or four of its sides. Require $H$ to avoid all links sharing any face with one of these chosen sides. Apply [the marked estimate with partial integration](WILSON_MARKED_FACES.md#1-scope-and-order-of-integration). Thus at each dilation row the common price below is multiplied by $\rho=1.080704/.967086$, and in a marked term also by the deleting price from [the square estimate](WILSON_LOOP_ORBITS.md#42-deleting-the-square). This is $wM_0^{(4-a)/2}J^{a/4}/c^2$ for $a$ chosen sides and $M_0=(2-2u)e^b/Z(b)$. For the spatial upper coefficient use the largest active multiplicity on any retained face, at least two, and for the temporal one always use type two. The verifier includes spatial type four. Here $w=u^4$.

For a polygon use the two angular products of the marked estimate. In the other five families let $s,i'$ count active singles and doubles and use
$$
     u^{10-2i-s} v^{i-i'} W^{s+2i'}R_2^{i'} f^{n_2}g^{n_3}h^{n_4}.          \tag{4}
$$
Count contacts on $H$ alone, before removing any outer squares. The letters $W,R_2,f,g,h,t,D$ here use the [two-layer rows for connected supports](WILSON_BRANCH_TRACE.md#3-bounding-a-routing), with $t$ the angular ratio and $D$ the traceless-square factor. The remaining multiplier is as follows.

* For the four-path family use 32. This charges the full pointwise supremum after integration.
* For the two fundamental paths use $1+2t^{a_1}+2t^{a_2}+7t^{a_1+a_2}$, where $a_j$ counts active singles on path $j$. Fixed singles act as constant rotations in the [two-path calculation](WILSON_BRANCH_TRACE.md#53-one-doubled-link-and-two-trivalent-sites). This also works for a path with no active singles, by using point weight one.
* For a leaf use $\tfrac43 D^r(1+3t^{a_1})$ with $a_1$ counting active sides of the six-cycle. For a bridge use $\tfrac{16}3D^r$. Here $r$ counts the fully active square lobes, each of which is removed in [the traceless channel](WILSON_BRANCH_TRACE.md#4-removing-an-outer-square-in-the-traceless-channel). For a partially active square keep the norm of its traceless direction at most one. At a leaf the angular product on the other lobe is valid with this fixed insertion since one can factor out its norm. At a bridge a unit adjoint transport is a rotation.

For clarity, in a term with a mark and $r$ removed lobes the denominator comparison uses all $1+r$ deletions before interpolation. The subset enlargement is by identical deleted layers and retains the common factor just once. Each removed lobe has singly occupied sides disjoint from the mark. The integrated mark is independent of the links of $H$. Consequently the traceless harmonic estimate still applies after taking the absolute value of that integrated multiplier. The extra divisors for the lobes and the saved prices of their deleted interactions are already in $D^r$. In the exterior moment bound for the mark there are $n_4-r$ remaining type-four faces. The bounds allow missing interactions.

For each admissible $H$ minimize over rows. For each allowed set of links take the minimum over all its subsets by removing one more link at a time. For a given mark minimize also over the eleven choices of at least two sides. Summing over the mark counts each nonempty coordinate at least once after rotation. Without any mark the minimum over all subsets of $O$ bounds the full trace. These estimates include the compatible products, whatever their cardinality.


## 6. Resulting comparison

Here are upper bounds in millionths for use in [the cubic argument](WILSON_EIGENVALUE_BUDGET.md#6-a-cubic-inequality-and-the-flux-split). The first column of numbers controls the empty coordinate divided by $z$, the second bounds the full trace, and the third bounds the trace with a nonempty square set. Both traces are in units of $\lambda$. The first three rows retain [the eight-step comparison](WILSON_BRANCH_PRODUCTS.md#6-an-eighth-step), using $.01117$ above the recorded bound $.0111671112$. The last column assigns a slope to the empty coordinate.

| Family | $d^*$ | $T$ | $U_+$ | $a$ |
|---|---:|---:|---:|---:|
| $J$ | 18294 | 34859 | 7890 | 6782 |
| $K$ | 11170 | 46670 | 5960 | 1790 |
| $Y$ | 9350 | 12044 | 2065 | 13122 |
| polygon | 3720 | 5127 | 710 | 10640 |
| leaf | 2639 | 1813 | 266 | 15687 |
| theta | 2886 | 5030 | 599 | 3737 |
| chain | 420 | 727 | 91 | 4093 |
| bridge | 404 | 208 | 39 | 17046 |
| four | 338 | 1331 | 142 | 2969 |

For example the one-link and longer doubled-path caps from (3) before this rounding are at most $.002885058895$ and $.000419302364$. A cheaper test for polygons suffices. Without taking any detours the maximum polygon ratio is bounded by $.003667879310$.

Keep the same [square caps, gains and sign parameters](WILSON_UNUSED_SIDES.md#5-one-sufficient-remainder-for-all-the-selected-graphs). Take $p=.000674$, $m=.131970$. Insert the intervals $(d^*,ad^*)$ in the sequence of square intervals in increasing slope order. The order is
$$
 1,2,K,\mathrm{four},3,\mathrm{theta},\mathrm{chain},J,4,\mathrm{polygon},
 Y,\mathrm{leaf},5,\mathrm{bridge},6,7,8 .
$$
Use slope $.20$ from there to $H=.31858$. The verifier checks monotone square slopes through 648 and $X^3\le Y$, $H^3\le Y+m(H-X)$ on the nineteen vertices including both endpoints. For each family the empty reading has slope $a$ and the rest has slope $m$, so the total charge in the fourth moment is at most $aT+(m-a)U_+$.

Recompute the non-table terms without the neutral ten-strand summands. The [simple sum](WILSON_CHORD_WALKS.md#4-exact-short-lengths-and-replay) at lengths 12 through 18 with the longer tail is bounded by $.002112$. The [branching sum](WILSON_SHORTEST_RETURNS.md#4-prices-at-the-two-largest-degrees) at lengths 12 through 20 is at most $.011163$. These numbers come from sums of the other upper estimates. There is no subtraction from an unknown actual trace. Thus use
$$
 \begin{aligned}
 D&=.00146+.003352+.002112+.011163+.007968+.010765=.036820,\\
 x&=.003045/3,\qquad y=.00231+.000959+.001384+.000912=.005565.
 \end{aligned}
$$
Since $2(x+y)+.000454+.031/1.67219<m$, the same [nonzero flux argument](WILSON_EIGENVALUE_BUDGET.md#6-a-cubic-inequality-and-the-flux-split) works. Using the [raw tail](WILSON_OCCUPIED_TAIL.md) from total degree 200 on, a failure under the stated hypothesis would imply
$$
 .01030\le p\cdot .191773+\sum_{\rm table}\big[aT+(m-a)U_+\big]
   +m\left(D+\frac{.03002+.000876}{1.67219}\right)
   +3x^2+2xy+y^2 < .01030 .
$$

~~~sh
python3 -B scripts/wilson_adjoint_detours.py
~~~

The Python check compares 160 and 256 bits using the same integer streams. It builds the C++ code with undefined-behavior checks. A development version did not reset face prices outside the two supports between successive pairs. All reported matrix results use the corrected version, with the independent checks described in §4. The [Lean file](UnifiedTheory/Audit/WilsonAdjointDetours.lean) checks scalar identities, rounding targets, vertices and final arithmetic. The group integrations, graph coverage and interval computations remain separate arguments.

