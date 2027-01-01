# The Wilson trace on the six-cube from contacts of parallel links

26 December 2026 (New York) · Proof for review · [Integer series](scripts/wilson_parallel_contacts.cpp) · [Verifier](scripts/wilson_parallel_contacts.py) · [Record](data/wilson_parallel_contacts.json) · [Finite algebra](UnifiedTheory/Audit/WilsonParallelContacts.lean)

## 1. Scope

Take the ordinary isotropic four-dimensional Wilson $SU(2)$ lattice with weight $\exp((b/2)\operatorname{Tr}U_p)$, at the **single** coefficient $b=51/50$. For periodic spatial periods $\mathbf M$, let $\ell_i$ be the transfer eigenvalues on physical states in decreasing order, with multiplicity. Set $U(t;\mathbf M)=\sum_{i\ge1}(\ell_i/\ell_0)^t$. The conclusion of the argument below and the earlier estimates it uses is
$$
       U(4;6^3) < .01020,\qquad
       \log(\ell_0/\ell_1) \ge .0267 \quad (M_i\ge6).                  \tag{1}
$$
This is a lower bound per time step. It is uniform in the spatial periods. It gives no refining sequence, limiting Euclidean field theory or gap in physical units. The proof uses a long chain of analytical and computational estimates which need review. The Lean checks cover only selected finite deductions.

The new part concerns the residual trace of [the square removal argument](WILSON_ROUTED_SQUARES.md). Its §6 gives bounds on all degrees $N\ge70$. Its §3 identifies the remaining small-component charges with families already estimated. We handle **all** remaining pairings at $22\le N<70$ by comparing to trees of closed nonreversing walks. The tree weights retain contacts on parallel edges and whether a turn has two free sides. The comparison also requires one connected tree of degree at least 22, which prevents disconnected low-degree products from dominating. The four bounds by winding class must be used separately. Their trace sum alone is too large for the scalar test in that note.

## 2. Local weights

Work on the periodic $6^3$ graph. Use §4 of [square removal](WILSON_ROUTED_SQUARES.md#4-a-local-estimate-for-the-remaining-pairings), through the angular replacement and its (5). We record the precise inputs. The important restriction on the remaining pairing is that every four-step circuit must use a repeated link. It cannot use that link twice itself. Thus it must share a link with another circuit.

For every total degree $N$ use ordered lists of $b'$ words, with each word a rooted, oriented, closed, cyclically nonreversing walk. Its degree $l$ is its number of traversals. Every degree is even. At each vertex $v$ put $m_v$ equal to the total number of visits, $d_v$ the number of **distinct** occupied links meeting it and $c_v$ the number of perpendicular pairs among these links. A pass is one visit, specified by the incoming and outgoing links in the word. Let $j_e$ count the traversals of the undirected link $e$ and $n_i$ the faces with exactly $i$ occupied sides. All words in the list enter these counts. In particular the same face is never counted separately for two words.

Use the [Gaussian dilation](WILSON_LINK_DILATION.md) at $\ell=1.020$ with the following constants
$$
\begin{gathered}
 W=.141030,\quad t=.958696,\quad f=1.078589,\quad g=1.326602,\quad h=1.837074,\\
 E=1.268,\quad w=.156650,\quad a=1.109028,\quad \beta=1.043866,\\
 q=.867,\qquad r=.97256,\qquad u=.90170,\qquad \delta=.429,\qquad D=1.038552.
\end{gathered}
$$
The letters here are local to this note. The verifier repeats the price calculation with the row for this dilation, including the radial and angular estimates. The five rows in the record give upper bounds on the scalar, temporal scalar, temporal adjoint and the two repeat multipliers at multiplicities two and three. The angular prices at $i$ double contacts satisfy $a_i\le W f^{i/2}$, $b_i\le t W f^{i/2}$. With the relabelling factorial and angular loss included, the multiplier $\eta(k)$ of (5) there is at most $E^{k-1}$ for $k\ge2$. In particular the checks at two and three give $1.267517,1.559757$ as upper bounds and the subsequent ratio of the geometric majorant times the factorial and Bessel coefficient is at most $1.265081$. There is no repeat multiplier at a single link.

Thus in the normalized units of [the compression](WILSON_EIGENVALUE_BUDGET.md#2-scaling-the-actual-compression), the upper price for a list is
$$
 \frac{\rho}{b'!}\prod_{L}\frac{1+3t^{|L|}}{2|L|}
 W^N f^{n_2}g^{n_3}h^{n_4}
 \prod_{v}\frac{2^{m_v}}{(m_v+1)!}\prod_{e:j_e>0}E^{j_e-1},
 \qquad \rho=\frac{1.080704}{.967086}.                                    \tag{2}
$$
This includes the arbitrary compatible spectator square products of §2 in the square removal argument. Spectators do not enter $N$. For each list the sector is the sum modulo two of the winding vectors of the words, obtained by dividing the displacements of their lifts by six.

Split $n_2=n_{2a}+n_{2o}$ into adjacent and opposite pairs and put
$$
           P=n_{2o}+n_3+2n_4,\qquad C=n_{2a}+2n_3+4n_4=\sum_v c_v .
$$
These count all parallel pairs opposite in one face and all perpendicular pairs, respectively. Because $f\le ar,\ g\le fa^2,\ h\le f^2a^4\beta$,
$$
             f^{n_2}g^{n_3}h^{n_4}\le f^P a^C\beta^{n_4}r^{n_{2a}}.
$$
Assign a multiplier $d(i)$ to a pass $i$ as follows.

* At a turn, use $r$ if neither of the other two sides of its face belongs to the list.
* On a straight pass, use $u$ if there are no other distinct occupied links at the vertex.
* In all other cases use one.

At a vertex write $d=d_v$, $c=c_v$, $m=m_v$. Put $p$ equal to the following upper bound on the share of full faces.

| $d$ | $c$ | $p$ |
|---:|---:|---:|
| 2 | 0 | 0 |
| 2 | 1 | $1/4$ if $m\ge2$, otherwise 0 |
| 3 | 2 or 3 | 1 |
| 4 | 4 or 5 | 2 |
| 5 | 8 | $8/3$ |
| 6 | 12 | 4 |

Use the equal split among vertices with $d\ge3$ from §4 of square removal, giving each vertex a quarter on a full face with no such vertex. In that exception all four links have the same multiplicity and it is at least two by the restriction on four-step circuits. At $d\ge3$, for each possible subset of full corners, a corner using links $e,f'$ costs at most $1/(1+b_e+b_{f'})$, where $b$ indicates a link used by two or more full corners at the vertex. The other endpoint of such a link has at least three distinct incident links. Enumeration gives the table. We have kept the full share two for $d=4$ since the present estimate uses even the unfilled corners.

Every turn discount above corresponds to an adjacent two-side face, but there can be duplicate passes through that same corner. If the $m$ passes have $s$ distinct unordered pairs then $d\le2s$. At most $\lfloor(2m-d)/2\rfloor$ are duplicates. For $m\ge2$ put $L=u^m$ on the degree-two straight type and $L=r^{\lfloor(2m-d)/2\rfloor}$ otherwise. Then
$$
     \frac{2^m}{(m+1)!}(W/w)^m a^c\beta^p E^{m-d/2} L^{-1}
       \le \begin{cases} q^{m-1}&d<2m,\\1&d=2m.\end{cases}              \tag{3}
$$
The verifier checks twelfth powers as rationals for all $m\le68$ in this range. When $m=1$ use $Wa\le w$ or $W\le wu$. Here $E^{m-d/2}$ charges half of each adjacent repeat. The $L^{-1}$ allows every indicated discount to be used even when the same two-side corner occurs repeatedly. A two-side corner without any corresponding pass can just lose its discount. Thus (2) is bounded by
$$
     \frac{\rho}{b'!}\prod_L\frac{w^{|L|}(1+3t^{|L|})}{2|L|}
                     \ q^{M}\ f^P \prod_i d(i),
      \qquad M=\sum_{v:d_v<2m_v}(m_v-1).                                 \tag{4}
$$

## 3. One marked pass

Let $p_e$ count occupied links opposite $e$ on its four incident faces. At a pass $i$ on links $e_i,f_i$ let $p(i)=p_{e_i}+p_{f_i}$. Then
$$
   \sum_i p(i)=2\sum_e j_e p_e\ge4P .
$$
As $D^2\ge f$, the arithmetic-geometric mean inequality gives
$$
 f^P\prod_i d(i)\ \le\
 \frac1N\sum_i B^{p(i)}d(i)^N,\qquad B=D^{N/2}.                         \tag{5}
$$
Indeed the geometric mean of the right summands before division by $N$ equals $D^{\sum_i p(i)/2}\prod_i d(i)$. This step allows all the contact information needed in the sum to be read at one pass. At either a straight or turning pass the two sets of four opposite links are disjoint on this torus. The events in the definition of $d(i)$ also involve only these eight links at a turn or the four transverse links through the vertex on a straight pass.


## 4. Comparing a list to trees

Temporarily label all the words, even when they coincide. Call them squares at length four and long at length at least six. The graph of words joined when they share a vertex has exactly the components of the occupied support. In each component choose a spanning tree in two stages.

**Link joins.** Join words sharing a link when at least one is a square. In each component of this auxiliary graph with long words, grow a forest with all long words as roots, for example by breadth-first search. In a component of squares alone take an arbitrary spanning tree. It has at least two nodes, since each square shares a link with another word. In the resulting forest each tree has exactly one long word, or it consists of at least two squares.

**Vertex joins.** Connect the trees of that forest to one another by a spanning tree on the quotient using the original vertex intersections. Specify a pair of intersecting words for each such join. Henceforth allow **all** trees with these two kinds of joins, subject only to the same link-tree restrictions and the indicated contacts.

Give each link join weight $q^2$. For a square joined to a long word sum also over the choice of a traversal on the long word belonging to that square. For two squares use just one possibility if they share any link, including when identical. At a vertex join sum over the pairs of passes, one from each word at a common vertex. Give the pair weight
$$
                     1-\delta j,\qquad
      j=\text{number of common links in the two passes}.               \tag{6}
$$
All these terms are positive.

Here is the domination of $q^M$. Root the chosen tree arbitrarily. At each site incident to a repeated link mark a visit of each child word if its parent also visits that site, counting at most one per child there. The first word visiting that site in a parent-first order has no such mark. Thus at most $m_v-1$ are marked there. A link join marks at least the two endpoints. At a vertex join let $h'$ count the common sites incident to a repeated link. It suffices that the sum in (6) be at least $q^{h'}$.

If any pair has $j=0$ this is immediate. Otherwise every common vertex has a common incident link, so their number is $h'\ge2$. With two such vertices $j=2$ is impossible, since two different common links at a site imply three common sites. With three there is a vertex with at most one common incident link, by the absence of triangles. Thus for $h'=2,3,\ge4$ respectively the following lower bounds suffice
$$
        2(1-\delta)\ge q^2,\qquad
        (1-\delta)+2(1-2\delta)\ge q^3,\qquad
        4(1-2\delta)\ge q^4 .
$$
This proves the comparison including arbitrarily many uses of a link and multiple sites of intersection.

The resulting majorant is a set of these trees, requiring at least one tree of degree $\ge22$. Each of the original lists under consideration has such a tree by the connected-component requirement. We may allow different trees to meet, and can drop the branching requirement on the large component. The bounds just given apply on the original lists. All the additions have positive weights. The occupation information for (5) is always taken on the entire placed list, including words in different trees. No independence of the occupations has been assumed.

## 5. Series for a tree with a marked traversal

Use a variable $z$ per traversal. For now first forbid a set of links and attach a sign $\sigma_e$ to each link. The signs are minus on the seams for some chosen axes and plus elsewhere. A seam in direction $j$ consists of links from coordinate five to zero in direction $j$. The total sign on a word is its winding character. In particular every elementary square has sign plus. All assertions about domination refer to the positive sums at fixed actual winding and occupation, **before** inserting the signs. The signed sums only compute their linear combinations.

For each undirected link $e$ let $A_e$ count a tree with one distinguished traversal of $e$ anywhere on its words. Write $C_e$ for the part with the mark on a long word. A square $p$ with the root on it contributes once for each of its sides, with common value $Q_p$. Write
$$
 \begin{aligned}
 A_e &= C_e+\sum_{p\ni e}Q_p, &
 V_x &=\sum_{e\ni x}A_e, &
 U_e &=\sum_{x\in e}(V_x/4-\delta A_e).
 \end{aligned}                                                       \tag{7}
$$
Indeed a vertex-joined child at a fixed pass $(e,f')$ at $x$ has total contribution $V_x/2-\delta(A_e+A_{f'})$. Every pass of the child at $x$ has two incident links. For a specified link each marked traversal has exactly one end at $x$. This gives the stated sum of (6), since the common-link correction is additive. An arbitrary set of such children gives the exponential. When this is multiplied over all passes of the parent, each traversal of $e$ therefore gets the exponent $U_e$. This distribution over ends is an identity, even if an individual field is signed.

Let $p\sim s$ mean sharing a link, including $s=p$. There are 13 choices in the full lattice. Put
$$
 \begin{aligned}
 Z_p&=z^4w^4(1+3t^4)\exp\Big(\sum_{e\in p}U_e\Big),\\
 H_p&=q^2 Z_p\exp\Big(\sum_{s\sim p}H_s\Big),\\
 J_p&=q^2\sum_{e\in p}C_e+\sum_{s\sim p}H_sJ_s,\\
 Q_p&=Z_p\left[\exp\Big(\sum_{s\sim p}H_s\Big)(1+J_p)-1\right].
 \end{aligned}                                                       \tag{8}
$$
If a square uses a forbidden link set its $Z,H,Q$ to zero. A square with a link parent and only square descendants along link joins has series $H_p$, including the join weight to that parent. It can still have arbitrary vertex children. On a square-rooted tree, if the link component contains a long word, there is a unique path to it. Its first step is either directly to a long word or through another square with its own off-path children. These are the two terms in $J_p$. Without a long word a square root must have at least one link child. The minus one in $Q_p$ removes precisely the forbidden singleton.

Set
$$
       L_e=U_e+\sum_{p\ni e}H_p,\qquad x_e=\sigma_e zw\exp(L_e),
$$
with $x_e=0$ on forbidden links. The exponent includes a possible set of link-joined squares at every traversal of the long root. To compute $C_e$ count cyclic nonreversing words marked at a traversal of $e$ with weights $x$, plus three times the same with weights $tx$. Delete length four in this count by subtracting
$$
       \sum_{p\ni e} z^4w^4(1+3t^4)\exp\Big(\sum_{f'\in p} L_{f'}\Big)   \tag{9}
$$
over permitted squares. At a specific unordered pair of distinct links meeting at $x$, define $A_{ef'}$ by marking a pass using these two links at $x$. Use the analogous long count with that pass instead of a traversal, restricting (9) to squares containing both, then add $Q_p$ for each such square. These equations have a unique solution with zero constant term for the tree series by ascending degree. For example the step for $C_e$ at degree $n$ needs $L$ only through $n-2$.

To check the factors, root every labelled tree at the word carrying its mark. A set of children has the exponential series because the multinomial number of ways of distributing the remaining labels among child trees cancels their label factorials, with a divisor for the order of those children. The root label contributes the choice of one of the labels, cancelling the corresponding factor in the list factorial. Orienting each tree away from this root is unique. Words still have the divisor $2l$ in (4). Selecting a traversal and fixing its direction, or selecting a pass and fixing its order, uses the $l$ rotations and the two orientations. This counts with positions, hence is valid also on periodic words. In particular an unmarked square has eight rooted descriptions with divisor eight. These conventions leave precisely (7)–(9).

The unrooted tree series and the series with one distinguished pass in a list containing a large tree are respectively
$$
 \begin{aligned}
   [z^n]\mathcal C&=\frac1n\sum_e[z^n] A_e\quad(n>0),\qquad [z^0]\mathcal C=0,\\
   \mathcal P_{ef'}&=A_{ef'}\exp(\mathcal C)
                   -[A_{ef'}]_{<22}\exp([\mathcal C]_{<22}).             \tag{10}
 \end{aligned}
$$
The division uses the number of occurrences on **all** words of the tree. In the second line the distinguished tree may itself be small. The subtraction removes exactly the lists all of whose trees are small, in the same enlarged family. Applying the size restriction only to the tree with the mark would miss terms.

## 6. Counting a nonreversing word

All identities in this section are formal. Use either choice of edge weights, denoted here by $x_e$. Let $R_{ij}$ sum all nonreversing walks from vertex $i$ to $j$, including the empty walk at $i=j$, without a cyclic constraint. Write
$$
   G_e=x_e^2/(1-x_e^2),\qquad K_e=x_e/(1-x_e^2).
$$
For the directed first step $v\to i$ along $e$, the sum $D_{vi,j}$ of such walks with this first step satisfies $D_{vi,j}=x_e(R_{ij}-D_{iv,j})$. Solving the two equations gives $D_{vi,j}=K_e R_{ij}-G_e R_{vj}$. On summing over first steps one gets
$$
      R=\left(I+\operatorname{diag}\Big(\sum_{e\ni v}G_e\Big)-K\right)^{-1},
$$
where $K_{vi}=K_e$ on neighbors and zero elsewhere. This also shows symmetry.

For the pass $i\to v\to j$ along distinct $e,f'$ consider the walk starting $v\to j$ with last vertex $i$. Require that its last step is not $v\to i$, then close it by $i\to v$. With $T_y=D_{vj,y}$, solving the same two last-edge exclusions gives $K_eT_i-G_eT_v$. Indeed a nonempty path with prescribed first edge $f'$ cannot be a one-step path along $e$, so the two last-edge recursions have no exceptional term. Consequently the marked-pass sum is
$$
    K_eK_{f'}R_{ij}-K_eG_{f'}R_{iv}-G_eK_{f'}R_{vj}+G_eG_{f'}R_{vv}.       \tag{11}
$$
Summing over $f'\ne e$ gives the marked-traversal sum
$$
     G_e-G_e(1+G_e)(R_{ii}+R_{vv})+K_e(1+2G_e)R_{iv},                   \tag{12}
$$
using $K_e^2=G_e(1+G_e)$. The verifier uses (12) for all edges and (11) at the distinguished position. It checks the sum at selected degrees in each calculation.


## 7. Occupations, winding and interval arithmetic

Fix the marked pass at zero. For a turn take the positive first and second directions. For a straight pass take the two rays of the first axis. There are $216\binom32 2^2=2592$ turns and $216\cdot3=648$ straight passes on the graph, counted as possible **positions** for the mark.

For each of the two types forbid any mask of the eight opposite links in §3. Use also a third type with the same straight pass and the four other incident links forbidden. For each mask evaluate all eight seam characters. Symmetries identify equivalent tasks. At a turn one can swap the two axes or reverse the remaining axis. On the straight pair one can reflect in the first coordinate and use the eight symmetries on the other two coordinates. Act also on the seam characters by the induced permutation of coordinates. Reversals and translations may move the seam but preserve its sign on a closed walk. The number of representatives in the three tasks is $672,252,252$. These symmetries are used on the **unordered pair**, which matters when comparing single-edge counts.

Invert the three seam bits by $(x,y)\mapsto(x+y,x-y)$ on each bit and divide by eight. At each fixed winding, invert the eight forbidden bits by $(x,y)\mapsto(x-y,y)$, with $x$ the value when that bit was not forbidden. This gives the sums on exact sets of absent links by inclusion-exclusion. At each turn, the two opposite links in the corner face correspond to bits zero and four. Use discount $r^N$ exactly when both are absent. On the straight pass subtract the third table from the second, and add the third with discount $u^N$. For each mask with $k$ occupied links use $D^{kN/2}$. These multipliers act on (10). All signs have been inverted at this point. The exact entries are nonnegative and a negative interval lower endpoint may be clipped to zero.

Sum over the winding vectors of each Hamming weight $i$. Multiply the results by the indicated number of positions and divide by $\binom3i$ to obtain an individual-sector bound. This is valid as the sum over **all** positions of each type is invariant under axis permutations. It does not assert that a single marked turn has that symmetry. Finally multiply by $\rho/N$ from (4)–(5). The record gives upper bounds per degree and per sector in $10^{-15}$.

### 7.1. Numerical enclosure

In the C++ kernel signed endpoints have denominator $b_*^3$ for $b_*=2^{60}$. Addition is exact. In multiplying numerators $a b_*^2+b b_*+c$ and $d b_*^2+e b_*+f'$ use signed leading digits and nonnegative other digits below $b_*$. In units of the output numerator the kernel retains
$$
    ad b_* + ae + bd + \lfloor(af'+be+cd)/b_*\rfloor.
$$
The omitted amount is between zero and $1+2+1/b_*<4$. This argument holds for negative leading digits as well. The interval products use all four endpoints, adding four units to the upper one. The build uses C++20, assertions and the undefined-behavior sanitizer. All product inputs have absolute value bounded by four, with checks on the series and matrix bounds. The leading digit fits a signed 64-bit integer and the temporary sums fit signed 128 bits. For example the three products in the floor have total absolute value at most $9 b_*^2$.

For the vertex inverse write $R=I+MR$, so $M=K-\operatorname{diag}(\sum G_e)$ has zero constant coefficient. At each order $m$ compute a central matrix $\widehat R_m$ with input endpoints, using a single triangle by symmetry and the bipartite parity of the entries. At order $d$, let $U_d'$ bound every absolute row sum of $M_d$, $W_d'$ every row sum of interval widths, and $s_d$ the maximum absolute entry of $\widehat R_d$. A common entrywise radius $r_m'$ is obtained by upward rounding from $r_0'=0$ with
$$
     r_m'=\sum_{d=1}^m\left(U'_d r'_{m-d}+W'_d s_{m-d}+24/b_*^3\right).
$$
Indeed compare $M_d R_{m-d}$ with the product of the chosen input and $\widehat R_{m-d}$ by changing the second matrix and then the first. A row has at most six nonzero entries at each order, since odd orders use adjacent entries and even orders only the diagonal. Thus at most six truncated multiplies enter each central term. Copying a triangle uses symmetry of the exact inverse. The upper products in the radius themselves include the four-unit allowance. This enclosure does not require assuming the computed center has a favorable error distribution.

Python performs the exponential and products in (10) with signed integers rounded out at the same denominator. It uses the usual derivative recurrence for the exponential. Both bit transforms then use exact integer operations. All remaining powers, discounts and final comparisons use rationals. Checks include separate depth-first enumeration of rooted walks at degrees four, six and eight on **every** mask representative. At eight this includes pairs of linked squares. In the raw (11) a four-step word can attach by each of its common links, whereas the final two-square term joins once even for equal squares. On the unmasked graph the pass sums at a given link and traversal sums over the three axes recover (12) and the first line of (10) respectively, at every order and twist. The record also compares the dilation inputs at 160 and 256 bits.


On the unmasked graph there is also a direct all-orders check in **rational** arithmetic. With no twist or all three twists, symmetry makes $A,C,U,L,H,J,Q$ constant for a given type of object. Thus $U=(3-2\delta)A$, $L=U+4H$, $H=q^2 Z\exp(13H)$, $J=4q^2 C+13HJ$, $A=C+4Q$. For each length count the straight and turning returns by the directed-arc recurrence on the double cover in [square removal §5](WILSON_ROUTED_SQUARES.md#5-counting-the-attached-squares). Multiply the respective totals by the winding sign, the word price without its divisor and $\exp(lL)$, dividing by 1296 and $4\cdot1296$ respectively for one straight pass and one turn. This counts a marked pass directly, including at length four for the raw (11). The 528 comparisons of this calculation with the interval matrices all pass.

## 8. The fourth moment and propagation

Here are upper bounds in units of $\lambda=\ell_0^2/Z_2$, for **one sector** with $i$ odd axes. The second row comes from the unbounded series in [square removal §6](WILSON_ROUTED_SQUARES.md#6-infinite-part-and-test). The last row gives convenient caps $B_i$ on the sum.

| Degrees | $i=0$ | $i=1$ | $i=2$ | $i=3$ |
|---|---:|---:|---:|---:|
| 22 through 68 | .016208537 | .004003174 | .001069346 | .000325354 |
| 70 and above | .000398285 | .000321378 | .000262128 | .000216068 |
| Combined | .01663 | .00435 | .00136 | .00056 |

Use [the positive decomposition and accounting for the small components](WILSON_ROUTED_SQUARES.md#3-avoiding-duplicate-charges-on-small-components). We give the last comparison explicitly, as the threshold here is slightly stronger. Suppose $U(4;6^3)\ge .01020$. Compress away from the coherent square column and scale the **actual** operator $P T_\mu^2 P/\ell_0^2$ by $\alpha\le1$ to squared Hilbert–Schmidt norm $.01020$. This is possible by [interlacing](WILSON_EIGENVALUE_BUDGET.md#2-scaling-the-actual-compression). All prior directional bounds apply since the fourth root of $.01020$ is at most $.31858$. The eigenvalue equation for the scaled compression is used before any enlargement of its positive decompositions.

Use exactly [the table and cubic of the adjoint estimate](WILSON_ADJOINT_DETOURS.md#6-resulting-comparison). With $m=.131970,\ x=.001015,\ y=.005565$, the total right side before the new remainder and **without** the old degree-200 tail equals
$$
 P_0=.000674\cdot.191773
       +\sum_{\rm table}\big[aT+(m-a)U_+\big]
       +m\cdot .036820+3x^2+2xy+y^2=.007861354867 .
$$
The neutral sector costs $mB_0$ more. The other sectors are bounded by squared traces. The previously charged one-axis readings of size $x$ per sector cost an additional $6xB_1$ in cross terms. The additional cross terms against the old nonzero allowance $y$ cost at most $2yB$ for $B=\max_{i>0}B_i$. The separate higher-spin allowance through $.000454$ still fits the linear charge $m$ since $2(x+y+B)+.000454<m$. For example adding any such sector contribution $s$ to a nonnegative $v\le x+y+B$ costs $(2v+s)s\le ms$. Thus
$$
  .01020\ \le\
 P_0+m B_0+6xB_1+2yB+3 B_1^2+3 B_2^2+B_3^2
 \ \le\ .010193552867 < .01020,                                     \tag{13}
$$
a contradiction. The comparison using the record's finer entries is bounded by $.010189143$. This closes the remaining finite-degree test using the earlier estimates, without assuming a norm for the uncomputed part of the operator.

Apply [the six-cube propagation at $.01020$](WILSON_WINDING_MOMENTS.md#7-six-cube-propagation-and-an-endpoint-detail). The two-interval comparison is used until clock 78. At clock 1000 the side is exactly 2000 and the lower rate after the infinite-tail allowance is at least $.02679199$. The direct branches at earlier clocks from 200 have rate at least $.02980042$. In particular
$$
 U(T;\mathbf M)\le e^{-.0267T}\quad
       (T\ge200,\ 6\le M_i\le2T).
$$
For each fixed spatial triple let integer $T$ tend to infinity. Its first excitation gives the second assertion of (1).

### Replay

~~~sh
python3 -B scripts/wilson_routed_squares.py
python3 -B scripts/wilson_parallel_contacts.py --jobs 2
python3 -B scripts/wilson_six_clock.py
~~~

The middle command builds and runs all 1,176 series with a temporary working directory. The other two reproduce the infinite-degree comparison and propagation data. The [24 Lean checks](UnifiedTheory/Audit/WilsonParallelContacts.lean) include (5) given the incidence count, parts of (11)–(12), error inequalities and (13) from the stated caps. Neither the interval programs nor the full analytical chain are formalized. In particular the earlier Haar frame, coverage of the small components, angular and partition estimates and period comparison are mathematical inputs to this result.
