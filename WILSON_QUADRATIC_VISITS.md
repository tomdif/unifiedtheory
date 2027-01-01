# Quadratic bounds for two marked arcs

25 December 2026 AST · Proof for review · [Integer recurrence](scripts/wilson_quadratic_visits.cpp) · [Common graph](scripts/wilson_visit_graph.hpp) · [Finite algebra in Lean](UnifiedTheory/Audit/WilsonQuadraticVisits.lean) · [Transfer proof](WILSON_EXTERIOR_TRANSFER.md)

## 1. The return problem

Consider the nonreversing walk on incoming arcs of the cubic torus of side ten, with five equiprobable transitions. Project sites to the torus of side five when testing membership in a seen set. Fix the terminal arc from $(-1,0,0)$ to the origin. At a current arc $g$ let $M_g$ consist of the projected endpoints of the terminal and current arcs, counting coincidences once. Let $S\supset M_g$ be the current seen set of size $r$.

For $n$ remaining steps, multiply the return indicator by $\rho=17/25$ for each arrival at an already seen site amongst the first $(n-J)_+$ arrivals. Add each arrival to the seen set. Write $V_n(g,S)$ for this expected product, with $J\ge2$. At $n\le J$ it is just an ordinary transition probability. At larger $n$, for each of the five possible new arcs $g'$ with projected arrival $v$, the contribution before division by five is
$$
 \begin{cases}
 \rho V_{n-1}(g',S)&v\in S,\\
 V_{n-1}(g',S\cup\{v\})&v\notin S .
 \end{cases}                                                       \tag{1}
$$
The child set contains $M_{g'}$. The function decreases under inclusion of $S$, as follows by using the same trajectory for both sets. Thus $V_n(g,M_g)$ is an upper bound for larger seen sets at the same arc.

The quantity for two specified arcs is $V_n(g,M_g)$ at $J=2$. The [two-mark rule](WILSON_MARKED_PAIRS.md#3-computing-the-marked-sums) accounts separately for endpoint coincidences between the two pieces of a closed walk. Increasing $J$ only omits factors at most one. The affine recurrence now also runs for arbitrary starting arcs with $J=5,7,9,12$ through lengths $90,104,123,143$ respectively. It retains the two extra size layers needed for four distinct endpoint sites. Take minima separately for every starting arc and length before multiplying or summing. This is legitimate because all bounds dominate the same return function at $J=2$. One may still use the additional [one-mark closing lengths](WILSON_SHARED_SITES.md#4-the-return-counts-and-two-marks) at the root, and the rotation bounds after averaging the unmarked word over its roots.

## 2. Majorizing a branch by a quadratic polynomial

For each triple $(n,g,r)$ use a constant $a$, vector $x$ and symmetric zero-diagonal matrix $Q$, all rows on $M_g$ zero and $x_i=0$ there. Write $T=S\setminus M_g$, $m=r-|M_g|$ and
$$
 p(T)=a+\sum_{i\in T}x_i+\frac12\sum_{i\in T}\sum_{j\in T\setminus\{i\}}Q_{ij}.
$$
We require $V_n(g,S)\le p(T)$ simultaneously for all $m$-subsets of the free sites. Coefficients may have either sign.

For each transition pull the child arrays back by the symmetry used to store the child. For any child polynomial absorb $M_g$ by adding all its linear and unordered pair terms to the constant, and the sum of its cross terms with each free site to that site's linear coefficient. Both child polynomials have zero row and linear coefficient at $v$ because the arrival is mandatory in the child. The fresh polynomial $F$ of size $r+1$ can therefore be evaluated on $T$ when $v\notin T$. Denote the size-$r$ polynomial by $H$. If $v\in M_g$, just use $\rho H$.

Otherwise start with $F$. When $v\in T$ we must add at least the difference $\rho H-F$ evaluated on $T\setminus\{v\}$. Write the coefficient differences as $(\delta a,\delta x,\delta Q)$. Add $\delta a$ to the coefficient of $v$. At $m\ge2$ add to each unordered pair $vi$
$$
 \delta x_i+\tfrac12 B_i,\qquad
 B_i=\text{sum of the largest }m-2\text{ entries among }
 \{\delta Q_{ij}:j\notin M_g\cup\{i,v\}\}.
$$
For $m=2$ the sum is zero. If $m=1$ there is no pair to update and for $m=0$ no correction at all. The update vanishes on a miss. On a hit each selected row $i\in T\setminus\{v\}$ has exactly $m-2$ contributing columns, hence row sum at most $B_i$. Summing the row bounds with factor $1/2$ proves the needed majorization, including when some row sums are negative. This is the only approximate part of the branch reduction before integer rounding. The Lean lemmas `hit_correction` and `switch_on_hit` prove the two additions given the row bounds.

## 3. Centering, storage and the induction

Sum the five majorants and divide by five. The implementation carries a common denominator $125=5\cdot25$ and scale $10^{15}$. Before division it may shift
$$
 Q_{ij}\longleftarrow Q_{ij}-d_i-d_j\quad(i\ne j),\qquad
 x_i\longleftarrow x_i+(m-1)d_i,\qquad
 x_i\longleftarrow x_i-t,\qquad a\longleftarrow a+mt.
$$
These identities hold for any choices, since a selected site occurs in $m-1$ unordered pairs. The code uses integer approximations of row means to control the spread of later differences. Rounding the choices themselves is harmless. It rounds the new constant, linear and quadratic coefficients **up** after division. To save memory it stores the upper triangle on a grid with integer spacing
$$
 g=\max(1,\lceil\max |Q_{ij}|/(2^{31}-1)\rceil).
$$
Each pair value becomes $g\lceil Q_{ij}/g\rceil$. This too is an upper bound even for negative entries. All arrays start with zero coefficients for mandatory coordinates. The arithmetic checks use signed integer overflow traps and range assertions before narrowing. Signed ceiling uses truncation toward zero on nonpositive numerators.

At fixed $n,g$ first use the rounded ordinary transition probability as a constant upper bound. At $r=|M_g|$ the active set $T$ is empty, so one may reduce the constant cap to the smaller of that probability and the new $a$. For larger $r$ replacing any entire polynomial by this constant is safe by monotonicity of $V_n$. In particular the code can choose the cap whenever $a$ is large, independently of the signs of the other coefficients.

The eight signed permutations fixing the directed first axis reduce the 6000 lifted arcs to 1020 representatives. On every transition the transformed arrival is checked to be mandatory. The lifted graph is bipartite, so each layer uses at most 510 representatives of the correct parity. Process $r$ in increasing order, using just the preceding layer at $r$ and $r+1$. For lengths up to $L$, $(n,r)$ with $r\le L+4-n$ suffices for the induction because initial sets have size at most four. Impossible smaller sets are never needed by a valid parent. Only the first $60$ lengths at $J=2$ use quadratic majorants here, with the first two probabilities supplied exactly. The affine and plain bounds still apply throughout the rest of the [shared-site proof](WILSON_SHARED_SITES.md).

## 4. Checks

The replay generates every table from source, checks the original one-mark table byte for byte, and compares the short returns with the separate direct enumeration. Through length nine the difference of the normalized single-arc bound and the exact count is below $10^{-10}$ in each winding sector. At length ten the neutral difference is about $8.03\cdot10^{-9}$. The transfer estimate uses the direct short sums through length twelve. The comparisons also test two distinct marks and the ordered angular marks including coincident links. The executable proof checks the integer sums. The Lean file covers finite algebraic steps and does not model the compiled recurrence.

