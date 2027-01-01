# An absolute bound on the high electric degrees of the two-slice trace

25 December 2026 (New York) · Proof for review · [Integer recurrence](scripts/wilson_occupied_tail.cpp) · [Independent tests and summation](scripts/wilson_occupied_tail.py) · [Record](data/wilson_occupied_tail.json)

## 1. Scope

At $b=1.020$ on the spatial $6^3$ torus let $W_k$ be the uncentered trace of the electric degree vector $k$ in $A=H^2/Z_2$, including its full invariant multiplicity. Write $|k|=\sum_e k_e$, so one electric spin $j$ contributes $2j$ to the degree. We obtain
$$
                 \sum_{|k|\ge200} W_k < .000876 .                 \tag{1}
$$
The sum covers all numbers of components and arbitrary winding. No one-component or distinct-edge restriction is used. By [the joint polygon calculation](WILSON_JOINT_POLYGONS.md) it would now suffice to bound just the remaining uncentered trace **below 200** by $.02592$. That estimate is open. In particular the number of configurations below this finite cutoff is still very large.

## 2. Positive walk bound

Use [the two-color estimate](WILSON_ALTERNATING_LINKS.md#3-a-joint-radial-bound-without-a-product-law-assumption) on the four-color periodic graph at the specified coefficient. For the regular degree-five case take
$$
 v=.635,\quad Y=13.065,\quad d=.014,\quad
 Q=(.00781b^2Y)^{1/5}<.638546,\qquad
 u(b)\sqrt Q < w=.19548,\qquad \rho=.683 .
$$
The checker tests the radial inequalities with these parameters, the multiplicity and coloring bounds, and both sums controlling the recursion. In particular the weight $w$ here is a price per traversal in the upper bound, distinct from the bare plaquette coefficient used in the square calculation.

A word is a rooted directed closed walk with no immediate reversals, including across the closing point. For a list of words let $D$ be its set of visited sites. Charge for each visit beyond the first at a site, whether in the same word or in a different word. For $S$ an initially occupied set, define
$$
 F_n(S)=\sum_{\substack{\text{ordered lists of }a\text{ words}\\
                         \text{total length } n}}
  \frac{1}{a!}\prod_{\gamma\text{ in list}}\frac{2}{|\gamma|5^{|\gamma|}}
                \ \rho^{n-|D\setminus S|} .
$$
The empty list has weight one at $n=0$. All lengths are even and positive words have length at least four. By [the strand estimate](WILSON_ALTERNATING_LINKS.md#4-passing-from-the-two-slices-to-walks), **before** dropping the charge for sharing sites,
$$
             \sum_{|k|=n} W_k\le (5w)^n F_n(\emptyset).             \tag{2}
$$
In detail, after the alternating single-link integrations at fixed degree label, use the bound on the squared sum of Haar features by vertex pairings. A visit of multiplicity $m_v$ has factor $2^{m_v}/(m_v+1)!$ before the remaining edge factors are distributed to both ends. Their product is at most $\rho^{m_v-1}$ for $m_v\ge1$ by the cited estimate. Each closed word costs four from the bound on the two traces and carries divisor $2|\gamma|$ from the choice of root and orientation. The strand label factorials cancel. This gives the indicated positive majorant including repetitions. The use of the same visited set across the list is essential.

Let $D_\gamma$ be the sites of one word of length $m$ and $j=m-|D_\gamma\setminus S|$. Mark one traversal in the list and bring its word to the front. This gives the exact recurrence
$$
  n F_n(S)=2\sum_{4\le m\le n}\frac1{5^m}
           \sum_{|\gamma|=m}\rho^j F_{n-m}(S\cup D_\gamma).          \tag{3}
$$
The factor $m$ from the marked position cancels the length denominator and the choice of a word cancels a factor in $a!$. The total charge is unchanged by reordering.

## 3. Passing only the number of occupied sites

For $r=|S|$ and $\rho\le q\le1$ let $C_{m,q}(r)$ be an upper bound on
$$
                  5^{-m}\sum_{|\gamma|=m}q^{m-|D_\gamma\setminus S|}.
$$
We seek bounds $f_n(r)\ge F_n(S)$ valid for **every** set of size $r$. The exact functions decrease under inclusion, so we can take the minimum with all bounds for smaller sizes. Begin with $f_0=1$, $f_2=0$. To bound a summand in (3) let $l=n-m$ and $a=\rho/q$. For fixed $m,q,l$, work backwards from $r=216$ to zero, putting
$$
 B(r)=\min\left(f_l(r),\ \max\big\{a^m f_l(r),\, B(r+1)/a\big\}\right),
          \qquad B(217)=0 .                                       \tag{4}
$$
Then $a^j F_l(S\cup D_\gamma)\le B(r)$. Indeed, (4) bounds $a^{m+r-s} f_l(s)$ for all $r\le s\le\min(216,r+m)$. The first entry of the minimum works by monotonicity. For the second, $s=r$ uses the direct branch and $s>r$ uses the same assertion at $r+1$. We thus may take the minimum over $q$ of $C_{m,q}(r)B(r)$ separately for each $m,r,l$ before summing with multiplier $2/n$. This is a way to use a partial discount while retaining information about how many sites will still be available to the remaining words.

## 4. Bounding a single word

Put $V=216$. Start uniformly on one of $6V$ directed arcs and take one of five allowed steps uniformly at each transition. Returning to the same arc after $m$ transitions, multiplied by $6V$, gives the normalized count $c_m=5^{-m}\#\{\gamma:|\gamma|=m\}$. By translation symmetry the mean $j$ on closed words is at least $mr/V$. The chord of $q^j$ on $[0,m]$ therefore gives
$$
                    C_{m,q}(r)\le c_m(1-(1-q^m)r/V)
$$
in the sense that the right side is admissible. This uses $j=m-|D_\gamma|+|D_\gamma\cap S|$ and uniform translation of the whole visited set.

We also take any $2\le h\le\min(m,20)$. For the first $m-h$ transitions charge $q$ at each hit, including the initial tail and head in the list of charged sites. These $m-h+2$ positions form a sublist of the $m$ visits on a closed word. The exact exponent is at least the number of hits in this sublist. Given the prefix, the probability of returning to the specified arc is bounded by the largest $h$-step transition probability between any two arcs. Thus another admissible bound is
$$
           (6V)\max_{e,f}P^h(e,f)\, A_{m-h,q}(r)
$$
where $A$ bounds the expected discounted prefix from a uniform starting arc. Arc transitivity lets the checker use one row for the maximum and one entry for $c_m$. It takes minima of the available bounds and again uses monotonicity under inclusion. The chord and the open prefix use only nonnegative majorants.

## 5. The affine prefix bound

This is an open-path variant of [the earlier occupied-set recurrence](WILSON_QUADRATIC_VISITS.md). Fix the initial arc with head zero and direction $+e_1$, and let $H$ be its two endpoints. For an occupied set $T\supset H$ of size $s$, bound the expected discount on the next $t$ random transitions from this arc by
$$
                     b_0+\sum_{i\in T\setminus H} b_i.              \tag{5}
$$
Each table has zero slopes on $H$ and can have signed slopes elsewhere. At $t=0$ take constant one. For each of the five new arcs with head $v$ pull the child estimates at $t-1$ back into the current coordinates. Their compulsory sites are $0,v$. The translation and signed permutation in the program are checked to be a bijection with the required action on these endpoints. Here $v\notin H$.

For $s<V$ start with the child at size $s+1$, including the current tail in its constant. This is the branch when $v\notin T$. When $v\in T$ we must instead dominate $q$ times the child at size $s$. Both children have zero slope at $v$. Add to the slope at $v$ the difference of the two constants plus the sum of the $s-3$ largest differences of slopes on sites outside $H\cup\{v\}$, with the first child in the difference being the discounted hit branch. This dominates the difference on every possible hit since there are precisely $s-3$ other free sites in $T$. Skip that operation if $s=2$. For $s=V$ use only the hit branch. Average the five results. Subtracting a common amount from all free slopes and adding $s-2$ times the amount to the constant leaves (5) unchanged. The program uses an integer shift and rounds up the new constant and every slope. We can always replace a whole plane by the constant $q^{(t+s-V)_+}$ since at most $V-s$ arrivals can be new.

It remains to include a uniformly chosen starting arc when the earlier words have occupied an arbitrary $S$ of size $r$. In the coordinates of that arc let $j=|H\cap S|$. Each site belongs to the transformed $S$ with probability $r/V$ by uniform translation, even conditioning on the starting direction. The initial payment is $q^j$. Adding $j$ extra sites to $S\cup H$ in the future prefix can increase the hit count by at most $j$, since only the first discovery of each extra site is affected. Thus the actual discounted prefix with the initial payment is bounded above by the estimate with these extra sites and no initial payment.

For $0<r<V-2$ take the table for size $r+2$. Fill any holes up to that size with the cheapest available free slopes. Since $r-j$ free sites were present, each new slope is at most $b_{(r)}$, the $r$-th smallest of all $V-2$ free slopes. The expected value of (5) is therefore bounded by
$$
               b_0+\frac rV\sum_{i\notin H} b_i+
                        \frac{2r}{V}\max(0,b_{(r)}).                \tag{6}
$$
At $r=0$ use the constant at size two. For $r\ge V-2$ fill all holes and keep the remaining initial payment $q^{r+2-V}$. This proves the required $A_{t,q}(r)$ without an assumption that the actual occupied sites are independent or uniformly distributed.

## 6. Checks and entire tail

The C++ recurrence uses units of $10^{-11}$ for the prefix planes and $10^{-13}$ for the other probabilities and weights. Each quotient is rounded towards positive infinity, including for signed entries in (5). The plane shift is exact. The direct and advance branches of (4) are monotone in their nonnegative arguments. Arithmetic uses checked signed operations and wide products. The 17 choices of $1000q$ run from 683 to 1000. All of (3) through (6) are upper bounds, so the choice affects efficiency only.

Independently, the Python check computes the exact count $5^m c_m$. In a spatial Fourier block the arc transition matrix before division by five is a rank-one matrix minus reversal with phases. If $z_i$ are the six direction phases and $R$ exchanges opposites, it is $\mathbf 1 z^T-R\operatorname{diag}(z)$. Since the phased reversal squares to identity and has three eigenvalues of each sign, the determinant lemma gives characteristic polynomial
$$
                 (x^2-1)^2(x^2-\lambda x+5),\qquad
                  \lambda=\sum_i z_i .
$$
Indeed $z^T\mathbf1=\lambda$ and $z^T R\operatorname{diag}(z)\mathbf1=6$. The possible values of $\lambda$ are sums of three entries from $(2,1,-1,-2,-1,1)$ with multiplicity. Thus the trace is obtained by the integer recurrence on powers of each quadratic pair, initialized by $2,\lambda$. This tests every return count and, by unweighted exponentiation, the entire column $r=216$ of the list recurrence. The initial counts at lengths four and six are $8\cdot648$ and $12\cdot(3888+864+108)$. These also test the empty-set column at those lengths.

For the infinite part let $z=.99$ and $N=280$. The two roots $5,-5$ are simple in the collection of all Fourier blocks and every other root has absolute value at most four, since the other adjacency values have $|\lambda|\le5$. Hence $c_m\le 2+(6V-2)(4/5)^m<3$ for $m>N$. Dropping occupation in the list generating function except for the unavoidable $n-V$ hits gives
$$
  \sum_{n>N}\sum_{|k|=n}W_k\le
   \rho^{-V}(5w\rho/z)^{N+2}
      \exp\left(2\sum_{4\le m\le N}\frac{z^m c_m}{m}
                +\frac{6z^{N+2}}{(N+2)(1-z^2)}\right).
$$
Only even lengths occur. Up to $N$ take the smaller of (2) with the integer bounds and the unweighted coefficient times the elementary occupancy discount. All coefficients up to $N$ in this last step use exact rational arithmetic. The angular and infinite parts are checked at both 160 and 256 bits.

The unweighted generating-function estimate above 280 is less than $5.790\cdot10^{-9}$. Selected full bounds, starting at the indicated degree and **including** the infinite part, are

| Initial degree | Upper trace |
|---:|---:|
| 170 | .0241490 |
| 180 | .0080401 |
| 190 | .0026543 |
| 200 | .00087455 |
| 210 | .00028067 |
| 220 | .00007903 |
| 240 | .000003896 |

~~~sh
python3 -B scripts/wilson_occupied_tail.py
~~~

The **--quick** flag reuses the saved C++ rows and repeats the Fourier, angular and final comparisons. The analytic estimates and the integer recurrence are separate parts of this proof for review. In particular a finite number of remaining degrees does not imply a bound on their sum.

