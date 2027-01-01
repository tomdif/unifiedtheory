# Electric response from counts of removable squares

27 December 2026 (New York) · Proof for review · [Arithmetic](scripts/wilson_grade_response.py) · [Record](data/wilson_grade_response.json)

## 1. What is being varied

Use the [Wilson transfer with two coefficients](WILSON_BESSEL_FIELD_SCORE.md#3-propagation-of-the-second-moment-on-the-six-cube) and spatial periods $6^3$. Fix the spatial coefficient $B=1.020$. For the temporal coefficient $B\le b\le B_+=1.0204$, let $U_i=\operatorname{Tr}(T_{B,b}/\ell)^i-1$ with $\ell$ the top eigenvalue. The exponent on a face is its coefficient times $\operatorname{Tr}(U_p)/2$. The following estimates use the original graph bounds only at $B$:
$$
 \boxed{\quad U_2<.516391,\qquad
      U_4\ge .0085\ \Longrightarrow\
      \frac{1}{4\cdot648}\frac{d}{db}\log U_4<.084929 .\quad}       \tag{1}
$$
The second estimate compares the excited and vacuum responses in one direction of coefficient change. It is a six-cube statement. To apply a permutation-symmetric pressure test one needs to vary the spatial coefficient also.

## 2. Leave any chosen number of removed squares in the trace

At the reference value $b=B$, use the [positive pairing representation](WILSON_ROUTED_SQUARES.md#2-extracting-the-squares-in-a-positive-decomposition) of the two-slice trace on the $SU(2)$ lattice. The contribution $W_k$ of the degree vector $k$ in [the open normalization](WILSON_ALTERNATING_LINKS.md#1-scope-of-the-improvement) is divided by $\lambda=\ell_\mu^2/Z_2$. After the division the full trace is $1+U_2$. The following amounts always include the division. All eight electric flux sectors are retained.

Classify each pairing by the number $m$ of removable circuits of length four, the residual strand count $n=|k|-4m$ and the flux $\sigma$. A removable circuit uses only singly traversed links. It need not be a whole component. Write $F_{n,m,\sigma}$ for this mass. We use the coefficients $E_{n,\sigma}$ and the per-list factor $\rho=1.080704/.967086$ from the [walk and forest estimate](WILSON_ROUTED_SQUARES.md#5-counting-the-attached-squares). In particular $E_{0,0}=1$. The estimate here has **no** requirement of a large component.

For each integer $r\ge0$,
$$
       \sum_{m\ge r}\binom mr F_{n,m,\sigma}
                \le \rho E_{n,\sigma}\,\frac{\theta^r}{r!},
                  \qquad\theta=2.61 .                              \tag{2}
$$
To prove this, distinguish an unordered set of $r$ removable circuits, and strip off only the **undistinguished** removable circuits. The price quotients at their visits in [the removal formula (3)](WILSON_ROUTED_SQUARES.md) are at most one, including at visits to a distinguished circuit. What is left has exactly $r$ removable circuits, as the removed links were all singles. The original pairing and the choice of distinguished circuits are determined by the retained pairing and the stripped subset. Enlarge the stripped subsets to all subsets avoiding the retained links. Their effect is the [dressed expectation and the single factor $\rho$](WILSON_DRESSED_UNITS.md#1-what-the-subset-sum-costs). The empty retained pairing uses the same bound.

Apply [the local estimate (5)–(7)](WILSON_ROUTED_SQUARES.md#4-a-local-estimate-for-the-remaining-pairings) to the retained pairing. Here are the details affected by retaining some removable circuits.

* Permutations of repeated strands still preserve this restriction. Only matches of singles can constitute a removable circuit. Thus the Jensen step respects the classification.
* For a full face with a vertex of at least three distinct links, the allocation of its power of $\beta=1.090420$ to such vertices is unchanged. If all four vertices have two distinct links, all sides have the same multiplicity. Multiplicity at least two is already covered. At multiplicity one this face is an isolated distinguished square. Pay one additional $\beta$ for each distinguished square, which covers all such exceptions.
* After the word bound has been taken, forget the distinguished squares in counting the remaining words. Every other four-step word still shares a link with another remaining word since the distinguished squares use no repeated link. The repeated-link discounts needed for the forest calculation apply with at least the multiplicity used there. All distinguished squares have zero flux.
* Each distinguished square has 648 locations, with its eight descriptions canceled by the root and orientation divisor. The choice of positions among the ordered words splits the list factorial into $r!$ and the factorial of the remaining list. Allow all locations, regardless of overlaps, after taking the bound. This costs
$$
                 648\beta\,(.178532)^4(1+3(.967413)^4)
                          <2.605<\theta
$$
per distinguished square. The other words have exactly the earlier forest majorant. This proves (2).

Since $m\le648/4=162$, the tail of $F$ from $m=j$ onwards at fixed $n,\sigma$ is at most $\rho E_{n,\sigma}p_j$ with
$$
 p_j=\min_{0\le r\le j}\frac{\theta^r (j-r)!}{j!},\qquad p_{163}=0 .
$$
Indeed $\binom mr\ge\binom jr$ in that tail. For $0\le j\le162$ the choice $r=\max(j-2,0)$ minimizes the expression. These are upper bounds, with no probabilistic independence assertion about the circuits.


## 3. Propagate the trace in the electric coefficient only

Put $z=(B_+/B)^2$. For a nonnegative increasing function $g$ of the total degree $N$, define
$$
       M_\sigma(g)=\sum_{n,m} F_{n,m,\sigma}\,z^{n+4m}g(n+4m).
$$
By summation by parts, the contribution at $n$ is bounded by
$$
   \rho E_{n,\sigma}\sum_{j=0}^{162}(p_j-p_{j+1})\,
                  z^{n+4j}g(n+4j).
$$
For $g_c(N)=(N-c)_+$, write $H_{c,\sigma}=M_\sigma(g_c)$. With one column for a **single** sector of each Hamming weight, the upper estimates are

| $c$ | zero | one | two | three |
|---:|---:|---:|---:|---:|
| 48 | .648737 | .252110 | .117505 | .063758 |
| 64 | .072943 | .043358 | .027894 | .019154 |
| 72 | .024819 | .017126 | .012410 | .009364 |

For $n\ge300$ we use [the all-order generating bound](WILSON_ROUTED_SQUARES.md#6-infinite-part-and-test) of $81$ at $1.075$ on the forest coefficients before finite rounding. Charge $\rho\cdot81\cdot948z^{948}/1.075^{300}$ to each column, since $(n+648)z^{n+648}/1.075^n$ is decreasing there. The record uses the unrounded estimates through 298 with the specified upward integer rounding.

Here is the connection of these quantities to the excited states. For $T_{B,b}$ let $R_i=\ell_i/\ell$ include the vacuum and let $\nu_i$ be the [electric distribution of an eigenstate](WILSON_BESSEL_FIELD_SCORE.md#4-use-the-same-state-at-a-different-electric-coefficient). Then
$$
 \sum_{i\in\sigma} R_i^2\mathbb E_{\nu_i}g(N)
   \le M_\sigma(g).                                                 \tag{3}
$$
Indeed write $T=\sum_k d_k T_k$, $T_k=M_B P_{\rm g}\Pi_k M_B$, $d_k=\prod_e c_{k_e}(b)$, $c_j=I_{j+1}/I_1$. In the indicated sum each joint pair $k,l$ costs
$$
        \ell^{-2} d_k d_l\,\operatorname{Tr}(T_k T_l)g(|k|).
$$
This follows by insertion of the spectral resolution into the other factor of $T$. The vacuum eigenfunction is invariant under center flips by strict positivity and simplicity. Spatial face weights preserve the flux, so both labels in any nonzero term have the indicated flux. The weights are nonnegative by positivity of each operator, symmetric before the reading $g$, and at $B$ summing over $l$ gives $W_k/\lambda$ before that reading. Monotonicity in $b$ of the coefficients implies $\ell(B,b)\ge\ell(B,B)$. By the Bessel derivative $(\log c_j)'\le j/b$ we have $d_k(b)/d_k(B)\le z^{|k|/2}$. For $n,l$ now denoting two degrees,
$$
          z^{(n+l)/2}(g(n)+g(l))
                  \le z^n g(n)+z^l g(l).
$$
This is arithmetic-geometric mean followed by the common ordering of the two pairs. Symmetrizing proves (3). All sums with unbounded readings follow by increasing cutoffs and the displayed finite majorants.

For $V_\sigma(b)=\sum_{i\in\sigma}R_i^2$, the same argument with the constant reading and
$z^N\le z^c+(1-1/z)z^N(N-c)_+$ gives
$$
       V_\sigma(b)\le z^c V_\sigma(B)+(1-1/z)H_{c,\sigma}.
$$
At $B$ use $1+U_2<1.459$ from [the trace comparison](WILSON_BESSEL_FIELD_SCORE.md#1-two-uses-of-the-center-estimate). The [flux bounds](WILSON_PARALLEL_CONTACTS.md#8-the-fourth-moment-and-propagation) apply without compression loss on the nonzero sectors since the removed column is neutral. These sectors have an individual bound $.001015+.004350+.005565+.000454=.011384$ and a total bound
$$
  3(.001015+.004350+.001360)+.000560+.005565+.000454=.026754 .
$$
With $c=48$ for the full sum and $64$ on nonzero sectors, the resulting upper bounds are
$$
     1+U_2<1.516391,\qquad \max_{\sigma\ne0}V_\sigma<v=.012004,\qquad
                 \sum_{\sigma\ne0}V_\sigma<t=.028314.
$$


## 4. A fourth moment costs fewer degrees

Use the weight $R_i^4/U_4$ on the excited states for an overbar. Assume $U_4\ge F>0$. Since any excited $R_i^2\le\sqrt{U_4}$, in the neutral sector pay up to 48 on every state and estimate the remainder using (3). On nonzero sectors pay up to 72 instead, and use $R_i^2\le V_\sigma$. Thus
$$
  \overline{\mathbb E_{\nu_i}N}
  \le 48+\frac{H_{48,0}}{\sqrt F}
           +\frac{v}{F}\left(24t+\sum_{\sigma\ne0}H_{72,\sigma}\right).
$$
The term $24vt$ uses $\sum_{\sigma\ne0}\sum_{i\in\sigma}R_i^4\le\sum_{\sigma\ne0}V_\sigma^2\le vt$. By differentiation of the trace, the normalized slope in (1) is bounded above by this mean divided by $648B$, since the subtracted vacuum response is nonnegative. The exact interval calculation uses the upper enclosures for $v,t,H$ before rounding them for display.

| $F$ | Mean degree up | Slope up |
|---:|---:|---:|
| .0073 | 56.871364 | .086044 |
| .0080 | 56.419705 | .085361 |
| .0085 | 56.134522 | .084929 |
| .0087 | 56.027931 | .084768 |
| .0095 | 55.638305 | .084179 |

~~~sh
python3 -B scripts/wilson_grade_response.py
~~~

This checks the new sums at 160 and 256 bits, recomputes the four-column exponential from the saved logarithm up to degree 298, and regenerates the walk input through degree 14 and the all-order bound. It relies on the remaining [walk coefficients](data/wilson_routed_squares.json) and preceding analytic estimates. It does not by itself give an isotropic mass gap.

