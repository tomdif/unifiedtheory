# A two-square operator bound in one magnetic slice

25 December 2026 (New York) · Proof for review · [Geometry](scripts/wilson_magnetic_contacts.cpp) · [Interval verifier](scripts/wilson_magnetic_pairs.py) · [Record](data/wilson_magnetic_pairs.json) · [Finite algebra](UnifiedTheory/Audit/WilsonMagneticDegrees.lean)

On the $6^3$ magnetic slice at $b=1.020$ use the notation of [the one-square calculation](WILSON_MAGNETIC_ROWS.md), in particular
$$
 \nu\propto\prod_p H_*(U_p),\quad H_*=v(1+aw\chi_1)^2,\qquad
 Z_p=\sqrt w\,\frac{X_p-a}{1+aw X_p},\qquad X_p=\operatorname{Tr}U_p ,
$$
with $v=\exp(b\chi_1/2)/(2I_1(b)/b)$, $u=I_2(b)/I_1(b)$, $a=2u$, $w=u^4$. Write $z_S=\prod_{p\in S}Z_p$. Then
$$
 \boxed{\displaystyle
  \left\|(\mathbb E_\nu z_S z_T)_{|S|=|T|=2}\right\| < .0096 .}      \tag{1}
$$
There are 209628 columns, including **all** distinct pairs even with overlapping links. This is an uncentered second moment. The bound is used in [the higher-degree estimate](WILSON_MAGNETIC_DEGREES.md).

## 1. Removing up to four faces

Let $J=S\cup T$ have size $n=2,3,4$. Remove its $n$ interactions from $\nu$. Take out a factor $w^2$ from the numerator. On each face occurring once insert $F^+=(\chi_1-a)(1+aw\chi_1)v$, and on each repeated face insert $h=(\chi_1-a)^2v$. All estimates of the numerator below use the deleted probability.

The full partition divided by the deleted partition is at least $.94^{n-2}$. For the last two restorations together use the common-axis transfer proof of [the one-square calculation §3](WILSON_MAGNETIC_ROWS.md#3-deleting-two-magnetic-faces), giving at least $c_*^2>1$. For any earlier restoration condition on everything except the four sides of the face being restored. After its removal, no other interaction couples two of its sides. Each has at most three active staples. Use $\kappa=2aw$, $b_*=b+2\kappa$, $U_*=c_1(3b_*)<.577$ and $E_j=\sinh(j\kappa^2/(2(1-\kappa)))$ as in [§4 there](WILSON_MAGNETIC_ROWS.md#4-magnetic-field-moments). With $m_i=c_1(b_*\sqrt{S_i})$ for the squared staple sum $S_i$ on each side,
$$
     \mathbb E m_i^4\le .0119 b_*^2 (3+6R)<.0486 .
$$
This remains true with fewer staples. For a character expansion $f=\sum f_l\chi_l$ define
$$
   N(f)=\sum_{l\ge0}(l+1)|f_l|,\qquad
   A_j(f)=\sum_{l\ge1}(l+1)|f_l|[c_l(3b_*)/U_*]^j.
$$
Integrating the four sides after the exponential replacement bounds the nonconstant terms in modulus by $A_4(H_*)\prod m_i$. By Hölder the expectation for a restoration is at least
$$
                  c_*-.0486 A_4(H_*)-E_{12}N(H_*)>.95294 .
$$
In particular we do not impose a common transverse axis for all four deletions.

## 2. Conditional choices and moment rules

On each face in $J$ choose some of its sides. No chosen link belongs to another member of $J$. Between different faces require that no two chosen links lie on a common plaquette. Within one face the only common plaquette for two chosen links has already been deleted. Conditional integration over **all** chosen links therefore factors. Each chosen side has the other three staples intact. The conditional means for the different insertions can still be correlated through the exterior.

With $j$ sides chosen on a face occurring once, an upper bound on the modulus of its conditional mean is $A_j(F^+)\prod m_i+.002$ when $j>0$. Indeed the constant coefficient plus $E_{12}N(F^+)$ is below $.002$. With no side chosen just use $N(F^+)$. For a repeated face bound the conditional mean by its constant plus $\sum_{l\ge1}(l+1)|h_l| c_l(3b_*)^j+E_{3j}N(h)$, or $N(h)$ for no selected link. The following constants are rounded upwards and used directly.

| $j$ | 0 | 1 | 2 | 3 | 4 |
|---|---:|---:|---:|---:|---:|
| Single, coefficient of the product | 3.810 | 2.433 | 2.036 | 1.881 | 1.817 |
| Repeated, entire bound | 5.800 | 1.650 | 1.056 | .929 | .898 |

The verifier forms coefficients through degree 12 by the character product rule. For the remaining weighted sum it uses seven times the tail of $v$ from degree 11, since both multiplications by a degree-one character together can shift by at most two and the absolute dimension-weighted coefficients of the multiplying polynomials sum to at most seven. For $A_j$ the omitted ratios are at most one. The Bessel factorial estimate with twice the first tail term suffices.

Let $l$ be the degree of a monomial in the mean lengths. Use
$$
 Q_l=\begin{cases}
 .0486^{l/4} & l\le4,\\
 .0486\cdot .577^{l-4} & l>4 .
 \end{cases}
$$
Hölder and the uniform maximum give the bound $Q_l$ on its expectation. We can also reserve up to two single insertions with all four sides chosen. The squared $L^2$ norm of each corresponding conditional mean is at most $.005913$ by [the transverse estimate and its aggregation](WILSON_MAGNETIC_ROWS.md#5-the-absolute-row-sum). The same proof works here. The other deletions do not remove any of the twelve required staples at this face, and all exterior estimates allow arbitrary deletions elsewhere. Conditional independence of the chosen links gives the same conditional mean as when only those four sides are integrated.

After reserving $j'=0,1,2$ such insertions, expand the remaining nonnegative bounds. A monomial of degree $l$ now costs respectively
$$
          Q_l,\qquad \sqrt{.005913\,Q_{2l}},\qquad
                   .005913\cdot .577^l .
$$
This follows by Cauchy–Schwarz. Take the least of the applicable costs **after** summing the monomials for each choice of $j'$. No independent distribution of external fields is assumed.

## 3. A finite weighted row calculation

Classify a pair of distinct faces by its neighbors. Count on either face how many of its sides share any plaquette with a side of the other face, counting coincidences.

* For edge-disjoint faces use classes $0,1,2,3$ for respectively $0,1,2,4$ affected sides.
* For faces sharing a link exclude that link on both faces. Class 2 has zero remaining cross contacts and class 3 has two.

The geometry verifier tests symmetry of this classification and the class counts $585,28,24,10$ from every root. The cubic space group is transitive on single faces. Fix the first face and use each of the other 647 faces as the second in turn. For each of these rows try every unordered column pair. The counts of $n=2,3,4$ in each row are $1,1292,208335$.

For a configuration discard shared sides and branch on a conflict by discarding one endpoint or the other. The selection maximizes an integer score preferring large sets with sides spread over the participating faces. Optimality is unnecessary. The verifier rechecks each winning set directly against the edge data before reducing to the histogram of selected side counts. In the special case with no possible conflicts it takes all sixteen sides. There are 79 distinct insertion prices across the histograms.

The following matrix bounds the sum of absolute entries to column class $j$ from a row of class $i$, in units $10^{-10}$. The maximum over rows is taken separately in each column.
$$
 \begin{pmatrix}
 23337481&2604643&3458616&3578229\\
 35952137&4611813&6934031&7607191\\
 67959079&9355672&14943634&18526491\\
 170803463&21060300&41236315&69015056
 \end{pmatrix}.
$$
Use positive weights $(100,195,441,1462)$. Multiplication and division by the row weight gives the four upper bounds $.0095982740,.0095764812,.0095909607,.0095945508$. This bounds the spectral radius by diagonal similarity and the maximum absolute row sum. The original matrix is symmetric, proving (1).

~~~sh
python3 -B scripts/wilson_magnetic_pairs.py
~~~

The C++ search uses integers and is compiled in a temporary directory with assertions enabled. The Python replay uses 160 and 256 bits for the insertion estimates, rounds prices up to integers and checks the final record. The Lean file verifies the four row multiplications, given the matrix. The geometry and analytic estimates are independent parts of the argument.
