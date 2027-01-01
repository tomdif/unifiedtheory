# A magnetic row estimate in the fourth-power test

25 December 2026 (New York) · Proof for review · [Interval verifier](scripts/wilson_magnetic_rows.py) · [Data](data/wilson_magnetic_rows.json) · [Finite exterior-square and threshold algebra](UnifiedTheory/Audit/WilsonMagneticRows.lean)

## 1. Two improved sufficient bounds

Take $b=1.020$ on the $6^3$ spatial cube. Let $U=U(4;6^3)$ be the sum of fourth powers of the excited eigenvalue ratios of the Wilson transfer, over all electric sectors. The remainders below are uncentered traces in units of $A=H^2/Z_2$.

* $B$ is the [original remainder](WILSON_SQUARE_OPERATOR.md#1-the-fixed-coefficient-implication) after the square products, individual planar rectangles and simple winding cycles of lengths 6, 8 and 10.
* $B'$ is the [smaller remainder](WILSON_DRESSED_RECTANGLES.md#1-scope) after also allowing a planar rectangle or one of those winding cycles times arbitrary compatible square products.

Then, writing $y=U^{1/4}$,
$$
 \begin{split}
       y^2&\le .056187+.016943y+B/1.67219,\\
       y^2&\le .066186+.016943y+B'/1.67219 .                       \tag{1}
 \end{split}
$$
In particular
$$
 \boxed{\displaystyle
 B\le .06672\quad\text{or}\quad B'\le .05000
 \ \Longrightarrow\ U<.01030\ \Longrightarrow\ g_{\rm lattice}\ge .0102 .}
$$
Indeed either hypothesis forces $y^2<.1014889$ by the increasing quadratic on $y\ge\sqrt{.1014889}$. The last implication is the [period calculation](WILSON_WINDING_MOMENTS.md#7-six-cube-propagation-and-an-endpoint-detail) for all spatial sides at least six. There is no initial assumption on the ratio of the first excited eigenvalue to the vacuum.

**Both remainder bounds are open.** The estimates in [Gemini's Wave 110](mass_gap_swarm_20261221/route_e_redteam/AUDIT_WAVE110_OPENAI_202_204_AND_B_TAXONOMY.md) use empirical inputs and omit a rigorous sum of the tail. Equation (1) is an implication on the fixed lattice, with no continuum extrapolation.

## 2. Use the second singular value once more

Use the single-slice magnetic probability $\mu$ and the electric convolution kernel with gauge projection, as in [the transfer feature expansion](../yang_mills_mass_gap/circle/plaquette_gap_20261211/physical/fourlink/path.md#1-the-transfer-and-its-features). Denote its integral operator on $L^2(\mu)$ by $T_\mu$ with eigenvalues $\ell_0\ge \ell_1\ge\cdots\ge0$. These are the eigenvalues of $H$ with the common normalization of the open-slice construction. In particular $\ell_1/\ell_0\le y$, $\lambda=\|A\|=\ell_0^2/Z_2$. The open two-slice inner product on functions is $\langle f,T_\mu g\rangle_\mu/Z_2$.

For a nonzero real $L$ of positive transfer norm let $P$ project away from $T_\mu^{1/2}L$ in the magnetic Hilbert space. Then
$$
 \|P T_\mu^{1/2}f\|^2\le
 \frac{\ell_0\ell_1\|L\|^2\|f\|^2}
      {\langle L,T_\mu L\rangle_\mu}.                              \tag{2}
$$
Multiplication by the denominator gives the determinant of a two-by-two Gram matrix. In an eigenbasis it is the sum of squared minors times $\ell_i\ell_j$ over $i<j$. Bound each product by $\ell_0\ell_1$ and use the Gram identity again. The square summability of coefficients justifies truncation and passage to the limit.

Use $u=I_2(b)/I_1(b)$, $a=2u$, $w=u^4$, $c=1+wa^2$ and the reference function and single-factor coordinates of [the rotation](WILSON_SQUARE_OPERATOR.md#2-a-derivative-counts-all-the-square-factors),
$$
 L(X)=\prod_p\frac{1+aw X_p}{\sqrt c},\qquad
 Z_p(X)=\sqrt w\,\frac{X_p-a}{1+aw X_p},\qquad X_p=\operatorname{Tr}U_p(X).
$$
Let $C_L=\mathbb E_\mu L^2$, $d\nu=L^2d\mu/C_L$. Below we show
$$
 \left\|\big(\mathbb E_\nu Z_pZ_q\big)_{p,q}\right\|\le\beta<.032409,\qquad
 \frac{\beta C_L^2}{\langle L,T_\mu L\rangle_\mu}<.033886.          \tag{3}
$$
Use (2) on $f=L\sum x_p Z_p$ for any unit vector $x$. Divide by $\ell_0^2$ to normalize the projected singleton operator by $\lambda$. This gives an operator bound $.033886y$. This step uses only a magnetic second moment, so no identification of the reference function with the true vacuum is needed.

For the full square-product block, [degree weighting and the Hilbert–Schmidt estimate](WILSON_SQUARE_OPERATOR.md#2-a-derivative-counts-all-the-square-factors) now give cost at most
$$
               \frac{Z'(1)}{2Dg}+.016943y,\qquad g\le\lambda/D .
$$
Here $D=\langle L,T_\mu L\rangle_\mu/Z_2$ and $Z$ is the square interpolation partition. The degree-weighted trace uses $D$ as unit before division by $g$, while the singleton bound in (3) has already been applied in $\lambda$ units. Adding the previously checked costs for either list of polygons gives (1).

## 3. Deleting two magnetic faces

Write $v=\exp(b\chi_1/2)/(2I_1(b)/b)$, $\kappa=2aw$, $b_*=b+2\kappa$. The magnetic law $\nu$ has local weight
$$
 H_*(U)=v(U)(1+aw\chi_1(U))^2,\qquad
 c_*=\int H_* =1+2wa^2+(aw)^2(1+3c_2(b)).
$$
Its character coefficients are nonnegative by the tensor product rule. Deleting one or two specified distinct faces divides the partition function by at least $c_*$ per face.

Here is the argument for two faces at arbitrary positions. Their two planes have a common direction in three dimensions. Use that direction as the transfer direction and divide all crossing weights by $c_*$. In axial gauge the convolution on the transverse links has nonnegative multipliers, with constant multiplier one. A deletion replaces the corresponding convolution by projection onto constants. It decreases the positive tensor product in positive order. Slice gauge projection and the magnetic half weights on either side preserve this order by compression and congruence. Equivalently one may integrate the axial links explicitly by averaging the independent gauge rotations between the slices. This also applies with both deletions at one cut. Denote the ordinary transfer in this direction by $G$ and each modified one by $G_i$. Then $0\preceq G_i\preceq G$. For the six cuts, trace Hölder gives
$$
             |\operatorname{Tr}\prod_{i=1}^6 G_i|
             \le\prod_{i=1}^6(\operatorname{Tr}G_i^6)^{1/6}
             \le\operatorname{Tr}G^6.
$$
The second inequality uses eigenvalue monotonicity separately in each positive operator. All operators here are Hilbert–Schmidt at finite volume. This proves the assertion on restoring the unscaled weights.

The numerator for a nondiagonal entry, after deleting $p,q$ and taking out $w$, inserts
$$
    F^+ =(\chi_1-a)v(1+aw\chi_1)=\sum_{j\ge0} A_j\chi_j
$$
at both. With $\alpha_j$ from [the square calculation](WILSON_TWO_SLICE_SQUARE.md#2-deleting-both-faces-before-taking-an-absolute-value), set $\alpha_0=0$. Then
$$
 A_0=aw\alpha_1,\qquad A_j=\alpha_j+aw(\alpha_{j-1}+\alpha_{j+1})
 \quad(j\ge1).
$$
On the diagonal the one insertion after removing $w$ is $(\chi_1-a)^2v$.

## 4. Magnetic field moments

The following estimates hold under arbitrary deletions of $H_*$ factors. In any conditional integration where a face contains just one of the selected links, the replacement $(1+aw X_p)^2\mapsto e^{2aw X_p}$ changes its Wilson coefficient to $b_*$. For $k$ such replacements the error on the expectation of a unit-bounded observable is at most
$$
                 E_k=\sinh\left(k\kappa^2/(2(1-\kappa))\right).
$$
Indeed the log ratio lies between $-k\kappa^2/(1-\kappa)$ and zero, and one can use the [relative standard deviation bound](WILSON_SQUARE_PRODUCTS.md#a-one-group). For a pair of consecutive links of a common face omit just its two linear factors at cost at most $2\kappa/\sqrt{1-\kappa^2}$, keeping the common Wilson coefficient $b$.

Use $R,P$ for second and fourth moments of the length of the conditional mean of a consecutive pair product, $M,N$ for the corresponding moments of a single link. Here $P$ in this local calculation denotes a scalar. The [complementary pair estimate](WILSON_WINDING_MOMENTS.md#3-iterating-the-pair-estimate) gives, for external three-staple fields of a pair, mean squared length at most $s=3+6R$ and mean signed scalar product at most $h=9\sqrt{RM}$. The latter keeps the complementary pair and only **one** separated single in each of the nine detours. The pure spatial cases are contained in that geometry check. Deletions remove terms and do not introduce conflicts.

Put $\sigma=b_*/b$ and $e=E_6+2\kappa/\sqrt{1-\kappa^2}$. The [radius-four inequalities](WILSON_WINDING_MOMENTS.md#2-local-inputs) apply since $3\sigma<4$. Starting at one iterate
$$
 \begin{split}
 R'&=\left((.07902+\sigma^2(.01060s+.01000h))^{1/2}+e\right)^2,\\
 P'&=\left((.00404+\sigma^2(.00324s+.00315h))^{1/4}+e\right)^4,\\
 Y&=b_*^2(4+12R'),\\
 M'&=\left((.35+.0175(Y-10.321))^{1/2}+E_4\right)^2,\qquad
 N'=\left((.0119Y)^{1/4}+E_4\right)^4.
 \end{split}
$$
All moment errors are applied by Minkowski. After 12 steps $R<.144001$, $P<.024133$, $N<.071909$.

For a side $i$ of a deleted face with its three other staples intact let $S_i$ be the squared length of their sum. Let $T_0$ be the half trace of the product of unit field directions around the face. As in [the transverse variance calculation](WILSON_SQUARE_OPERATOR.md#4-a-transverse-variance-at-the-centers-of-the-detours), for opposite sides $i,j$,
$$
 \mathbb E S_iS_j\le V=9+36R+4(2P+6(P^3 N)^{1/4}+\sqrt{P N}),\qquad
 \mathbb E S_iS_jT_0^2\le V_*=V-3v_* s .
$$
Here $v_*>.39451$ is a lower bound for the variance projected to any three-space of a central link of a staple, computed through field length $4b_*$ with deduction $3E_4$. The verifier checks that the nine mixed terms allow respectively 4, 3 and 2 mutually separated pairs in 2, 6 and 1 cases, filling the other positions by singles. It also checks the independence geometry at the centers. In the subtracted bound use the nonnegative coefficients on the two expected excesses $S_i-3,S_j-3$ before substituting the upper bound $6R$. This gives $V<15.30466$, $V_*<10.73147$.

## 5. The absolute row sum

For $p\ne q$ select $i$ sides of $p$ outside $q$ and $j$ of $q$ outside $p$ so that there is no remaining face interaction between the selected links. The verifier tries all eligible subsets of size at least two and maximizes $i+j$, then $\min(i,j)$. Condition on the other links after deletion. All selected links are independent. Three staples are intact at each of them.

Write $u_*=c_1(3b_*)$, $G=.0119 b_*^2$ and
$$
 W_k=\sum_{l\ge2}(l+1)A_l(c_l(3b_*)/u_*)^k,\quad
 f_k=2A_1+W_k,\quad e_k=A_0+E_{3k}\sum_{l\ge0}(l+1)A_l .
$$
The conditional mean of $F^+$ on a face with $k$ selected sides has modulus at most $e_k+f_k\prod m_i$, with $m_i=c_1(b_*\sqrt{S_i})$. This follows by first making the conditional exponential replacements and using $c_l(x)/c_1(x)\le c_l(3b_*)/u_*$ on each selected side. For $k=4$ retain the signed degree-one term $2A_1 T_0\prod m_i$. When all eight links are selected, Cauchy–Schwarz on the two conditional means and the opposite-side calculation with $m_i^4\le G S_i$ give an entry bound before multiplying by $w/c_*^2$ of
$$
               \left(G(2A_1\sqrt{V_*}+W_4\sqrt V)+e_4\right)^2.
$$
For the other cases set $Q_l=(Gs)^{l/4}$ for $l=2,3$ and $Q_l=u_*^{l-4}Gs$ for $l\ge4$. Ordinary Hölder bounds the expectation of a product of $l$ mean lengths by $Q_l$. Use
$$
     f_if_jQ_{i+j}+f_i e_j Q_i+f_j e_i Q_j+e_i e_j .
$$
All expectations use the actual deleted law outside the indicated conditional integrations.

| Selected sides | Count per row | Bound before $w/c_*^2$ |
|---|---:|---:|
| 4, 4 | 585 | .005913 |
| 3, 4 | 28 | .032284 |
| 3, 3 | 24 | .057744 |
| 2, 2 | 10 | .202429 |

For the diagonal one may bound the degree-$l$ coefficient of the nonnegative insertion by $l+1$ times its constant coefficient $1+3c_2(b)-a^2$. Thus before multiplying by $w/c_*$ use
$$
 (1+3c_2(b)-a^2)\left(1+\sum_{l\ge1}(l+1)^2 c_l(3b_*)^4\right)
    +E_{12}(2+a)^2e^b<1.307055 .
$$
For $F^+$ keep through degree 12 and bound the remaining weighted sum by the tail of $(1+\kappa)(l+1)\alpha_l$ from $l=12$. The checker uses $\alpha_l\le2(l+1)(1+l/b)(b/2)^l/(l+1)!$, increasing the first prefactor $(12+1)^2$ to $14^2$ to cover $1+\kappa$. For the diagonal series use $c_l(x)\le(x/2)^l/(l+1)!$. The first discarded majorant in each case is doubled. The ratios are below one half. The unrounded absolute row sum is at most $.0324085732$, giving the first inequality in (3).

## 6. Controlling the missing terms of the coherent function

The transfer on $L^2(\mu)$ has a positive sum of rank-one terms. Let $L_E$ be the coherent sum restricted to the retained square products, one per support as in §1. Their coefficients in the electric features are a restriction of a unit vector. Hence
$$
       \langle L,T_\mu L\rangle_\mu \ge |\langle L,L_E\rangle_\mu|^2,
       \qquad \langle L,L_E\rangle_\mu/C_L=\mathbb E_\nu (L_E/L).
$$
We give a direct bound for the last expression including possible signs of the traces.

Form the graph whose vertices are squares, with neighbors sharing an edge. It has degree 12. Put $z_p=awX_p$ so $|z_p|\le r=2aw$. For an induced graph $G$ denote the sum of products of weights over independent sets by $I_G$, including the empty set. With $h=.00371$ every insertion ratio satisfies
$$
     \left|I_G/I_{G-p}-1\right|\le |z_p|(1-h)^{-12}\le h.
$$
In fact the difference is $z_p I_{G-N[p]}/I_{G-p}$, where $N[p]$ contains $p$ and its neighbors. Remove the neighbors one at a time and apply induction on the number of vertices. The empty graph starts the induction and positivity of all denominators follows along the way.

Add vertices in any order and divide each insertion ratio by $1+z_p$. Its difference from one has modulus at most
$$
                 K |z_p|\sum_{\substack{q\sim p\\q\ {\rm earlier}}}|z_q|,
       \qquad K=(1-r)^{-1}(1-h)^{-24}.
$$
Indeed subtract one from the product of the inverse insertion ratios for the earlier neighbors by telescoping. The error at $q$ is at most $|z_q|(1-h)^{-13}$ and the remaining at most eleven inverse ratios cost $(1-h)^{-11}$. Each resulting lower factor exceeds zero by $12Kr^2<1$. Their product is bounded below by one minus the sum of the deficits.

For $\mathbb E_\nu X_p^2$ use the diagonal computation of §5 with insertion $X_p^2 H_*(U_p)$, upper constant coefficient $1+3c_2(b)+8aw+16(aw)^2$ and supremum $4(1+r)^2 e^b$, omitting the division by $c_*\ge1$. This gives $\mathbb E_\nu X_p^2<1.681452$. By Cauchy–Schwarz the total expected loss is at most $6\cdot648 K(aw)^2\mathbb E_\nu X_p^2<.0220100$.

For the duplicate supports removed in $L_E$, [the private-corner argument](WILSON_SQUARE_PRODUCTS.md#2-an-enlarged-positive-matrix) gives at most $625\cdot648$ possible five-square witnesses. A union bound on **absolute** products divided by $\prod (1+z_p)$ costs at most
$$
                625\cdot648\, r^5 (1+r)^{643}(1-r)^{-648}<.00001970.
$$
Thus $\mathbb E_\nu L_E/L$ is bounded below by one minus the two losses. This proves the second inequality of (3) and completes (1).

~~~sh
python3 -B scripts/wilson_magnetic_rows.py
~~~

The records agree at 160 and 256 bits. The Lean module checks finite exterior-square algebra, a product estimate and the final scalar implications. It does not formalize the group integration, the interval certificates or the infinite-volume limit.
