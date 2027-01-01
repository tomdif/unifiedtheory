# A centered path estimate for all elementary rectangles

25 December 2026 AST · Proof for review · [Checker](scripts/wilson_rectangle_paths.py) · [Interval record](data/wilson_rectangle_paths.json)

## 1. Statement

Use [the open two-slice Wilson law](WILSON_TWO_SLICE_SQUARE.md) on the spatial $6^3$ cube at $b=1.020$. For an elementary planar $1\times2$ rectangle $r$ write $\chi_r$ for the full fundamental trace and $p,q$ for its two squares. Put $u=I_2(b)/I_1(b)$ and
$$
                 B_r=\chi_r-u(\chi_p+\chi_q)+2u^2.
$$
Then
$$
 \begin{split}
 0\le\mathbb E B_r(X)B_r(Y)&<.006951,\\
 0\le\operatorname{Cov}(\chi_r(X),\chi_r(Y))&<.025575.              \tag{1}
 \end{split}
$$
All higher representations in the Wilson interactions are included. In [the square-product test](WILSON_SQUARE_PRODUCTS.md), the 1296 rectangle coordinates can be removed from the untreated trace at cost at most $.007422$ in the normalized upper bound. With the indicated squares, winding polygons and now these rectangles, the upper contribution to the sum of excited eigenvalues of $H^2$ divided by its largest eigenvalue is **$.092786$**. A sufficient upper bound on the remaining uncentered trace in $H^2/Z_2$ units is $.01455$. This last bound is open. The estimates for the listed terms do not imply the full Wilson gap.

## 2. A matrix expansion before taking absolute values

Use the common link of $p,q$ with a single orientation, and run each of the outer three-link paths in that orientation, closing by the inverse common link. Denote the two resulting holonomies by $U,V$ and write $D_1(U)=U$. Then
$$
 B_r=\operatorname{Tr}\big[(U-uI)(V-uI)^*\big].
$$
For the normalized Wilson density $v(U)=e^{b\operatorname{Tr} U/2}/(2I_1(b)/b)$ expand
$$
 (U-uI)v(U)=\sum_{j\ge1}\mathcal L_j(D_j(U)),
 \qquad c_j=I_{j+1}(b)/I_1(b).
$$
$D_j$ is the unitary representation of dimension $j+1$. The degree-zero term vanishes by the definition of $u$. The Hilbert–Schmidt to Hilbert–Schmidt norms are
$$
 L_j=\max\left\{
    \sqrt{(j+1)/2}\ \alpha_j,\quad
    \sqrt{j(j+1)(j+2)/6}\,(c_{j-1}-c_{j+1})\right\},                 \tag{2}
$$
where $\alpha_j=jc_{j-1}+(j+2)c_{j+1}-2u(j+1)c_j$ is positive as in the square calculation.

To verify this take the partial trace over $V_l$ of $D_1\otimes D_l$ and split into irreducibles. The two contributions to $\mathcal L_j(C)$ are the partial traces of $I_l C I_l^*$ weighted by $(l+1)c_l$, for the isometric embeddings $I_l:V_j\to V_1\otimes V_l$, $l=j-1,j+1$. Subtract $u(j+1)c_j\operatorname{Tr}(C)I$. The map intertwines conjugations. On the scalar subspace use $C=I$, giving output $(j+1)\alpha_j I/2$. On the traceless output test the adjoint on the Pauli matrix $\sigma_3$. The compression of $\sigma_3\otimes I$ to $V_j$ is $J_3^{(j)}/j$ for $l=j-1$ and $-J_3^{(j)}/(j+2)$ for $l=j+1$, with $J_3^{(j)}$ having eigenvalues $j,j-2,\ldots,-j$.

For example these multipliers follow by taking the scalar product of the first vector generator with the total generator. The vector compression is proportional to the total generator since spin one occurs once in the endomorphism space. The multiplier is
$$
 \frac{j(j+2)+3-l(l+2)}{2j(j+2)}
$$
by expanding the square of the total generator. The squared norm of $J_3^{(j)}$ is $j(j+1)(j+2)/3$. This gives (2) since no further output types occur. The verifier independently checks both compression identities in the monomial basis for $1\le j\le14$.

## 3. Conditional products on the two paths

Remove $p,q$ on both layers. The denominator restoring them is at least one by the common spatial seam through their shared edge. Indeed both squares cross this seam, and arbitrary character insertions on either layer have nonnegative integral by the spatial reflection argument. The deleted law is a probability. The original numerator after inserting the four densities is a product of two trace contractions as in §2.

Given everything except the twelve outer links, the six matched pairs on the boundary are independent. Along either path every pair has a field consisting of three spatial staples on each layer, with the same directions available. This is where planarity is used. A bent pair of squares has additional corner interactions joining its two paths.

For one of the paths let $M$ be the conditional expectation of
$$
 [(U_X-uI)v(U_X)]\otimes [(U_Y-uI)v(U_Y)]
$$
in common temporal frames. The other path gives $M'$ and the conditioned numerator is $\operatorname{Tr}(M(M')^*)$. By Cauchy–Schwarz in the exterior law it suffices to bound $\|M\|_{L^2(S_2)}$ for either path. Here $S_s$ is the Schatten $s$ norm, and the outer exponent uses the deleted probability law.

Write $K_{jk}$ for the matched-link matrix $\mathbb E_\nu D_j(g)\otimes D_k(h)$ of [the winding calculation](WILSON_WINDING_MOMENTS.md#2-local-inputs). Before applying $\mathcal L_j\otimes\mathcal L_k$, independence gives the product of three such matrices and fixed unitaries from transport and the common link. Reversals are harmless by taking adjoints. Thus Minkowski and Schatten Hölder, followed by ordinary Hölder in the exterior, give
$$
 \|M\|_{L^2(S_2)}
 \le \sum_{j,k\ge1} L_jL_k
        \max_{\mathrm{side}}\left(\mathbb E^-\operatorname{Tr}|K_{jk}|^6\right)^{1/2}.        \tag{3}
$$
More explicitly the norm for each path product is bounded by the product of three sixth roots of the indicated expectations. The right side involves sixth powers under the actual deleted law.


## 4. Low degrees and a tail

As in [the sixth-power test](WILSON_WINDING_MOMENTS.md#6-verifying-2), denote the squared field lengths by $s,t$ and their signed scalar product by $z$. For the **truncated** normalized matrices with temporal cutoff 6 and radial cutoff 17 we use
$$
 \operatorname{Tr}|\widehat K_{jk}|^6\le10^{-9}
                     (a+b'(s+t)+c'st+d z).
$$

| $j,k$ | $a$ | $b'$ | $c'$ | $d$ |
|---|---:|---:|---:|---:|
| 1,1 | 300000 | 8000 | 231000 | 410000 |
| 1,2 or 2,1 | 8000 | 1350 | 6900 | 14700 |
| 2,2 | 250 | 5 | 435 | 490 |

For each row the checker verifies 418950 positive integer coefficients with degrees $104,104,37$. The trace of the cube of each Gram block is computed by splitting the triple sum into one, two and three distinct indices. Exchange of the two layers gives the reversed row. The [moment bounds](WILSON_WINDING_MOMENTS.md#4-moments-for-a-spatial-link-across-time) give $\mathbb E s,\mathbb E t\le4.0142$, $\mathbb E st\le16.815$, $\mathbb E z\le1.369$. Replacing the matrix by the exact one costs at most $4\cdot10^{-6}((j+1)(k+1))^{1/6}$ on the sixth root by Minkowski and the operator error bound. The resulting sum over $j,k\le2$ in (3) is less than $.07786069$.

For $i=\max(j,k)\ge3$, condition on the other member of a matched pair. The remaining field length is at most $4b$, so $\|K_{jk}\|_{\rm op}\le c_i(4b)$. With $y_j=L_j\sqrt{j+1}$ the rest of (3) is at most
$$
 \sum_{i\ge3} y_i\left(2\sum_{1\le j<i} y_j+y_i\right)c_i(4b)^3
 <.00551170.
$$
The calculation keeps $i\le12$ explicitly. Above that, (2) and the Bessel factorial estimate give $y_j\le4(j+1)^2(b/2)^{j-1}/j!$ with ratio at most $1/2$ in this bound. The tail uses $c_i(4b)\le1$.

In particular $\|M\|_{L^2(S_2)}\le C=.083372379$ by the unrounded check. This proves the first inequality of (1), including its sign by positivity of the open two-layer kernel. The seminorm $\|f\|_{\mathbb P}^2=\mathbb E f(X)f(Y)$ also bounds the squared centered seminorm. From $B_r$ and the single-square estimate the centered norm of $\chi_r$ is at most $C+2u\sqrt{.024481}$, proving the second inequality.

## 5. Combining the blocks

The following step avoids identifying the chosen vacuum with the constant feature. Use the Hilbert space obtained from the open-law seminorm. Let $V$ map the subset coordinates of [the enlarged square matrix](WILSON_SQUARE_PRODUCTS.md#2-an-enlarged-positive-matrix) to the corresponding weighted products in that Hilbert space, so $Q=V^*V$. Use $D,T,\delta,\xi$ as there. Let $P$ project perpendicular to $V\xi/\sqrt D$. Then
$$
        \sum_S\|PV e_S\|^2\le T-D\le\delta D.
$$
Indeed $\|V^*V\xi\|^2\ge D^2$. Restricting to the retained square coordinates only decreases this sum. For the physical Gram matrix $A$ the sum of excited eigenvalues is at most the sum of squared projected lengths of all its feature vectors under **the same** $P$, by the variational principle. Winding terms and all untreated coordinates may be bounded by their unprojected lengths.

Each square belongs to four of the $2m=1296$ planar rectangles, with $m=648$. Put $a_0=\|P1\|$ and $s_0^2=\sum_p u^4\|P\chi_p\|^2$. The root mean square over rectangles of $\|P[u(\chi_p+\chi_q)-2u^2]\|$ is bounded by
$$
 \frac{2}{u\sqrt m}s_0+2u^2 a_0
 \ \le\ \sqrt{\left(\frac{4}{mu^2}+4u^4\right)\delta D}
$$
since $s_0^2+a_0^2\le\delta D$. Adding the $B_r$ bound and multiplying by the electric weight gives the total normalized rectangle cost at most
$$
  \frac{2mu^6}{g}\left(\sqrt{(4/(mu^2)+4u^4)\delta}+C/\sqrt D\right)^2
 \ <\ .007422 ,
$$
where $g$ is the lower bound on $\lambda/D$ in (3) of the square-product proof. Rectangles have unique fundamental cycle contractions and supports distinct from the previous list. The earlier intervals and these inequalities give a combined bound $.092785809$ and a remaining raw allowance exceeding $.01455326$.

~~~sh
python3 -B scripts/wilson_square_products.py
python3 -B scripts/wilson_rectangle_paths.py
~~~

The interval calculations agree at 160 and 256 bits. They provide checks of the inputs and arithmetic. The analytic reductions and the final estimates are arguments for review.

