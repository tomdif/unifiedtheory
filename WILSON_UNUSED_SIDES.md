# Using the remaining sides of a deleted magnetic face

26 December 2026 (New York) · Proof for review · [Verifier](scripts/wilson_unused_sides.py) · [Interval record](data/wilson_unused_sides.json) · [Scalar checks](UnifiedTheory/Audit/WilsonUnusedSides.lean)

## 1. Combining the last two graph estimates

Fix $b=1.020$ on the spatial $6^3$ torus for Wilson $SU(2)$. Use the [staple product test](WILSON_STAPLE_PRODUCTS.md) with [the connected branching directions](WILSON_BRANCH_TRACE.md) and then [the polygon collections](WILSON_POLYGON_INSERTIONS.md). Keep previous choices first as in those calculations. Write $B_{\rm mixed}$ for the uncentered trace of the remaining electric features in **raw** units of $A=H^2/Z_2$. Then
$$
  \boxed{ B_{\rm mixed}(|k|<200)\le .01094\quad\Longrightarrow\quad
    U(4;6^3)<.01030\quad\Longrightarrow\quad g_{\rm lattice}\ge .0102.}
$$
The first hypothesis is **open**. The last implication holds on spatial rectangles of sides at least six by [the period estimate](WILSON_WINDING_MOMENTS.md#7-six-cube-propagation-and-an-endpoint-detail). The proof gains room by improving the one-slice magnetic norms for one and two squares to
$$
                 \beta_1\le .012232563,\qquad \beta_2\le .000719680 .
$$
No improvement in the polygon prices or high-degree cutoff is assumed.

For clarity, remove the vertex-connected components which are isolated fundamental squares. The new complement can be confined to the following two classes, with all later selections still kept if applicable.

* The remaining graph is connected with a branching or repeated link structure and total strand degree at least 20.
* The remaining graph has several components, at least one having a site of strand valence greater than two.

Indeed if all sites have strand valence two, then every occupied link is fundamental by the vertex condition, and the connected components are simple cycles. The odd periods that could allow odd cycle lengths are absent here. The empty set and products only of isolated squares have already been handled. In the connected case a vertex of higher valence forces a repeated vertex on the routing used in the branch count. The common normalization of that count and of the polygon insertion bound is already relative to $\lambda$. In particular a sufficient normalized remainder bound here is $.00654$.

## 2. Conditional moments on fewer than four selected sides

Keep the [previous notation and moment bounds](WILSON_STAPLE_PRODUCTS.md#2-products-around-one-deleted-face). Put
$$
 v=e^{bX/2}/(2I_1(b)/b),\quad X=\chi_1,\quad
 a=2u,\quad w=u^4,\quad t=aw,\quad
 H_*=v(1+tX)^2,\quad B=b+4t,\quad c_j(x)=I_{j+1}(x)/I_1(x).
$$
The law $\nu$ has face weights $H_*$. For a singly occurring face in a magnetic Gram entry delete that face and keep the insertion $F=(X-a)(1+tX)v$. Delete the other prescribed faces as in the [two-square calculation](WILSON_MAGNETIC_PAIRS.md). Select $k$ sides on this face, each with its three other staples intact, and impose the usual absence of retained interactions joining selected links. For now $0\le k<4$.

For each selected side $i$ let $S_i$ be the squared norm of the sum of its three detours and $m_i=c_1(B\sqrt{S_i})$. Use the exponential replacement and its error
$$
 E_j=\sinh\big(j(2t)^2/(2(1-2t))\big).
$$
For the character coefficients $F_j$ of $F$ use the exact products in the [pair verifier](scripts/wilson_magnetic_pairs.py). The error of the replacement of the $3k$ staple weights is at most $3.810 E_{3k}$. Including the constant term and the dimension-weighted tail beyond degree 12, we can use
$$
 e=|F_0|+3.810 E_{12}+14\cdot12^2(b/2)^{11}/12! < .002 .
$$
This also works with $k=0$. For $1\le j\le12$ the term in the conditional integral after replacement is
$$
 F_j\left(\prod_{i=1}^k c_j(B\sqrt{S_i})\right)\chi_j(Q).
$$
Here $Q$ is the ordered product around the square with the chosen links replaced by field directions. Inversion simply inverts the direction. Use any fixed direction at zero. Take out $\prod_i m_i$. The remaining scalar coefficients in absolute value are at most those of
$$
           P_k=\sum_{j=1}^{12}|F_j|
                  \left(\frac{c_j(3B)}{c_1(3B)}\right)^k \chi_j
$$
by monotonicity of the successive ratios.

For the norm of **this one conditional insertion** we can now integrate all $4-k$ other sides under the deleted law. Indeed the function obtained by integration of the chosen links belongs to the exterior of the full selection. Its moment under the marginal is its moment under the full deleted probability. Condition there on all links off this square. No second face of the torus can contain two of its sides. The directions and scalar coefficients above are fixed and the other sides are conditionally independent. Each has at most three staples, with mean matrix in degree $j$ of norm at most $c_j(3B)+E_3$. This argument does not require independence between different insertions.

Let $p_j$ denote the character coefficients of $P_k^\ell$, $\ell=2,4$. The product rule has nonnegative integer entries. The absolute coefficients of the actual polynomial raised to this power are thus bounded by $p_j$ even though the polynomial itself is signed. The angular part of its $\ell$-th moment is bounded by
$$
                  V_{\ell,k}=p_0+\sum_{j>0}(j+1)p_j(c_j(3B)+E_3)^{4-k}.       \tag{1}
$$
Write $h_\ell(S)=a_\ell+d_\ell S$, with $(a_2,d_2)=(.04970,.0364)$ and $(a_4,d_4)=(0,.01229)$. By the [mixed moments](WILSON_STAPLE_PRODUCTS.md#3-a-subtraction-for-all-four-choices-of-degree),
$$
 m_i^\ell\le h_\ell(S_i),\qquad
 \mathbb E\prod_{i=1}^k h_\ell(S_i)\le
 R_{\ell,k}=\sum_{j=0}^k\binom kj a_\ell^{k-j}d_\ell^j M_j .
$$
Consequently $f_{\ell,k}=e+(V_{\ell,k}R_{\ell,k})^{1/\ell}$ bounds the norm of the integrated insertion, including the case of no selected side.


## 3. Four selected sides and the adjoint matrix

When $k=4$ the remaining randomness is in the fields themselves. Extend the adjoint matrix to every quaternion by
$$
             D(q)x=q x q^*,\qquad x\in\operatorname{Im}\mathbb H .
$$
Its norm is $|q|^2$. Let $H_i$ be the sum of the three detours at side $i$, oriented in the product direction. Write $O_i=D(\widehat H_i)$, using an arbitrary fixed unit direction when the sum vanishes. For the half trace $T$ of the product of the four directions,
$$
 |T|^\ell\le T^2=\tfrac14(1+\operatorname{Tr}\prod_i O_i),\qquad
 h_\ell(S_i)O_i=a_\ell O_i+d_\ell D(H_i) .
$$
Apply the first inequality before expanding the product. Because the left hand side is nonnegative, one can first majorize $\prod m_i^\ell$ by $\prod h_\ell(S_i)$, even if the adjoint trace by itself is negative.

There are seven choices per side in the matrix expansion. The term $a_\ell O_i$ remains intact. In $D(H_i)$ there are three individual detour matrices and three symmetric bilinear terms
$$
          x\mapsto U x V^*+V x U^*
$$
of norm at most $2|U||V|$. In each of the $7^4$ terms mark links as unavailable if they occur in any intact direction or in two of the displayed detours. For a bilinear term one can choose a single link or consecutive pair per detour. For an individual adjoint term one can choose a single link only. Either choice can be omitted. Impose again that no face connects two different chosen groups. As in the [mixed product argument](WILSON_STAPLE_PRODUCTS.md#2-products-around-one-deleted-face), integration of all these groups factors conditionally. This time it is real multilinearity in the two inputs of each bilinear term that allows replacing each by its mean, and the individual terms use degree-two means. Ordered inversions cause no problem, since $D(q^*)=D(q)^T$.

For a fundamental single and pair use the uniform and fourth-moment estimates of the mixed product argument. For the adjoint single use
$$
 H=c_2(4B)+E_4,\qquad
 A=\big(.00092 B^2(4+12R)\big)^{1/4}+E_4
$$
for the uniform bound and $L^4$ norm, respectively, with $R$ the [squared pair estimate](WILSON_MAGNETIC_ROWS.md#4-magnetic-field-moments). The conditional field of the exponential reference has squared-length expectation at most $B^2(4+12R)$. Also $c_2(x)^4\le.00092x^2$ up to $4B$, checked on 1024 intervals by monotonicity with $c_2(x)\le x^2/24$ on the first. Minkowski gives $A$. Use $L^4$ norms for up to four groups by Hölder and the uniform estimates on the rest. Multiply by two per bilinear term and by three for the trace.

Before the trace factor three, group these bounds by the number $j$ of sides using the $D(H_i)$ expansion. The following sums $G_j$ include the choices of those sides, but omit $a_\ell^{4-j}d_\ell^j$.

| $j$ | 0 | 1 | 2 | 3 | 4 |
|---|---:|---:|---:|---:|---:|
| $G_j$ upper bound | 1 | 8.687709 | 43.310626 | 88.215178 | 84.952298 |

Hence
$$
 \mathbb E |T|^\ell\prod_i m_i^\ell\le Q_{\ell,4}
      =\tfrac14\left(R_{\ell,4}+3\sum_{j=0}^4 a_\ell^{4-j}d_\ell^jG_j\right).
$$
Keep the leading coefficient $1.767$ from the [four-side calculation](WILSON_STAPLE_PRODUCTS.md#4-applying-the-norms-to-the-magnetic-columns). The remaining absolute coefficient is at most $.050$. Thus we use
$$
              f_{\ell,4}=.002+1.767 Q_{\ell,4}^{1/\ell}+.050R_{\ell,4}^{1/\ell}.
$$

## 4. Resulting magnetic norms

Here are rounded upper norms from (1) and §3. Calculations use the unrounded intervals in the verifier.

| $\ell$ | $k=0$ | 1 | 2 | 3 | 4 |
|---:|---:|---:|---:|---:|---:|
| 2 | 1.103658 | .437548 | .197945 | .105952 | .054020 |
| 4 | 1.576729 | .588689 | .268629 | .142125 | .079766 |

Use the same diagonal and repeated-face bounds and the same deletion price $c_*^{-n}$ as in the staple test. For two distinct single insertions use the $\ell=2$ norms. For four distinct ones use $\ell=4$. In each case this is Hölder under the full deleted probability, **after** simultaneous integration of the selected sides. For $\beta_1$ the old counts and these new prices give $.012232563$. For $\beta_2$ the [four-class contact enumeration](scripts/wilson_magnetic_contacts.cpp) gives the matrix of bounds on absolute row sums in units of $10^{-10}$
$$
 \begin{pmatrix}
 2970038&251937&319266&385334\\
 4016049&475158&489436&579368\\
 6946506&651481&925352&993034\\
 20227379&1607784&2218749&3644662
 \end{pmatrix}.
$$
On the positive vector $(126135,184658,317237,1000001)$ the ratios are all below 7196800. This proves the second estimate in §1.

Use the [higher-degree argument](WILSON_MAGNETIC_DEGREES.md#3-from-degree-two-to-the-other-products) with exponential parameter 9, log moment $22.491422$ and split $R=3.39$ through degree eight. The resulting caps for $\beta_i/.97796^2$ in millionths are
$$
              (12791,753,880,772,543,318,161,71).
$$

## 5. One sufficient remainder for all the selected graphs

Use $(\sigma_4,\epsilon_4)=(1.54,.0113)$ and $(\sigma_8,\epsilon_8)=(3.39,.0134)$ for the [adjoint rung comparison](WILSON_EIGENVALUE_BUDGET.md#3-a-shared-edge-costs-very-little-extra). The two Schur determinants are above $.00009286$ and $.00006121$ with positive first entries. Rescale the two columns and trace prices of [the marked-face comparison](WILSON_MARKED_FACES.md#4-combined-test) by the new $1+1/\sigma_i+\epsilon_i$ relative to the original weights. Use $.018294$ for the bound on $J_0/z$, $.034859$ for its family's full trace and $.007890$ for the marked part. Keep $K,Y$ unchanged.

In the [cubic comparison](WILSON_EIGENVALUE_BUDGET.md#5-how-a-given-square-degree-contributes) use
$$
 \omega=(1,.24,.235,.196,.144,.074,.042,.023,.012,\ldots),\qquad
 (p,q,r,t_Y,m)=(.000516,.002924,.010917,.019942,.13725),
$$
constant in $\omega$ from degree nine. The slopes $p\,i2^{i-1}/G_i^*$ are increasing through 648. Insert $J_0,K_0,Y_0$ after degrees three, four and five respectively. Use slope $.15$ after degree eight until $H=.31858$. The thirteen vertices including the origin satisfy $X^3\le Y$ and $H^3\le Y+m(H-X)$.

The additional neutral costs are $.025425+.007968=.033393$. For the nonzero flux estimate put $x=.003045/3$ and $y=.00231+.001098+.001384=.004792$. We have $2(x+y)+.000454+.081/1.67219<m$. Thus under the hypothesis failure would give
$$
\begin{aligned}
 .01030\le{}&.000516\cdot.191773+.002924\cdot.034859+(m-.002924)\cdot.007890\\
     &+.010917\cdot.04667+(m-.010917)\cdot.005960\\
     &+.019942\cdot.012044+(m-.019942)\cdot.002065\\
     &+m\left(.00146+.003352+.007614+.033393+\frac{.01094+.000876}{1.67219}\right)\\
     &+3x^2+2xy+y^2<.01030 .
\end{aligned}
$$
The high-degree term is the [original occupied tail](WILSON_OCCUPIED_TAIL.md). For comparison, the sufficient raw allowances below degree 200 from the same parameters before adding either new family, after branching alone, after polygon collections alone, and after both, are respectively $.06705$, $.02443$, $.05359$ and $.01094$.

~~~sh
python3 -B scripts/wilson_unused_sides.py
~~~

The two interval replays at 160 and 256 bits agree. The Lean checks cover scalar implications, matrix comparisons, the caps, cubic vertices and last arithmetic. The integrations, graph inputs and interval checks are separate. Even closure of this test would be a fixed-coupling lattice statement. The refining family and its physical gap remain open.

