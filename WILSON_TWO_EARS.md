# Two three-link arcs on a simple Wilson octagon

25 December 2026 (New York) · Proof for review · [Geometry and intervals](scripts/wilson_two_ears.py) · [Record](data/wilson_two_ears.json) · [Scalar identities](UnifiedTheory/Audit/WilsonTwoEars.lean)

## 1. A smaller trace still to bound

Use $b=1.020$ on the spatial $6^3$ cube. Add **27,216 simple contractible octagons** and their products with arbitrary compatible fundamental squares to the third list of [the eigenvalue test](WILSON_EIGENVALUE_BUDGET.md). As before choose only one physical product per new support, keeping the earlier list first. All the individual octagons are new because no simple cycle splits into shorter edge-disjoint cycles. Other independent contractions at the same support remain in the complement.

Write $B_{\rm oct}$ for the uncentered diagonal trace of $A=H^2/Z_2$ on the new complement. Then
$$
 \boxed{\displaystyle
 B_{\rm oct}(|k|<200)\le .01207\quad\Longrightarrow\quad
 B_{\rm oct}\le .01295\quad\Longrightarrow\quad
 U(4;6^3)<.01030\quad\Longrightarrow\quad g_{\rm lattice}\ge .0102.}
$$
The outer implications use the [occupied-site tail](WILSON_OCCUPIED_TAIL.md) and the [period comparison](WILSON_WINDING_MOMENTS.md#7-six-cube-propagation-and-an-endpoint-detail). The first hypothesis remains open. In particular the estimate does not yet cover the other 17,496 simple contractible octagons, the 864 fully skew six-link cycles, the longer fundamental cycles or all the other invariant features.

[Wave 61 §2.3](mass_gap_swarm_20261221/route_f_formal_comp/WAVE61_ANALYTIC_CLOSURE_KT2_RUNWAY_AND_SELFCONSISTENT_RG_LAB.md) suggested deleting two faces. Keeping only the constant characters of their Wilson weights gives a diagnostic. Here we restore the full weights and account for the two shorter polygons and the central square. The extra terms contribute substantially to the upper bound.

## 2. Geometry and subtraction

Start from a central elementary square $d$ with a square attached along each of two **different** sides, and call the attached squares $p,q$. Require the outer boundary $\gamma$ to be a simple eight-link cycle and the only elementary squares with at least three sides in it to be $p,q$. Call each three-link arc on these two squares an ear. Replacing either ear by the missing side gives a six-link boundary $r$, respectively $s$. Replacing both gives $d$. Each of $r,s$ is the union boundary of a planar or a perpendicular pair. These assertions and the disjointness of the two ears follow either by the construction or the verifier's checks on the 66 choices per reference square. The two attached squares are determined by $\gamma$, and $d=\gamma\triangle p\triangle q$, so the count has no repeats.

Delete the actions of $p,q$ in both open layers. Choose six links of $\gamma$ so no retained face contains two of them. In type 3 choose both ears in full. Otherwise in type 2 choose one ear in full, two links of the other, and one of the two remaining sides of $d$. Each selected ear link sees three spatial staples. The free link on $d$ in type 2 sees four. The table records $j$, the number of planar pairs among $r,s$, with the final charge derived below.

| Type | $j$ | Number | Upper charge before the linear split |
|---:|---:|---:|---:|
| 2 | 1 | 10,368 | .005562576 |
| 2 | 2 | 2,592 | .001009847 |
| 3 | 0 | 7,776 | .004099709 |
| 3 | 1 | 5,184 | .001978695 |
| 3 | 2 | 1,296 | .000336459 |

Put $u=I_2(b)/I_1(b)$, $w=u^4$, $t=2u^3$, $c=1+t^2$ and use full fundamental traces. Write $B_r,B_s$ for the earlier centered path subtractions. Define
$$
 \begin{split}
 D_\gamma&=\chi_\gamma-u(\chi_r+\chi_s)+u^2X_d,\\
 N_\gamma&=D_\gamma+u(B_r+B_s),\\
 l_\gamma&=u^2(X_p+X_q+X_d)-4u^3.
 \end{split}
 \qquad\qquad \chi_\gamma=N_\gamma+l_\gamma.                        \tag{1}
$$
Indeed, orient an ear from its first to its last vertex. Write its matrix as $U W$ where $W$ is the shortcut and $U$ the closed holonomy. Replacing each $U$ by $U-uI$ in the product gives $D_\gamma$. This permits the [matrix expansion](WILSON_RECTANGLE_PATHS.md#2-a-matrix-expansion-before-taking-absolute-values) with its zero constant coefficient on both ears and both layers.

## 3. Three selected links or two

In a subset sum over squares avoiding the boundary use the partial tilt $\prod(1+wX_fY_f)$ on the eligible faces. The [deletion rule](WILSON_EIGENVALUE_BUDGET.md#4-other-additions-in-the-third-row) bounds the deleted normalization by $T/c^2$ in open-law units. Write $\lambda=\|A\|$ and take $T/\lambda\le H=1.080704/.967086$.

Let $L_i$ be the two-channel Hilbert–Schmidt operator bound of the matrix expansion for $(U-uI)v_b(U)$. Let $M_{ij}$ be the [planar sixth-power estimate](WILSON_RECTANGLE_PATHS.md#4-low-degrees-and-a-tail) for a matched pair with three spatial staples under the tilted exterior. Let $E_{ij}$ be the corresponding [Gaussian endpoint estimate](WILSON_BENT_PATHS.md#4-representation-matrices-on-the-enlarged-range) on a perpendicular pair. They bound $\mathbb E\operatorname{Tr}|K_{ij}|^6$. For $q=2,3$ selected links on an arc, $y$ of which have a split corner, set
$$
 C(q,y)=\sum_{i,j\ge1} L_i L_j
      ((i+1)(j+1))^{(3-q)/6}
      M_{ij}^{(q-y)/6} E_{ij}^{y/6}.
$$
This bounds the averaged norm of the conditional arc matrix in $L^{6/q}(S_2)$. In fact the product of $q$ matched matrices lies in Schatten $6/q$ by Hölder, and its Hilbert–Schmidt norm costs the displayed dimension power. Apply the two expansion maps and use ordinary Hölder in the exterior followed by Minkowski. Fixed intervening matrices are unitary. For degree $i=\max(i,j)\ge3$ the unsplit one-link sixth root after dividing out the dimension factor is at most
$$
      \min\{c_i(4b),(.00000074\,W)^{1/6}\},\qquad
      W\ge\mathbb E|A+h|^2
$$
by the [radial bound](WILSON_BENT_PATHS.md#5-higher-representations-and-the-path-contraction). Here $A$ is the three-staple field and $h$ its time partner. The checker also uses the Gaussian eighth-moment estimate there and the same dimension-weighted factorial tail above degree 12. The resulting upper constants are
$$
 P=C(3,0)<.088256,\quad Q=C(3,2)<.195089,\quad
 E=C(2,0)<.325507,\quad F=\max_{0\le y\le2}C(2,y)<.823814.
$$

In type 3 contract the two $L^2(S_2)$ matrices by Cauchy–Schwarz. In type 2 use $L^2(S_2)$, $L^3(S_2)$, and the operator norm of the remaining conditional four-staple matrix in $L^6$, bounded by $.013742^{1/6}$ from [the winding estimate](WILSON_DRESSED_RECTANGLES.md#4-winding-terms). Thus the unprojected sum of squared open-law norms of $D_\gamma X_S$ with weights $w^{|S|}$ is at most $(T/c^2) a_i$ in type $i$ with
$$
                   a_3=P^2,\qquad a_2=PE(.013742)^{1/6}.          \tag{2}
$$

## 4. A square in the product can use a shortcut

The terms $B_r X_S$ in (1) need extra care. The members of $S$ avoid $\gamma$, yet a member may occupy the new link of $r$. If all avoid it, apply the usual estimate $(T/c^2)P^2$ or $(T/c^2)Q^2$. Otherwise choose the unique member using this link. There are at most three choices, since the square removed in shortening $\gamma$ is ineligible. For each choice remove the member from $S$, pay $w$ and enlarge the remaining sum to all subsets avoiding $r$. In the doubled integral keep the shortcut fixed. The two traces of the chosen member now have product of absolute value at most four and involve no selected link.

Delete the two squares underlying $r$, and choose the remaining five boundary links. One arc has three selected links, the other two. Split the still active corners between the two paths in the perpendicular case. A corner coupling to a fixed shortcut can simply be left as a staple. The moment estimates are unchanged since the outer average includes the shortcut. The product of the two path norms uses exponents 2 and 3, with a bounded remaining factor. The tilted normalizations are again at most $T/c^2$. Hence including the exceptional choices costs at most the same prefactor times
$$
                  A^2=P^2+12wPE,\qquad B^2=Q^2+12wQF
$$
for planar and perpendicular pairs respectively. Use the same argument on $s$. All enlargements are made in sums of positive squared norms before taking absolute estimates. The bounds give $A<.094992,\ B<.212050$.

Minkowski in the open-law space over $S$ now gives for each row of the table with $n$ octagons the normalized trace of the $N_\gamma$ terms bounded by
$$
         \frac{n H w^2}{c^2}
               \left(\sqrt{a_i}+u[jA+(2-j)B]\right)^2 .
$$
Summing with unrounded constants gives **less than $.012987283$**. The terms involving the shortcuts are included in this figure.


## 5. The three-square linear term

Use the [per-direction calculation](WILSON_EIGENVALUE_BUDGET.md#5-how-a-given-square-degree-contributes). Project away from $L$ in the open-law Hilbert space and use the same positive scale $\alpha/\lambda$. All the square subsets in (1) omit the three squares $p,q,d$. Enlarge to all such subsets for the linear term. Relative to the old square columns the unrotated coefficient vector on the three squares has empty entry $-2tw$, each singleton entry $w$, and zero elsewhere. Rotation gives coefficients $w c^{-3/2}a_j'$ on each subset of size $j$,
$$
                    (a'_0,a'_1,a'_2,a'_3)=(t,1,-2t-t^3,3t^2+2t^4).
$$
Each square occurs in exactly $3\cdot27216/648=126$ selected triples by cubic symmetry. A fixed degree-$i$ square product can occur with $j$ of its factors in the triple at most $126 i/j$ times for $j>0$. Use the factor $\binom3j$ for the square of the sum at a given $j$. This gives the additional matrix $F_3$ with entries in row $m$, column $i=m+j\ge1$,
$$
 (F_3)_{m,i}=
 \begin{cases}
        t\sqrt{27216} & j=0,\\
        |a'_j|\sqrt{\binom3j\,126i/j} & j=1,2,3,\\
        0 & \text{otherwise}.
 \end{cases}
$$
Use $\chi_\gamma^2\le 8l_\gamma^2+(1+1/7)N_\gamma^2$ on the scalar readings. Use $F_2$ for the matrix in the earlier calculation and take
$\omega=(1,.54,.585,.53,.26,.04,.04,\ldots)$. Thus the coefficients for (4) of that calculation become
$$
 G_i^*=1+
 \left(1+\frac{1.18+2\cdot2.56}{3}\right)
    \frac{w}{c^2}\frac{(F_2^TF_2\omega)_i}{\omega_i}
 +\frac{8w^2}{c^3}\frac{(F_3^TF_3\omega)_i}{\omega_i}.
$$
Keep all 648 columns. Use $P$ from §3 also for the earlier planar term. Then the total estimated residual cost, including the adjoint rungs, single vertex replacements and higher spins but excluding the short winding terms, is below **$.053881494$**.

Use the [cubic interpolation](WILSON_EIGENVALUE_BUDGET.md#6-a-cubic-inequality-and-the-flux-split) with $f_i=.00595\,i2^{i-1}$, last slope $.18$ and coefficient $.1485$ in place of $.1454$. In the order of the first five magnetic caps and the final extension, the upper abscissae and lower ordinates are

| $X$ up | $Y$ down |
|---:|---:|
| .048710928 | .000201623 |
| .070731716 | .000440517 |
| .096280262 | .001204189 |
| .119240743 | .002834134 |
| .136876377 | .005447568 |
| .318580000 | .038154220 |

The verifier checks the full slope ordering. At these six vertices and at zero, $X^3\le Y$ and $.31858^3\le Y+.1485(.31858-X)$. The same flux split applies because the added terms are neutral. This yields the contradiction
$$
 .01030\le .00595\cdot .191773+
      .1485(.053881494+B_{\rm oct}/1.67219)+.004532^2/3<.01030 .
$$

~~~sh
python3 -B scripts/wilson_two_ears.py
~~~

Both 160- and 256-bit arithmetic give the same recorded upper and lower integers in units $10^{-10}$. The [15 Lean checks](UnifiedTheory/Audit/WilsonTwoEars.lean) cover (1), the rotation, counts, linear split, vertices and final scalar arguments. The group integrals and remaining trace inequality are not formalized.

