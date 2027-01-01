# One operator estimate for 45,576 short Wilson polygons

25 December 2026 (New York) · Proof for review · [Geometry, Schur and interval verifier](scripts/wilson_loop_orbits.py) · [Record](data/wilson_loop_orbits.json) · [Lean checks](UnifiedTheory/Audit/WilsonLoopOrbits.lean)

## 1. Result

At Wilson $SU(2)$ coefficient $b=1.020$ on the spatial $6^3$ torus, start with the **first** [magnetic hexagon test](WILSON_MAGNETIC_HEXAGONS.md). Include the 864 skew six-link polygons and **all** 44,712 contractible simple eight-link polygons, in each case with arbitrary compatible fundamental squares. Keep the earlier features first, then one product per new support. Other independent invariant vectors at the same support remain in the complement. The new polygons are neutral under center flux.

Write $B_8$ for the raw uncentered trace in $A=H^2/Z_2$ on the new complement, and $U$ for the sum of the fourth powers of the excited eigenvalue ratios. We obtain
$$
 \boxed{ B_8(|k|<200)\le .017411\quad\Longrightarrow\quad
         U(4;6^3)<.01030\quad\Longrightarrow\quad g_{\rm lattice}\ge .0102 .}
$$
The second implication on all rectangular spatial periods at least six is the [period comparison](WILSON_WINDING_MOMENTS.md#7-six-cube-propagation-and-an-endpoint-detail). The first hypothesis is **open**. The previous raw allowance $.02562$ after only the skew polygons was insufficient to include the eight-link family by adding its full trace bound. Other families, including combinations of polygons and additional contractions, still have to be controlled.

Notation follows the [eigenvalue proof](WILSON_EIGENVALUE_BUDGET.md#2-scaling-the-actual-compression) and the [link dilation](WILSON_LINK_DILATION.md). Use $u=I_2(b)/I_1(b)$, $w=u^4$, $a=2u$, $t=aw$, $c=1+wa^2$, $X=\operatorname{Tr}U$ and $v(U)=\exp(bX/2)/Z(b)$. Each new simple polygon $\gamma$ has a Haar unit feature $\chi_\gamma$ of degree $n=|\gamma|$. Its allowed set $I_\gamma$ comprises the elementary squares avoiding all boundary links. Enlarge the squares to **all** subsets of this set, increasing the positive sum, then rotate as in [the earlier magnetic rows](WILSON_MAGNETIC_HEXAGONS.md#2-splitting-the-dressed-residual). The empty coordinate before the transfer and projection is
$$
  u^{n/2} L\,\Phi_\gamma\chi_\gamma,\qquad
  \Phi_\gamma=\prod_{p\notin I_\gamma}\sqrt c/(1+tX_p).
$$
The others multiply it by $\prod_{f\in S}\sqrt w (X_f-a)/(1+tX_f)$ for nonempty $S\subset I_\gamma$.

Denote the scaled projected positive sums by $K_0,K_+$, respectively. Use the same $\alpha,\ell_0,P$ and the unit eigenvector $h$ with eigenvalue $z^2$ of the **actual** scaled compression from the cited proof. The estimates are
$$
 \langle h,K_0 h\rangle\le .03215z,\qquad
 \operatorname{Tr}(K_0+K_+)\le .04667,\qquad
 \operatorname{Tr}K_+\le .010757.                               \tag{1}
$$
As usual a bound from the unprojected trace divided by $\lambda=\|A\|$ suffices for the last two. All tilted trace estimates use the [corrected units](WILSON_DRESSED_UNITS.md) with $T/\lambda\le1.080704/.967086$.

## 2. Geometry

Enumerate simple walks with first step along the first positive axis, periodic self-avoidance and displacement zero in the lift. At lengths six and eight, zero displacement is equivalent to trivial mod-two winding. Each directed starting edge has the same count. Multiply the rooted count by $6\cdot216/(2n)$. Reduce by axis permutations, signs, cyclic shifts and reversal. Equivalently rename the first occurrence of each axis with the next positive integer and make its first sign positive. This yields one skew orbit of length six and eleven orbits of length eight. Rebuild each full orbit from the representative by all signed permutations and translations. The checker verifies the disjointness and the count of each.

For the magnetic matrix take one row per orbit and every column polygon. On their symmetric difference count the numbers $n_2,n_3,n_4$ of faces incident to exactly that many links. Four bit sets record the faces touched at least once, twice, three and four times. When adding a link, update in decreasing order by intersecting its incident faces with the preceding set. The count at exact multiplicity is the difference of two successive sets. For every orbit pair and every tuple of counts including the length of the symmetric difference, the count in one row times the size of its orbit equals the reversed count times the other orbit size. The verifier checks all these identities.

For the trace estimates the following counts refer to the polygon alone. $N_i$ counts $f\in I_\gamma$ with $i$ sides which do not share any face with any polygon link. The side count is the same on both time layers. The two final columns are the row numbers in the [dilation table](WILSON_LINK_DILATION.md#1-a-weight-that-depends-on-contacts) used respectively for the full and marked traces. They may be optimized independently.

| Orbit | Count | $n_2$ | $n_3$ | $N_0$ | $N_1$ | $N_2$ | $N_3$ | $N_4$ | Full | Marked |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| 0 | 864 | 6 | 0 | 0 | 0 | 36 | 24 | 570 | 60 | 60 |
| 1 | 1296 | 1 | 2 | 0 | 8 | 31 | 54 | 528 | 50 | 45 |
| 2 | 5184 | 3 | 2 | 2 | 5 | 33 | 43 | 540 | 45 | 40 |
| 3 | 2592 | 2 | 2 | 0 | 8 | 33 | 46 | 535 | 50 | 45 |
| 4 | 5184 | 3 | 2 | 0 | 4 | 34 | 36 | 549 | 45 | 40 |
| 5 | 10368 | 3 | 2 | 1 | 5 | 33 | 39 | 545 | 45 | 40 |
| 6 | 10368 | 5 | 1 | 1 | 2 | 39 | 36 | 545 | 50 | 45 |
| 7 | 648 | 4 | 0 | 0 | 0 | 44 | 56 | 520 | 60 | 60 |
| 8 | 2592 | 6 | 0 | 1 | 0 | 42 | 40 | 539 | 60 | 60 |
| 9 | 2592 | 6 | 0 | 1 | 0 | 42 | 40 | 539 | 60 | 60 |
| 10 | 2592 | 5 | 2 | 2 | 4 | 36 | 32 | 551 | 40 | 35 |
| 11 | 1296 | 2 | 4 | 0 | 12 | 26 | 32 | 556 | 30 | 30 |

## 3. The empty-coordinate matrix

In $\nu=L^2\mu/C_L$ the magnetic face weight is $v(1+tX)^2$. With the two factors $\Phi_\gamma\Phi_\eta$ in one Gram entry, each face meeting either polygon loses one linear factor per polygon it meets. The [multi-axis partition comparison](WILSON_MAGNETIC_HEXAGONS.md#3-deletions-in-different-planes) bounds the ratio of remaining normalizers, including all $\sqrt c$ factors, by
$$
 c^{-(|I_\gamma^c|+|I_\eta^c|)/2}.
$$
The remaining expectation of $\chi_\gamma\chi_\eta$ admits a single-layer version of the dilation. In particular we can treat the linear factors **exactly** despite the signed observable.

For $\delta=.0141$, $c_1(\delta)>2t$. For a unit quaternion $p$ and identity quaternion $1$, the positive mixture
$$
 1+2t\,1\cdot p=
 \int \left(1+\frac{2t}{c_1(\delta)}\,1\cdot q\right)
       \frac{e^{\delta q\cdot p}}{Z(\delta)}\,dq
$$
is immediate by the spherical mean. Use fresh variables for all remaining linear factors. Given them each plaquette has a fixed quaternion direction and a coefficient between $b-2\delta$ and $b+2\delta$. On any face meeting the symmetric difference $F=\gamma\triangle\eta$, at most one linear factor remains. There the coefficient lies between $b-\delta$ and $s_0=b+\delta$. Uniform bounds on the conditional expectation suffice, since the posterior on the mixture variables is positive.

Fix all links outside $F$, including links in both polygons. Each active link occurs just once. After the split of [§3 of the dilation](WILSON_LINK_DILATION.md#3-decoupling-all-active-links) and radial replacement, the remaining absolute product of characters costs at most four. Apply its face formulas with the actual coefficient instead of $b$. For type $m$ the largest added constant and largest coupling increase are attained at $s_0$. This follows termwise since $B_m(\beta)/\beta$ is nondecreasing and at least one, and each term of $C_m$ is nondecreasing in $\beta$. Here $B_m,C_m$ denote the changed coupling and constant of the Gaussian split.

To bound the pressure let $S$ be an upper bound on the current coefficients with $b+2\delta\le S<1.6$. The fixed rotations cause no change in the argument. Insert the fixed quaternion at the prescribed location in the plaquette. A consecutive conditional pair uses the ordered product including the intervening rotation, which can be absorbed into one link by a Haar isometry. For the product of two different staples the two conditional pairs at opposite ends still occur in exactly this order up to inversion and fixed factors. In the pair inequality use $2z\le s+t$ to avoid a signed replacement estimate. At each conditional pair the two other fields have lengths at most $3S<6$. Put $y=\min(1.16,S)$ and
$$
 E=\max(1-b+2\delta,S-y)\frac{1+3c_2(4S)}{4}.
$$
Clamping the shared coefficient to $[1,1.16]$ costs at most $E$ in mean length by the [covariance estimate](WILSON_LINK_DILATION.md#8-pair-moments-at-unequal-couplings). For a bound $R$ on the expected product of two different staples and the expected squared pair mean, start at one and iterate ten times
$$
 R'=\left[
   \sqrt{.0865+.144(y-b)+.0194(S/b)^2(3+6R)}+E
       \right]^2 .
$$
Indeed each external field has at most three staples. This uses the same conditional pairs in the deleted measure and allows missing interactions. In the [one-face pressure calculation](WILSON_LINK_DILATION.md#7-bounding-the-pressure-on-one-changed-face) take $B=S$ and the moment majorants
$$
 m_j=.0119 S^2(3+6R)\left(c_j(3S)/c_1(3S)\right)^4 .
$$
The four sides of the deleted face are independent given the exterior. A fixed rotation on the deleted face is unitary in each representation and does not change the bound.

Increase all chosen couplings by the same increment until their respective target increases are exhausted. Use 32 equal subintervals on each successive interval with endpoints $0,B_1(s_0)-s_0,\ldots,B_4(s_0)-s_0$. At increment $x$ use $S=\max(b+2\delta,s_0+x)$, taking the right endpoint on each subinterval. This bounds the cost per face by $q_m$, the integrated upper bound through the corresponding endpoint plus $C_m(s_0)$.

Let $D(v)$ be the [radial envelope maximum](WILSON_LINK_DILATION.md#5-radial-and-repeat-estimates). At a link with $i$ type-two faces we have at least $i(b-\delta)$ Gaussian variance in each coordinate. Any excess is another independent normal in that marginal and cannot increase the supremum. Exponent-two Cauchy–Schwarz at each face therefore pays
$$
  e^{4q_1+i(q_2-2q_1)/2}\sqrt{D(i(b-\delta))}\le W f^{i/2}.
$$
Here $W,f$ refer to the **single-layer** data *prices_e8*, followed there by $g=e^{q_3-3q_1}$ and $h=e^{q_4-4q_1}$ rounded upwards. The one-layer version has no temporal variance or temporal cost. For each pair take the smaller of four and the eight bounds $4W^{|F|}f^{n_2}g^{n_3}h^{n_4}$.

Multiply by the partition ratio above and sum over columns of each orbit. Multiply each column orbit by $u^{|\eta|}/.97796^2$. The denominator is the [single-slice estimate](WILSON_EIGENVALUE_BUDGET.md#2-scaling-the-actual-compression) on the scaled compression. The asymmetry of the weights results from using the positive test vector $u^{|\gamma|/2}v_i$ on the original Gram matrix, where $v_i$ is constant on orbit $i$. With the recorded integer vector, all twelve rounded matrix rows obey $Mv\le .0321465053\,v$. The weighted Schur inequality proves the first bound of (1).


## 4. A marked square outside the polygon

For the total trace in (1) use the [degree-two angular estimate (2)](WILSON_LINK_DILATION.md#2-a-first-application). For the nonempty trace, sum the number of rotated square marks. Undo all rotations except at a distinguished $f\in I_\gamma$. Before the division by $\lambda$ and the factor $u^n$ the term is
$$
 \frac w c\mathbb E_P\chi_\gamma(X)\chi_\gamma(Y)
       (X_f-a)(Y_f-a)\prod_{p\in I_\gamma\setminus\{f\}}(1+wX_pY_p).        \tag{2}
$$
Two bounds work. Each multiplies the same price for the polygon used at the chosen dilation row, **including** $1.080704/.967086$. Use the cheaper bound for each mark. The two alternatives below exploit the fact that the proof of (2) in the dilation note conditions the angular estimate on the restored original links. Thus a nonnegative exterior multiplier can be kept inside the final integral. Its expectation is then in the law with increased coefficients. The formulas here include the possible increase.

### 4.1. Keeping the square

Bound $|(X_f-a)(Y_f-a)|$ by the average of the squares of the two shifted traces. These are exterior functions because no polygon link is on $f$. Use the unmodified normalizer with all allowed factors except the mark, bounded by $T$. After dilation let $S=B_2$ if the polygon has no triples, $S=B_3$ otherwise, and let $T'=B_2$ be the upper bound on temporal coefficients. All quantities in the next two paragraphs use these bounds in the [two-slice pressure proof](WILSON_LINK_DILATION.md#7-bounding-the-pressure-on-one-changed-face). In particular other faces have coefficients in $[b,S]$ or $[b,T']$.

For the expectation of $(X_f-a)^2$ delete just one copy of $f$. There is no extra factor there and the angular normalizer is unchanged from $b$. Use $m_j=m_j^{\rm sp}$ from that proof and $d_j=(j+1)c_j(b)$ with negative subscripts giving zero. The coefficients of $(X-a)^2v$ are
$$
 h_0=d_2-2ad_1+1+a^2,\qquad
 h_j=d_{j+2}+(2+a^2)d_j-2a(d_{j-1}+d_{j+1})+d_{j-2}\quad(j\ge1).
$$
The multiplicative charge on (2) relative to the polygon bound is at most
$$
 \frac w c \frac{h_0+\sum_{j=1}^{15}(j+1)m_j|h_j|+E}
                   {1-\sum_{j=1}^{15}(j+1)m_jd_j-E},
 \qquad E=2\cdot17\cdot10\,(b/2)^{14}/14!.
$$
For either tail use $d_j\le(b/2)^j/j!$ and the geometric bound starting at the lowest shifted index 14. The denominators are checked positive.

### 4.2. Deleting the square

Delete both copies of $f$ and retain $(X_f-a)v_f$ and its mate as insertions. The original normalizer, after this deletion and without the insertions, is at most $T/c$ relative to the untilted one. Indeed, add all missing extra factors except at $f$ by the positive subset expansion in identical layers. Use [the two-layer deletion estimate](WILSON_MAGNETIC_HEXAGONS.md#3-deletions-in-different-planes) on the complete tilt. This step takes place before increasing the couplings.

Take all $i$ matched sides of $f$ counted in §2. At fixed exterior they are independent matched pairs, independent also of the polygon links. The mark integrand on the remaining sides uses unitaries. With the positive coefficients $\alpha_j$ of $(X-a)v$ and $M=\sum(j+1)\alpha_j=(2-a)v(I)$, let
$$
 W_e=\sum_{j,k\ge1}\alpha_j\alpha_k
               \operatorname{Tr}|\widetilde K_{jk}(e)|^4
$$
use the actual tilted conditional matrices. The absolute conditional contraction is at most $M^{2-i/2}\prod_e W_e^{1/4}$ by [the four-factor Schatten argument](WILSON_MAGNETIC_HEXAGONS.md#5-paying-for-nonempty-rotated-subsets). This positive function does not involve the polygon links. In fact none of these sides shares a face with any such link, and the extra factors never touch the polygon. Integrate the selected sides back into the deleted law after taking the conditional bound.

Apply the angular estimate of the dilation to the polygon with this exterior function. In the resulting increased-coupling law the same $W_e$ are still the conditional functions at the selected sides. Each still sees three unmodified spatial staples and the coupling $b$ across time. No new variance multiplier affects their fields directly. Their exterior statistics can change. Hölder with exponents four gives a relative charge at most
$$
                    \frac w{c^2} M^{2-i/2} J^{i/4}
$$
if $\mathbb E W_e\le J$ there. The following gives that bound.

Use $R,r,M_s,N$ from the [unequal-coupling recursion](WILSON_LINK_DILATION.md#8-pair-moments-at-unequal-couplings) with $M_s$ its spatial second moment (called $M$ there). Set
$$
\begin{aligned}
 P_*&=R[c_1(4\max(S,b+\epsilon)+T')+4L_0]^2,\quad
 H=V(T'^2(6+30r)),\\
 s&=3+6R,\qquad
 h=9+36R+24[(NP_*^3)^{1/4}+3\epsilon]+12[\sqrt{NP_*}+4\epsilon],\\
 o&=6\sqrt{P_*H}+3\sqrt{R M_s}+9\epsilon .
\end{aligned}
$$
Here $\epsilon=.0144$, $L_0=.000053$ and $V$ is the single-link affine bound there. $P_*$ bounds the spatial pair fourth moment by its second moment times a uniform squared norm bound obtained by conditioning on one member. $H$ bounds the temporal single second moment. The estimates for $s,h,o$ are the [mixed staple estimates](WILSON_SQUARE_PRODUCTS.md#b-the-recursion) for the two squared lengths, their product and the signed dot product. They use the same three unmodified directions on each layer. The bound on $\mathbb E W_e$ follows from the angular and perturbation inequalities of that calculation:
$$
 J=\left[\left(.00595+.000068s+.000805h+.00345o\right)^{1/4}
      +1.114\frac{3(1+\epsilon)^2w(1+3c_2(4b))}{(1-\epsilon)^3}\right]^4 .
$$
These estimates require no independence of the different exterior fields.

### 4.3. Aggregate

In each orbit sum the minimum charges of §§4.1 and 4.2 using the counts in §2. Minimize the product of this sum and the polygon estimate over dilation rows. The [record](data/wilson_loop_orbits.json) gives the totals $.046668838272$ and $.010756416710$ after rounding upwards by orbit, establishing the remaining inequalities in (1).

## 5. The cubic bound

In the [magnetic hexagon proof](WILSON_MAGNETIC_HEXAGONS.md#6-recomputing-the-two-tests), retain the first family, with **no** two-ear split. Add $\langle h,K_0 h\rangle/z$ as a separate segment of length $.03215$ with slope $r=.00247$ in the lower convex polygon. Its nonempty partner stays in the trace remainder. Use
$$
           p=.01235,\qquad q=.03802,\qquad m=.1712 .
$$
In order of increasing slope put the new segment first, the first two square segments next, then the old magnetic six-link segment of length $.02514$ at slope $q$, then the next three square segments. Round down all subsequent slopes to $.36$. The verifier checks the ordering through degree 648 and both endpoint tests for every vertex. The [Lean module](UnifiedTheory/Audit/WilsonLoopOrbits.lean) checks the Schur inequality, all twelve rounded vector inequalities, trace sums, vertices and the final comparison. In particular the old lemma *direction* gives the individual fourth-moment bound with the two additional empty-coordinate costs separated as above.

The flux argument is unchanged since all these polygons and all their compatible squares are neutral. With the stated raw remainder hypothesis the contradiction is
$$
\begin{aligned}
 .01030\le {}&p\cdot .191773+q\cdot .037778+(m-q)\cdot .01829\\
     &+r\cdot .04667+(m-r)\cdot .010757\\
     &+m\left(.00146+\frac{.017411+.000876}{1.67219}\right)+.004532^2/3
       <.01030 .
\end{aligned}
$$
Use the [high-degree bound](WILSON_OCCUPIED_TAIL.md) for $.000876$. The two marked trace estimates can be combined with their respective totals because $m\ge q,r$.

~~~sh
python3 -B scripts/wilson_loop_orbits.py
~~~

The two precision runs agree. The group integrals, positive measure comparisons, enumeration and interval arithmetic are separate from the Lean checks. This comparison uses the original magnetic hexagon constants so it can be tested independently of proposed improvements to those inputs.

