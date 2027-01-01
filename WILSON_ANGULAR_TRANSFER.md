# Angular estimates for the Wilson transfer

24 December 2026 AST · Proof for review · [Verifier](scripts/wilson_angular_transfer.py) · [Short collections](scripts/wilson_angular_shapes.py) · [Enclosures](data/wilson_angular_transfer.json) · [Lean calculations](UnifiedTheory/Audit/WilsonAngularTransfer.lean)

## 1. The question at fixed lattice spacing

Consider the ordinary periodic four-dimensional $SU(2)$ Wilson measure with plaquette weight $e^{b\tau(U_p)}$, $\tau=\operatorname{Tr}/2$, and probability Haar. Include all eight electric sectors. For a spatial rectangle $\mathbf M$ let $U(t;\mathbf M)$ be the sum of the $t$th powers of the excited transfer eigenvalues in units of the Perron value. Write $U_b=U(4;5,5,5)$. The estimate below improves the [two-mark lattice result](WILSON_MARKED_PAIRS.md) in two places. It reduces the small-box fourth moment at $B=41/50$ and bounds its derivative to the right using fractional powers of the convolution.

Use the [positive path expansion](../yang_mills_mass_gap/circle/plaquette_gap_20261211/physical/fourlink/path.md), the [visit weights](WILSON_VISIT_BOUND.md#2-positive-loop-weights) and the [marked operator comparison](WILSON_MARKED_PAIRS.md#4-a-sector-comparison-using-continuity-of-each-walk-at-its-endpoints), with all their analytic inputs. The numerical starting inputs are the sector coefficients, operator bounds, square estimates and trace bounds in [the marked record](data/wilson_marked_pairs.json). Its separate verifier checks the local witnesses and the operator arithmetic. We regenerate the walk tables and the traces here. This work leaves the weak-coupling continuum construction open.

On the magnetic $5^3$ slice let $E_i$ be conditional expectation integrating link $i$, $H=\sum_i(I-E_i)$ and $\Pi$ subtract the mean. Use $H\ge\gamma=0.630$ on centered invariant functions. Put $u(t)=c_1(t)$ and $c_j(t)=I_{j+1}(t)/I_1(t)$ for $t>0$, with continuous values at zero. Use $V=1.09551078$ as the lower rounding of $L(u(B))$, where $L(x)=1+1500x^6+246000x^{12}$. Through $B$ keep the [endpoint scaling and positive path majorant](WILSON_MARKED_PAIRS.md#2-a-fixed-positive-comparison-at-the-endpoint). The compression $D_f$ in sector $f$ includes the factor $L(u(B))/\lambda_0$. Its comparison gives, per sector with $r$ odd directions,
$$
 \operatorname{Tr}D_f^4\le v_r^3\operatorname{Tr}D_f[c_{0,r}+c_{1,r}w(H)],
 \qquad w(h)=(1-h/4)_+^2.                                      \tag{1}
$$
Here $c_{0,r},c_{1,r}$ denote the [supporting-line coefficients](WILSON_820_REPLAY.md#2-work-on-the-inverse-eigenvalue-axis), distinct from the Bessel multipliers. We bound the second trace in (1) using the direction of the linear functional at an occupied link.

## 2. Delete the four faces at one link

Fix an uncentered feature $\phi$ in prescribed Haar degrees supported on $S$. Fix all links in $S$ except an occupied fundamental link $i$. As a function of the unit quaternion $U_i$ the feature is $v\cdot U_i$. It suffices to treat real components separately. Take $|v|=1$ for now. In the deleted law remove the four faces touching $i$. Restoring them multiplies the density by $\exp(h\cdot U_i)$ where $h$ is $b$ times the sum of the four staples. Set $s=|h|^2,\ y=(v\cdot h)^2$ and
$$
 Z(s)=\sum_{j\ge0}\frac{(s/4)^j}{j!(j+1)!},\qquad
 W=2Z',\qquad A=W^2/Z,\qquad B_*(s)=(Z-3W-1/4)/s.
$$
Use continuous extensions. Integrating $i$ gives the following **unnormalized** numerator and denominator for the ratio of $\|E_i\phi\|^2$ to $\|\phi\|^2$ in the restored law,
$$
 N=A y,\qquad D=W+(Z-4W)y/s
       =1/4+B_*y+(W-1/4)(s-y)/s .
$$
These follow from the gradient and Hessian of $Z(|h|^2)$ and the unit norm of the quaternion. Both are averaged in the same deleted law of the remaining links. In particular there is no unknown ratio of partition functions. Since $W\ge1/4+s/48$, for $0\le R\le0.79$,
$$
 N-RD\le (A-RB_*)y-R/4-R(s-y)/48.                            \tag{2}
$$

On $[0,11]$ the function $A-RB_*$ is increasing. Indeed $B_*'$ has nonnegative coefficients. The first 32 coefficients of
$$
 2WW' Z-W^2 Z'-0.79 Z^2B_*'
$$
are positive by rational calculation, with constant $1/30720$. Each of $W,W',Z',B_*'$ is dominated coefficientwise by $Z$. The absolute tail is at most $4\cdot3000^3(11/64)^{32}<3/10^5$, using $Z(64)\le e^8$. At $s=16B^2<11$ the checks give
$$
 A<\alpha=0.102756,\qquad B_*>\beta=0.107706 .
$$
Thus $\alpha-R\beta$ is an upper bound for the coefficient of $y$ in (2).

### The two directional moments

A staple has three slots, the perpendicular links at the two ends of $i$ and the opposite parallel link. Record the subset occupied by $S$ in each of the four staples. A free slot has a conditional field of length at most $3B$ after deletion. Any set of free slots sharing no surviving face has independent conditional laws given the rest. In particular all free slots in one staple may be integrated together, as the one common face was deleted. In distinct staples, conflicts are possible only between perpendicular slots at the same end with different transverse axes. The verifier constructs these incidences on the actual torus.

Let $p_j$ be the free count of staple $j$ and $d_{jk}$ the count of conflicts of free slots across staples $j,k$. Put $\mu=0.502,\ \nu=0.185$, upper bounds for $u(3B),c_2(3B)$. In the deleted law with the occupied links fixed,
$$
  \mathbb E y\le b^2 Y,\qquad
  Y=\sum_j(1+3\nu^{p_j})/4+2\sum_{j<k}\mu^{p_j+p_k-d_{jk}}.       \tag{3}
$$
The square of a directional component of a unit quaternion is $(1+\chi_2)/4$ after translation. Conditional integration multiplies its nonconstant character by one multiplier for each free slot. For the cross term drop one integration from each conflicting pair. These conflicts are disjoint for two given staples, and integrating each remaining free slot contributes one fundamental multiplier. This proves (3), also for inverted links.

Choose $k$ free slots sharing no face with one another and in distinct staples, maximizing $k$. Each selected link contributes at least $0.535$ to the conditional trace of covariance in any three-dimensional projection. In fact at field length $r$ the three transverse eigenvalues are $u(r)/r$ and the axial eigenvalue is $1-3u(r)/r-u(r)^2$. The verifier bounds both $3u(r)/r$ and $1-u(r)/r-u(r)^2$ below on 256 cells of $[0,3B]$, using that $u$ increases and $u(r)/r$ decreases. These monotonicities follow respectively by variance and the Bessel series coefficient ratios. Each chosen link enters its own staple by an orthogonal map. Add conditional variances in $v^\perp$ to obtain
$$
                \mathbb E(s-y)\ge0.535\,k b^2.                         \tag{4}
$$
Combining (2)–(4), we may use
$$
 r_i(S)=\frac{\alpha B^2Y}{1/4+\beta B^2Y+0.535\,k B^2/48}.              \tag{5}
$$
The fraction with $b$ in place of $B$ increases with $b$. Its value at $B$ is below $0.79$ in every pattern. Check (2) at the unrounded fraction, then round the bound up to millionths. Restore the factor $|v|^2$ and integrate the fixed links. The same bound holds for $\Pi\phi$ since subtracting the same squared mean from numerator and denominator preserves an upper ratio at most one. For degree at least two keep the [mode bound](WILSON_MK_STRONG.md#5-an-improved-support-bound) $r_i=0.369$. The argument also applies when $\phi$ depends arbitrarily on the other links of $S$, provided its dependence on $i$ has the stated degree.


## 3. Two conditional averages and the spectral weight

Write $\psi=\Pi\phi$, with nonzero norm, $m=|S|$ and $e_i=\|E_i\psi\|^2/\|\psi\|^2$. Write $N_j$ for the 12 links sharing a face with $j$. For noncofacial distinct $i,j$ the projections commute and $E_j\phi$ still has the prescribed degree in $i$, with support contained in $S\cup N_j$. This includes the dependence on $j$'s conditional density. Use $r_{i|j}=r_i(S\cup N_j)$, leaving $j$ in the set if convenient. By the two orders and the arithmetic-geometric mean inequality,
$$
 \frac{\operatorname{Re}\langle E_i\psi,E_j\psi\rangle}{\|\psi\|^2}
 =\frac{\|E_iE_j\psi\|^2}{\|\psi\|^2}
 \le\min(r_{i|j} e_j,r_{j|i} e_i)
 \le (r_{i|j} e_i+r_{j|i} e_j)/2 .                              \tag{6}
$$
For the other pairs use $(e_i+e_j)/2$. Set $a_i=|S\cap N_i|$ and
$$
 T_i=1+a_i+\sum_{j\in S\setminus(\{i\}\cup N_i)} r_{i|j}.
$$
If $d=m(1-x)\ge4$, then for $h\ge\gamma$,
$$
 w(h)\le \left(\frac{1-\gamma/4}{d-\gamma}\right)^2 (d-h)^2.
$$
Indeed the ratio of the nonnegative linear factors decreases up to four. Now $(d-H)\psi=\sum_{i\in S}E_i\psi-mx\psi$. Since $\langle E_i\psi,\psi\rangle=e_i\|\psi\|^2$, expanding and then using (6) gives
$$
 \frac{\langle\psi,w(H)\psi\rangle}{\|\psi\|^2}
 \le \frac{(1-\gamma/4)^2}{(d-\gamma)^2}
     \left[(mx)^2+\sum_{i\in S}r_i(S)(T_i-2mx)_+\right].          \tag{7}
$$
Keeping the cross term with its sign before applying upper bounds is important. We can always use the [earlier multiplier](WILSON_MK_STRONG.md#5-an-improved-support-bound) $R_*=0.53773$ outside elementary fundamental squares.

### Short collections

A path collection records exactly the degree $k_i$ at each link, including multiple visits. Thus (7) gives a nonnegative multiplier constant for a fixed degree assignment before the pairing bound. For $5\le n=\sum k_i\le12$ the [shape calculation](scripts/wilson_angular_shapes.py) takes the best of $R_*$ and (7) over admissible $x=0,0.05,\ldots,0.35$. All charges are rounded up to millionths. For example (5) gives $0.278163$ for an empty pattern of neighboring links and $0.784735$ for full occupancy.

Here are the multiplicities used in the computation.

* For one cyclically nonbacktracking word, the canonical ordering by first appearance of an axis gives $6,24,48$ ways to restore the signed axes according to the number used. Multiply by 125 translations and divide the activity by $2n$.
* For two words, restore all signed permutations and translations of the second. For the first, fix a square or straight winding of length five when applicable, using the full multiplicities 3000 and 750 before the length divisors. Otherwise both lengths are six and only the first translation is fixed. These symmetries preserve the number of odd axes of the combined parity. Divide by two for equal lengths, in addition to the two length divisors.
* For three words all are squares. Fix the first with multiplicity 3000 and sum the others with their multiplicities, including the diagonal. Divide by $3!$ and the three length divisors. Four words cannot occur.

The program groups identical multisets of unoriented links with the same weight and parity. It keeps the multiplicities of periodic words when grouping translations. Each one-word histogram used in a product is checked against the original word counts. Divide class totals by $m_r=1,3,3,1$ for the four values of $r$, by permutation symmetry. There are 230791 evaluations of (7) after grouping.

### Longer collections

For $13\le n\le120$ let
$$
 C=\sum_i\sum_{j\in N_i} k_i k_j,\qquad E=\sum_i k_i(k_i-1).
$$
These count ordered contacts and ordered distinct visits to the same link. We have $\sum_i a_i\le C$ and $n-m\le E/2$. For each support size $m$ use the fixed $x$ in the function **shift**, divided by 100. For each of the 4096 masks at $i$ and $m-1-a_i$ further occupied links, use the largest $m-1-a_i$ values of $r_{i|j}$ among the 362 candidates. Check separately a degree of at least two at the root. With $j=a_i$ let $c[m,j]$ majorize
$$
 \frac{(1-\gamma/4)^2}{(d-\gamma)^2}
       \left[(mx)^2+m r_i(S)(T_i-2mx)_+\right].
$$
Its average over occupied links majorizes (7). At $m=4,5$ a support without a vertex of degree one must be a single cycle. The labels on a cycle agree by gauge invariance, so $m$ must divide $n$. At four sites of support use the common higher-mode bound $0.369$ directly for $w(H)$ by taking $d=4$ and Cauchy. A cycle of five links is straight and has $j=0$.

The verifier chooses nonnegative $a,b',d'$ with
$$
               n c[m,j]\le n a + m b' j+(n-m)d'
$$
for every possible $m,j$, using the cycle replacements just given. The average gives a charge $a+b'C/n+d'E/(2n)$. For fixed $b'$ the program takes the minimum sufficient $a$ at $m=n$, then rounds up the required $d'$ over $m<n$. It also tries the constant $R_*$. Floating point only chooses among valid triples. The sum for the chosen one is enclosed again using interval arithmetic.

## 4. Computing ordered marks without subtracting unrelated bounds

Use the [visit-weighted](WILSON_VISIT_BOUND.md#2-positive-loop-weights) positive comparison, before deleting the constant and centering. Use the group algebra of the three parity bits, with a formal variable for total degree. For the single-loop sum $L$ use the same upper coefficients computed by the visit verifier, including its cyclic rotation minima. Put $Z=\exp L$. In the following identities use exact activities first, then nonnegative upper bounds for each series on the right. Let $S_i$ be the one-word sum with one marked occurrence at $i$. Let $J_i$ count a second occurrence in $N_i$ on the same word and $D_i$ a distinct second occurrence at $i$. In each of the latter two sums the first mark remains at $i$. The generating functions with the weights $C$ and $E$ are bounded by
$$
 Z\sum_i\left(J_i+S_i\sum_{j\in N_i} S_j\right),\qquad
 Z\sum_i(D_i+S_i^2).                                           \tag{8}
$$
These are the two possibilities of one distinguished word or two ordered distinguished words. After averaging over windings with the same number of odd axes we may take one root times 375. The neighboring one-mark sum uses four links in each of the three directions, with the corresponding parity permutations.

The one-word sums here count **occurrences**. Thus a fixed positive first traversal cancels the divisor $2n$, with no division by the multiplicity of that edge. Use the [two-arc lifted count](WILSON_MARKED_PAIRS.md#long-loops-with-two-specified-arcs) for the second mark. For marks on the same unoriented link use both orientations and strictly positive distances $k,n-k$. Its endpoint correction is $\rho^{2-1_{k=1}-1_{n-k=1}}$ since two endpoints are common. This counts all occurrences except the distinguished one. In general the exponent counts the excess of endpoint visits over distinct endpoints, exactly as for distinct cofacial links. The verifier checks unweighted equality and weighted domination against direct enumeration through length twelve at every parity, with equality through seven. It uses the direct counts at all those short lengths.

For precision about the subtraction, take the specific upper $L$ through degree 180 and the same tail reserve as [the rounded trace calculation](WILSON_VISIT_BOUND.md#4-degree-trace-and-the-centered-compression). The exponentiated upper series dominates the physical path budget **coefficient by coefficient**, including on the complement of any set of degrees. One can assign the log tail reserve to degree 181 for computing the sum of degrees above 120, since all its terms exceed 120. Compute $Z_{n,r}$ through 120 using exactly the same log coefficients as the total, including the choice of $d_n$ at each length. The group exponentials use the eight sign transforms. The multiplicity parity identity is $n\equiv r\bmod2$ through the cutoff.

Write $X_r$ for the upward rounded trace after subtracting the empty word and the single-square mean contribution. If $I=1_{r=0}$ and $Q=1.12980$, the contribution to the weighted trace outside the single fundamental square is at most
$$
 R_*\left[X_r-I\,375u(B)^4(Q-4u(B)^2)
                  -\sum_{n=5}^{120} Z_{n,r}\right]
        +\sum_{n=5}^{120} T_{n,r}.                              \tag{9}
$$
Here $T_{n,r}$ is the direct short charge or the affine estimate using $Z_{n,r}$ and (8). The bracket is the unused part of the **same upper series**, rounded upward. This is the only reason the subtraction is valid. The marked series can use different positive comparisons for their own upper bounds. The small square remains separate with the [previous two-link and diagonal estimates](WILSON_MARKED_PAIRS.md#5-from-operator-bounds-to-the-transfer-gap).

| $r$ | $X_r$ | (9) rounded up | Effective trace in (1) at $B$ |
|---:|---:|---:|---:|
| 0 | 2.09671676 | 0.29267951 | 0.55177424 |
| 1 | 0.42593264 | 0.07487639 | 0.11702611 |
| 2 | 0.22379449 | 0.04193926 | 0.06409631 |
| 3 | 0.16970474 | 0.03238779 | 0.05102727 |

The last column uses (9) **before** display rounding. For $0\le b\le B$ the first entry becomes $0.71018698$. The two choices of square numerator are $0.10154779$ and $0.29756063$, each multiplied by $375u(B)^4$. Summing the last column times $m_r v_r^3/V^4$ as in (1), interlacing gives
$$
       U_B\le0.00087529,\qquad
              \sup_{0\le b\le B} U_b\le0.00107816 .             \tag{10}
$$


## 5. A pressure estimate by changing four radial dimensions

Write $Z_s$ for the magnetic partition function and $Z_1(t)=2I_1(t)/t$. We need increments of $\log Z_s/375$ at coefficients a little larger than $B$. At coefficient $z\in[a,b]$ delete a plaquette $p$ and put $a_j=\mathbb E_{\rm del}\chi_j(U_p)/(j+1)$. These are nonnegative by [spatial reflection](WILSON_STRONG_EXTENSION.md#1-a-lower-bound-from-a-spatial-reflection). We improve the bound on $a_1$.

Give each of the four links of $p$ a new prior, the projection onto the first four coordinates of uniform probability on the unit sphere in $\mathbb R^6$. Keep the deleted action, interpreting quaternion inversion in each reversed traversal as conjugation. Products can now have length below one. Write **aug** for this measure. Each plaquette remaining in the action uses at most one changed link. In place of $Z(s)$ the new radial integral is $4W(s)$, by the spherical moment series. The old first unnormalized vector integral is $W(s)h$. Integrating the four links conditionally in the original law and expanding the three staples in each field yields the identity
$$
 a_1=(z/4)^4 R\sum_{\sigma\in\{1,2,3\}^4}
       \mathbb E_{\rm aug}\tau(U_{\sigma}),\qquad
 R=\frac{Z_{\rm aug}}{Z_{\rm del}}
   =\mathbb E_{\rm del}\prod_{i\in p}\frac{4u(|h_i|)}{|h_i|}.    \tag{11}
$$
Here $U_\sigma$ is the word obtained by replacing each link with the corresponding three-link detour of the same orientation. Reversal commutes with the linear vector formula. The four new variables occur only in the law after this expansion. This averaging has no cost growing with the volume.

The [field iteration](WILSON_VISIT_BOUND.md#5-a-self-consistent-field-estimate) still bounds the expectation of each squared conditional mean by $k$ with the new priors. Indeed an opposite link now enters a staple by a contraction, the opposite links remain pairwise noncofacial, and the projected radial mean $I_3/I_2$ is at most $u$. Hence $\mathbb E|h|^2\le b^2(4+12k)$. Set
$$
 H_*(t)=t/(4+t/(6+t/8))^4,\qquad
 k_4=H_*(\min(16,16b^2))\,b^2(4+12k).
$$
Since $16b^2<48$, the Bessel recurrence and the maximum of $H_*$ on this interval bound the fourth moment of a link's conditional mean by $k_4$. For the 81 detours the largest counts of pairwise noncofacial links occurring exactly once are $1,3,4$ with frequencies $2,16,63$. After conditional integration the remaining absolute value is bounded by the product of the lengths of those means. Cauchy and Hölder give respective bounds $\sqrt k,\sqrt{k k_4},k_4$.

For $R$ work in the original deleted law. Each $s_i=|h_i|^2$ now has $\mathbb E s_i\ge3z^2(1-k)$, by conditioning on all but the three opposite links and retaining the trace of the conditional covariance. Those links have unit length and independent conditional laws. The Bessel recurrence gives
$$
 (4u(\sqrt s)/\sqrt s)^4\le G(s)=(4/(4+s/(6+s/8)))^4 .
$$
The fourth root of $G$ is $1/3+16/(24+1.5s)$, positive, decreasing and convex. Bound $G$ by the chord between $0$ and $9z^2$, then apply Hölder to (11). Consequently
$$
 R\le1-(1-G(9a^2))(1-k)/3,\qquad
 a_1\le (b/4)^4 [1-(1-G(9a^2))(1-k)/3]\,
        (2\sqrt k+16\sqrt{k k_4}+63k_4).                         \tag{12}
$$

To integrate, retain the smaller of (12) and the previous bound $H_*(9b^2)b^2(3+6k)$ for $a_1$. For $2\le j\le11$ retain the latter times $(c_j(3b)/u(3b))^4$. This follows by integrating the four links in the deleted law, bounding the ratio of the two multipliers at $3b$, and applying Hölder. On the cells used here $9b^2<16$. As in [the pressure argument](WILSON_MK_STRONG.md#magnetic-pressure), the ordinary face mean is
$$
 u(z)+\frac{\sum_{j\ge1}(j+1)^2c'_j(z)a_j}
                 {1+\sum_{j\ge1}(j+1)^2c_j(z)a_j}.
$$
The numerator bound $N_*$ uses $c'_j(z)\le(j/a-u(a))c_j(b)+c_{j+1}(b)$ through eleven and the same unscaled factorial tail from twelve. Write $A_1$ for the bound on $a_1$. The check $N_*<1/b-u(b)$ permits replacing $a_1$ by $A_1$ also in the denominator $1+4u(a)A_1$, by subtracting the proposed quotient times the denominator before bounding the numerator. Use 128 equal cells per pressure increment.


## 6. A fractional convolution estimate for the derivative

On $B\le b\le D$ write $M=e^{bS}/Z_s(b)$ for the magnetic density and now let $S$ denote the sum of spatial half-traces. Work on invariant Haar space. Let $C$ be the convolution with eigenvalues $\prod_e c_{k_e}(b)$ and total degree operator $N=\sum k_e$. In the transfer $K=M^{1/2}CM^{1/2}$ write the orthonormal eigenvectors as $f_j$ and put
$$
  q_j=\lambda_j/\lambda_0,\qquad
  \psi_j=C^{1/2}M^{1/2} f_j/\sqrt{\lambda_j}.
$$
Use the [differentiation and ground estimates](WILSON_MK_STRONG.md#2-a-differential-estimate-on-the-original-transfer). We have $\lambda_0\ge V$, $\langle S\rangle_{f_0}\ge S_0=375u(B)$ and $Z_s(b)\ge Z_1(B)^{375}$. For excited levels
$$
   (\log q_j)'\le \langle S\rangle_{f_j}-S_0+
                            \langle C^{-1}C'\rangle_{\psi_j}.     \tag{13}
$$
For multiple eigenvalues the upper bound applies to every vector in the eigenspace, and hence almost everywhere to the largest excited ratio within each sector. Trace differentiation uses the diagonal formula. On degree $n$ we have
$$
 0\le C^{-1}C'\le n/B-\delta\,1_{n>0},\qquad
 \delta=4[u(B)-I_3(D)/I_2(D)]>0 .                               \tag{14}
$$
Indeed each nonempty degree assignment has at least four occupied links. On one such link the logarithmic derivative is $k/b-u(b)+I_{k+2}(b)/I_{k+1}(b)$, and the successive Bessel ratios decrease with order and increase with argument.

Let $0<\theta<1$ and $c=-\theta\log u(D)$. Then
$$
 \boxed{\quad \langle e^{cN}\rangle_{\psi_j}
       \le \lambda_0^{-\theta}q_j^{-1}\langle M^\theta\rangle_{f_j} .\quad}   \tag{15}
$$
In fact $C\le\lambda_0 M^{-1}$ by conjugating the norm bound on $K$. The same order holds after raising both sides to $1-\theta$. One proof integrates the increasing map $T\mapsto I-t(t+T)^{-1}$ against $t^{-\theta}\,dt$ for $t>0$. Inversion reverses order by the variational formula for the inverse quadratic form. The integral on a scalar $x\ge0$ equals $x^{1-\theta}$ times the positive finite integral at one, by rescaling. Since $C\le u(D)^N$ in the degree basis, $e^{cN}\le C^{-\theta}$ in quadratic forms. Applied to $\psi_j$, the latter form is
$$
 \lambda_j^{-1}\langle M^{1/2} f_j,C^{1-\theta} M^{1/2} f_j\rangle.
$$
Substituting the positive-power comparison gives (15), justifying the form even at unbounded degree.

### Trace budgets

Use $w_0=0.166$ and $\theta=0.333$. Denote the per-face pressure increments of §5 over $[D,D+w_0]$ and $[D,(1+\theta)D]$ by the upper bounds $P_s,P_t$. Convexity and monotonicity give the same upper bounds at $b\le D$. Let $Y_{s,r},Y_{t,r}$ be uncentered sector trace bounds with kinetic coefficient $D$ and magnetic coefficient bounded by $D+w_0,(1+\theta)D$, respectively. Define
$$
 \widehat Y_{s,r}=Y_{s,r}-1_{r=0}V e^{w_0 S_0-375P_s},
 \qquad A_*=\frac{\exp(375[P_t-\theta\log Z_1(B)])}{V^{1+\theta}} .
$$
Indeed $\operatorname{Tr}_f(K e^{w_0S})\le Y_{s,r}e^{375P_s}$, and its ground term in sector zero is at least $V e^{w_0 S_0}$ by Jensen. Similarly $\operatorname{Tr}_f(K M^\theta)\le Y_{t,r}e^{375[P_t-\theta\log Z_1(B)]}$. Write $Z_{n,r}$ in this section for the **uncentered** degree bounds at kinetic and magnetic upper endpoint $D$. For the degree projection $P_n$,
$$
      \sum_{j\in f}\lambda_j\langle P_n\rangle_{\psi_j}
           =\operatorname{Tr}_f(P_n C^{1/2} M C^{1/2})\le Z_{n,r}.
$$

For clarity about the range of the path bounds, the infinite tail in this calculation needs only $5\rho u(D)<1$ with $\rho=17/25$. Beyond length 180 at least $n-125$ visits repeat, and there are at most $750\cdot 5^n$ words. The [short classes and finite longer sum](WILSON_VISIT_BOUND.md#2-positive-loop-weights) need no unpenalized infinite geometric series. The verifier rechecks the repeated-edge inequality on 256 cells through $D$ and the private-link comparisons at each magnetic upper endpoint. For squares use the maximum of the [four-private-link bound](../yang_mills_mass_gap/circle/plaquette_gap_20261211/physical/fourlink/path.md#4-integrating-private-edges), $F_1\rho^2$, $4\rho^4$ and $1.10001$, covering one or more shared edges. Coefficients through degree 89 use the positive upper log series without its tail.

### Individual levels and the excited mixture

For $q_j\ge a_r=v_r/V$ in sector $f$, Jensen and (15) give the three bounds
$$
 \langle S\rangle_{f_j}-S_0
    \le [375P_s+\log(\widehat Y_{s,r}/(V a_r))]/w_0-S_0,\qquad
 \langle e^{cN}\rangle_{\psi_j}\le A_*Y_{t,r}/a_r^2,\qquad
 \langle P_n\rangle_{\psi_j}\le Z_{n,r}/(V a_r).                 \tag{16}
$$
For example, in (15) bound the expectation on the right by the indicated tilted trace divided by $\lambda_j$. Let $R_r$ bound the log derivative from (13), (14), (16) and the scalar optimization below. Starting with the operator bound at $B$ and integrating from the last crossing of $a_r$, every excited ratio in this sector satisfies $q_j\le Q_r=a_r\exp(R_r(D-B))$ throughout $[B,D]$.

When $U_b\ge F>0$ use the probabilities $q_j^4/U_b$ over excited levels. Set $G_r=m_r Q_r^3/(VF)$. Applying Jensen once to this whole mixture, the three corresponding upper bounds are
$$
 \frac{375P_s+\log(\sum_r G_r\widehat Y_{s,r})}{w_0}-S_0,\qquad
 \frac{A_*}{F}\sum_r m_r Q_r^2 Y_{t,r},\qquad
                   \sum_r G_r Z_{n,r}.                          \tag{17}
$$
For the middle expression retain one power of $q_j$ for the trace after using (15), leaving two powers to bound by $Q_r^2$. For the other two retain one of the original four powers. The trace derivative of $\log U_b$ is at most four times the sum of the spatial and temporal contributions in this mixture.

For either calculation take integers $1\le h<l\le90$, $c(l-h)>1$. Use the pointwise inequality
$$
 n\le h+(l-h)e^{c(n-l)}
       +\sum_{h<k<l}[k-h-(l-h)e^{c(k-l)}]\,1_{n=k}.             \tag{18}
$$
Below or at $h$ the first term suffices. At and above $l$ use $e^x\ge1+x$. All intermediate coefficients are checked positive for the chosen cuts. Divide by $B$ and subtract $\delta$ even for $n=0$, since $h/B\ge\delta$. Taking expectations yields a bound on (14) using just the second and third quantities of (16) or (17). A numerical search chooses the integers. The inequalities for the selected pair and the resulting prices use Arb enclosures.

## 7. Result in lattice units

Start from the first bound of (10). Continue in 110 steps of $50/10^6$, using $F$ equal to the previous upper bound. On a step of width $\Delta$ with derivative bound $R$ for $\log U_b$ above $F$, take $F e^{\Delta R}$ rounded up to units of $10^{-8}$. A last crossing of $F$ inside the step only shortens the interval of integration. Recompute (16) from $B$ at each endpoint. On the last step $F=0.00301370$, the cuts in (17) are $18,44$, the spatial contribution is at most $25.65923614$ and the temporal contribution at most $33.06836815$. We obtain $U_b\le0.00304931$ through $0.8255$ after also including the second bound of (10).

Apply the [rectangle and integer-time comparison](WILSON_MARKED_PAIRS.md#5-from-operator-bounds-to-the-transfer-gap) unchanged at ratio $1.55$ and offset 110. There are 134 earlier-time comparisons and 74 partial clipping checks per row, ending with time 1800 and spatial side 3600. Subtract $3.003/1799$ from $z_{1800}/1800$ and round down. The verified $1800 g>15$ permits the [infinite induction](WILSON_ENTROPY_EXTENSION.md#5-carrying-a-power-sum-between-integer-clocks). For each row and $0\le b$ through the listed upper endpoint,
$$
       U(t;\mathbf M)\le e^{-gt}\qquad(t\ge1800,\quad 5\le M_i\le2t).
$$
At a fixed spatial rectangle let $t\to\infty$. Positivity implies a gap of at least $g$ per tick on that rectangle.

| Upper $b$ | Upper $U_b$ | Lower $z_{1800}$ | Lower $g$ |
|---:|---:|---:|---:|
| 0.82000 | 0.00107816 | 989.55304428 | 0.54808243 |
| 0.82165 | 0.00126150 | 889.59393424 | 0.49254959 |
| 0.82300 | 0.00171050 | 680.31536501 | 0.37628371 |
| 0.82400 | 0.00215071 | 499.75360555 | 0.27597163 |
| 0.82500 | 0.00271228 | 267.72110650 | 0.14706468 |
| **0.82550** | **0.00304931** | **73.81168635** | **0.03933723** |

### Reproduction

Use the marked record and its [separate replay](WILSON_MARKED_PAIRS.md#6-reproduction-and-limits) for the starting inputs. From the repository root with python-flint, the sibling research checkout and a C++17 compiler, run

~~~sh
work=$(mktemp -d)
python3 -B scripts/wilson_angular_transfer.py --bits 160 > "$work/160"
python3 -B scripts/wilson_angular_transfer.py --bits 256 > "$work/256"
cmp "$work/160" data/wilson_angular_transfer.json
cmp "$work/256" data/wilson_angular_transfer.json
lake build UnifiedTheory.Audit.WilsonAngularTransfer
lake env lean scripts/CheckWilsonAngularTransfer.lean
~~~

Both runs rebuilt the signed-overflow-checked integer walk counter and reproduced the same rounded file. [Fifteen Lean results](UnifiedTheory/Audit/WilsonAngularTransfer.lean) check scalar steps including the angular comparison, the two projection orders, the shift, the repeated-use charge, the affine cost, the exponential tail and both sector sums. The path, projection, interval and volume arguments require separate review.

This is a result at fixed lattice spacing. Applying it on a coarse lattice would require bounds on the actual induced action and control of degrees of freedom lost in the blocking. It provides no uniform lower bound in physical units along $b\to\infty$.

