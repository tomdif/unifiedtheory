# Signed staple products, winding loops and the six-cube test

25 December 2026 AST · Proof for review · [Moment verifier](scripts/wilson_winding_moments.py) · [Moment record](data/wilson_winding_moments.json) · [Period verifier](scripts/wilson_six_clock.py) · [Period record](data/wilson_six_clock.json)

## 1. The remaining estimate

Use the open two-slice Wilson law at **$b=1.020$**, the basis and the normalization of [the elementary-square estimate](WILSON_TWO_SLICE_SQUARE.md) and [the middle-slice comparison](WILSON_MIDDLE_SLICE.md#4-a-normalized-replacement-on-a-finite-seed). $C_2$ is a positive matrix of covariances between the two layers with electric half weights, $t_2=Z_4/Z_2^2$. Each number in the trace table bounds the indicated diagonal contribution to $\operatorname{Tr} C_2/t_2$.

| Spatial box | Elementary squares | Single simple winding loops covered | Bound on their sum including squares | Sufficient upper bound on **all other terms** |
|---|---:|---|---:|---:|
| $5^3$ | .02466529 | lengths 5, 7, 9 | .03342070 | .018339 |
| $6^3$ | .03583430 | lengths 6, 8, 10 | .03785385 | .063634 |

All loops listed have one fundamental strand on each side and no other occupied links. The density used for each estimate includes **all** Wilson interactions. In particular the table does not count combinations of the listed features as single loops. The last column is open. For $6^3$ let $P$ be the projection onto precisely the listed features, and put
$$
    R_*=\operatorname{Tr}((I-P)C_2(I-P))/t_2.
$$
The results here imply
$$
 R_*\le .063634\quad\Longrightarrow\quad
 U(4;6^3)<.01030\quad\Longrightarrow\quad
 g\ge .0102\ \text{per lattice tick on all spatial sides at least six}.       \tag{1}
$$
Indeed the full normalized trace would be at most $.10148785<.1014889$, whose square is less than $.01030$. The first implication uses $U(4)\le \|C_2\|_{\rm HS}^2/t_2^2\le(\operatorname{Tr} C_2/t_2)^2$. Section 7 proves the second implication independently of the value of $b$. For side five use $.05176$ as in the elementary-square estimate.

This responds to [Route C, Hunt 3H §2.3](mass_gap_swarm_20261221/route_c_crossover/MECHANISM_HUNT3H_CLOSE_OMEGA_STAR_1055.md) and [Route F, Wave 57](mass_gap_swarm_20261221/route_f_formal_comp/WAVE57_TWO_SLICE_I_MINUS_P4_AND_STAPLE_SYNERGY_LAB.md). In particular:

* A fourth moment averaged over the exterior gives no general upper bound on the sixth moment by the three-halves power of that fourth moment. Even a scalar variable equal to 1 on an event of probability $p\in(0,1)$ and zero elsewhere gives $p>p^{3/2}$. We test a sixth power directly.
* The simple length-six and length-eight counts from the infinite lattice do not cover the short winding sectors on a periodic lattice. On $5^3$ the odd lengths matter. On $6^3$ the winding terms start at six.
* The estimate for differently directed staples below keeps an additional temporal link. For a product of two squared fields it integrates as many pairs as their actual overlap permits. Bounds on individual mean field lengths cannot simply replace the joint exponential moment hypothesis of the [long-walk calculation](WILSON_ALTERNATING_LINKS.md).

## 2. Local inputs

An edge is a link, a face is a plaquette. Call two links cofacial if a face contains both. The results in §§2–4 allow deleting arbitrary plaquette interactions from the open two-slice measure. All three spatial periods here are equal to 5 or 6. Keep the temporal links random except when explicitly conditioning.

For a pair of consecutive sides of a retained face, transport by the fixed factors and invert a variable if necessary. The pair then has the conditional law
$$
 d\nu(g,h)\ \propto\ \exp b(A\cdot g+B\cdot h+g\cdot h)\,dg\,dh.
$$
Write $s=|A|^2,\ t=|B|^2,\ z=A\cdot B$, without incorporating $b$ into $A,B$. Here $A,B$ come from all **other** retained staples. A staple is the product along the three remaining sides connecting the endpoints of a link. Put $J=|\mathbb E_\nu gh^{-1}|$, $K=\mathbb E_\nu[D_1(g)\otimes D_1(h)]$, $S_p=\operatorname{Tr}|K|^p$ where $D_1$ is the fundamental representation. The matrix $K$ will also be used for two copies of one spatial link across the temporal step, transported to common frames. The bounds including numerical errors are

$$
\begin{array}{rlr}
 J^2 &\le .08952+.00530(s+t)+.00790z & |A|,|B|\le5,\\
 J^2 &\le .07902+.00530(s+t)+.01000z & |A|,|B|\le4,\\
 J^4 &\le .00404+.00162(s+t)+.00315z & |A|,|B|\le4,\\
 S_4 &\le .00510+.00088(s+t)+.000655st+.00490z & |A|,|B|\le4,\\
 S_6 &\le .00040+.000253st+.00031z & |A|,|B|\le4.
\end{array}                                                        \tag{2}
$$

A consecutive pair has $J$ as the length of the conditional mean of its ordered product, since the complementary two fixed links act by isometries. Also $z$ is the sum of normalized traces obtained by replacing both links in the face by their respective other staples. In fact, writing the face as $g_0h_0 W$ in consecutive orientations, take $g=g_0,\ h=W^{-1}h_0^{-1}$. Substituting a staple for each of $g_0,h_0$ gives exactly that scalar product.

For one link with $q$ retained staples the conditional mean length is $m=u(\sqrt d)$, where $d=b^2|\sum_{j\le q}S_j'|^2$ with unit staple vectors $S_j'$ and $u(v)=I_2(v)/I_1(v)$. We use the scalar bounds
$$
 m^2\le .35+.0175(d-10.321)\quad(0\le d\le36 b^2),\qquad
 m^4\le .0119d\quad(0\le d\le25 b^2).                              \tag{3}
$$
The first is checked by monotonicity on 8192 intervals. The second is from the elementary-square calculation.


## 3. Iterating the pair estimate

Use uniform upper bounds $r,R$ on $\mathbb E J^2$ for any consecutive pair, respectively a pair in a spatial face, and $M,N$ on $\mathbb E m^2,\mathbb E m^4$ for a spatial link. As in [the four-link geometry](WILSON_TWO_SLICE_SQUARE.md#4-bounding-the-field-moments-in-the-face-deleted-law), the same $r$ bounds the expected scalar product of two distinct retained staples. For two spatial staples of a spatial link, $R$ suffices. Select the first two sides of one detour and the last two of the other. There is no face between these pairs, so condition on the rest and apply Cauchy–Schwarz. In particular the starting values
$$
                       (r,R,M,N)=(.246,.22,.35,.123)
$$
are available from that calculation.

For a spatial pair the two fields each have at most three other spatial staples and one temporal staple. For a pair in a temporal face the spatial link has four other spatial staples and the temporal link has five other staples. Hence the respective bounds on $\mathbb E(s+t)$ are
$$
          v=8+12(R+r),\qquad w=9+12R+20r.
$$

**The signed term.** In each replacement contributing to $z$, the complementary pair of unchanged links still occurs once and consecutively. Use it as one conditional group. When the two detours turn in different signed directions, choose one spatial link from each of the detours, each occurring just once, such that the two singles and the unchanged pair have no faces between groups. When both turn in the same transverse direction, use just one such spatial single. The latter case occurs at most three times for a spatial pair, four times for a pair in a temporal face. These local incidence statements have a short exhaustive check in the function *geom* in the verifier:

1. By symmetry start with the positive link along the first spatial axis in either time layer. Enumerate all its faces and either adjacent side of each. The two remaining sides form the unchanged pair.
2. Enumerate every ordered pair of alternative staples on the two links being replaced. Check that neither contains an unchanged side. From their concatenated list keep spatial links occurring once, removing those sharing a face with either unchanged side.
3. The list is always nonempty. Test all unordered pairs on this list for noncofaciality. There are exactly three or four failures per original pair as specified above with all interactions present. Deleting interactions just removes terms and never adds a conflict. Only the failure count is needed.

In the first case the absolute expectation is bounded by $\sqrt{R N}$ or $\sqrt{r N}$, by Hölder with exponents $2,4,4$ for the conditional product mean and the two single means. In the second use $\sqrt{R M}$ or $\sqrt{r M}$. Thus, respectively,
$$
 \mathbb E z\le h=13\sqrt{R N}+3\sqrt{R M},\qquad
 \mathbb E z\le l=16\sqrt{r N}+4\sqrt{r M}.
$$
Here the four-by-four and four-by-five arrays refer to the maximal arrays before any optional deletion. All bounds used for their entries are nonnegative.

With (2), update
$$
 R'=.07902+.00530v+.01000h,\qquad
 r'=.08952+.00530w+.00790l,\qquad
 P'=.00404+.00162v+.00315h .                                      \tag{4}
$$
$P'$ bounds $\mathbb E J^4$ for a spatial pair. The check enforces $r'\ge R'$. With $d_*=b^2(5+12R'+8r')$ set $M'=.35+.0175(d_*-10.321)$ and $N'=.0119d_*$. After eight iterations, also applying (3) at expected squared field at most $b^2(6+30r')$ on a temporal link, we have
$$
 (r,R,M,N,P,H)\le(.19477,.16903,.32572,.10631,.03180,.38600)       \tag{5}
$$
componentwise. Here $H$ bounds the temporal single-link second moment. The iteration is finite. It does not require uniqueness of a nonlinear fixed point.

## 4. Moments for a spatial link across time

Take the fields of a matched spatial link on the two layers in temporal frames, each made up of the same $n$ retained spatial directions, $n=3$ after deleting one square on each layer or $n=4$ in the full law. Put $d_n=n(n-1)$ and $m_j(n)=\binom n2\binom2j\binom{n-2}{2-j}$. Then
$$
\begin{split}
 \mathbb E s,\ \mathbb E t &\le n+d_n R,\\
 \mathbb E(st)&\le n^2+2n d_n R+
           4\sum_{j=0}^2 m_j(n)N^{j/4}P^{1-j/4},\\
 \mathbb E z &\le d_n\sqrt{P H}+n\sqrt{R M}.                       \tag{6}
\end{split}
$$

For the mixed term in the middle line choose two distinct offsets in each layer. If $j$ offsets are shared, select four conditional groups, $4-j$ consecutive pairs and $j$ singles. On the first layer take two pairs as in §3, their perpendicular sides at opposite ends. On the second layer assign opposite ends as well, using the other end for every shared offset. Keep just that perpendicular at shared offsets, and both it and the center for the others. There is no face between groups. A temporal face could only join identical spatial links projected between layers, which the assignment prevents. Hölder with four exponents 4 proves the bound.

In the last line a term with distinct offsets is a loop with two three-link staples and the two temporal transports. Select in each staple the center and its **terminal** perpendicular, and also select the **initial** temporal transport. These three groups are separate because the two centers are at different offsets and both perpendiculars are at the other end. Use Hölder with $4,4,2$. For equal offsets take the starting pair on one layer and the terminal perpendicular on the other and use $2,2$. The check enumerates these choices including the possible overlaps in the middle line.

For the elementary square use $n=3$, and substitute (6) in the double-deletion estimate (8) of [the square proof](WILSON_TWO_SLICE_SQUARE.md#3-two-finite-pair-inequalities). This gives
$$
 0\le \operatorname{Cov}(\chi_p(X),\chi_p(Y))< .024481 .            \tag{7}
$$
For the full law take $n=4$ in (6). The last two rows of (2) and Cauchy–Schwarz on the singular values and the exterior give
$$
 \mathbb E S_4<.052050,\qquad
 \mathbb E S_5\le\sqrt{(\mathbb E S_4)(\mathbb E S_6)}<.023761,\qquad
 \mathbb E S_6<.010848 .                                           \tag{8}
$$
The verifier keeps more digits before rounding the trace bounds.


## 5. Winding through every cut

For a simple spatial polygon $\gamma$ of length $l$ winding around an axis of a cube of side $L$, select one axial edge in each of the $L$ cuts perpendicular to that axis. A face containing two parallel edges places them at the same axial cut, so the selected edges are pairwise noncofacial. In the full open law condition on all links except the corresponding $L$ pairs. They are independent under this conditioning. For the product of the two fundamental loop characters each pair now inserts a matrix $K$ in a trace of a product. Temporal gauge changes of frame and the other edges insert unitaries, and reversing both orientations takes the adjoint. Thus
$$
 \left|\mathbb E \chi_\gamma(X)\chi_\gamma(Y)\right|
 \ \le\ \mathbb E\prod_{e\ {\rm selected}}\|K_e\|_{S_L}
 \ \le\ \max_{e\ {\rm selected}}\mathbb E S_L(e).
$$
First use Schatten Hölder with exponent $L$ for the selected factors and infinity for unitaries, then ordinary Hölder. A fundamental simple polygon is a unit Haar feature with electric weight $u^l$. Its diagonal covariance is nonnegative and bounded above by the displayed uncentered expectation. This works for arbitrarily long simple winding polygons.

Count such polygons through $l=L+4<2L$. The displacement on the cover is exactly one period, with either sign on one axis. From a specified site count self-avoiding walks with displacement $L e_1$ whose vertices are distinct modulo the periods up to the final return. Multiply by $3L^3/l$, since each unoriented polygon has one positive winding orientation and $l$ choices of starting point. Independently, fix the first oriented edge and sum over all winding directions, giving the same count by lattice symmetry. The exact counts and upper bounds after normalization are

| $L$ | $l$ | Number | Contribution |
|---:|---:|---:|---:|
| 5 | 5 | 75 | .00117124 |
| 5 | 7 | 3,000 | .00280337 |
| 5 | 9 | 85,500 | .00478082 |
| 6 | 6 | 108 | .00015835 |
| 6 | 8 | 6,480 | .00056851 |
| 6 | 10 | 246,240 | .00129270 |

For the denominator the [common-seam argument](WILSON_SWARM_SECTORS.md#2-interpreting-the-path-input) gives $t_2\ge Z_2\ge1+12L^3u^6+16N_Lu^{12}$, where $N_5=15375$ and $N_6=40500$ count edge-disjoint pairs crossing a common seam, as also used by [Wave 108](mass_gap_swarm_20261221/route_e_redteam/AUDIT_WAVE108_TWO_SLICE_SQUARE_196_199_AND_3G_4F.md). The verifier deduplicates supports. This gives the first table by adding (7) on $3L^3$ squares with weight $u^4$ and the indicated winding terms before rounding.

## 6. Verifying (2)

Use the [integer polynomial construction and error estimates](WILSON_TWO_SLICE_SQUARE.md#5-reproducing-the-pair-inequalities) with maximal external representation degree one. For the radius-5 check use temporal cutoff 8 and radial cutoff 23. For radius 4 use 6 and 21. For a power $p$ keep the common stride $p N_{\rm rad}+3$ and frequency radius $p L_{\rm temp}+1$. In each case use the right side of (2) with the following amount removed from its constant, in order down the list:
$$
                 .00002,\quad .00002,\quad .00004,\quad
                 .00010,\quad .00010 .
$$
Clear the truncated positive denominator to power $p$. The signed products $J^p$ use the entry difference from the square verifier raised in squared modulus to $p/2$. For $S_p$ use the trace of the $p/2$ power of the Gram matrix of each block. In the two-dimensional block the trace of the cube for entries $a,b,c,d$ in row order is $a^3+d^3+3bc(a+d)$. All products and Bernstein tests are exact after the Arb coefficient enclosure. The numbers of positive coefficients are $43218,28350,196794,196794,632358$. The error in the normalized matrices is below $\epsilon=4\cdot10^{-6}$ in operator norm, as in the square calculation. A unitary average has singular values at most one. The reserved amounts exceed $(1+\epsilon)^p-1$ for a product mean and four times this for the Schatten sums. This proves the stated inequalities including the remainder.

## 7. Six-cube propagation and an endpoint detail

[Wave 107](mass_gap_swarm_20261221/route_e_redteam/AUDIT_WAVE107_ALTERNATING_LINKS_AND_BAND_SPECTRUM.md) used $.00850$ as a sufficient input. At the end of the loop in its function *certified_plain_prop_arb*, $t=600$ and $s=900$. The [tail estimate invoked there](WILSON_ENTROPY_EXTENSION.md#5-carrying-a-power-sum-between-integer-clocks) starts at $s=2t$. A final enlargement or a separate estimate for the new aspect is needed. The implication survives. The following check uses the early lengths of the [Wave 8 six-cube schedule](mass_gap_swarm_20261221/route_a_pressure/WAVE8_3CLOCK_EXTREME.md), the three-axis bounds and the clipping checks of [the period comparison](WILSON_SWARM_BRIDGE.md).

Start at $t=4,s=6$. Use $k=8,9,11,13,14,16,18,19$ for the first eight successive targets. Then use nearest integer to $1.65(t+1)$ with even ties and minimum $s+1$. At the last step always set $k=2(t+1)$. The first change has right side $(k/4)\log(1+U(4;6^3))$. Save the initial order $6/4$ directly using the same bound with numerator 6. This permits use of the earlier cube at step $t=6$. At clocks $6\le t<t_{\rm stop}$ the verifier uses the lower bound (5) of the period comparison in its two-interval estimate (6) and checks both clipped cases. Elsewhere use the plain comparison. At each clock $200\le T<t_{\rm end}$ separately take all three lengths directly from the state at $T-1$ to $2T$, using the plain comparison. At $t_{\rm end}$ verify the side exactly and subtract the infinite-tail allowance $3.003/(t_{\rm end}-1)$ in rate.

| Input $U(4;6^3)$ | $t_{\rm stop}$ | $t_{\rm end}$ | End side | Direct rate floor | Tail rate floor |
|---:|---:|---:|---:|---:|---:|
| .01020 | 78 | 1000 | 2000 | .02980042 | .02679199 |
| .01030 | 120 | 1700 | 3400 | .01203289 | .01026454 |

The end parameter and the clock times the tail rate both exceed 15 in each row. Thus $U(T;\mathbf M)\le e^{-gT}$ for $T\ge200$ and $6\le M_i\le 2T$ with the smaller rate floor. Letting time increase at fixed spatial sides proves the stated lattice implication.

~~~sh
python3 -B scripts/wilson_two_slice_square.py
python3 -B scripts/wilson_winding_moments.py
python3 -B scripts/wilson_six_clock.py
~~~

The last two records agree at 160 and 256 bits. None of the calculations here bounds $R_*$, the full sum over the complementary features. Even a proof of (1)'s input at this fixed $b$ would leave the physical continuum limit open.

