# Six ordinary Wilson integrals at fixed aspect

[Ordered levels](WILSON_SCALE_CLOSURE.md#3-transport-when-all-three-spatial-lengths-vary) · [Three-period comparison](WILSON_LOCAL_CLOCK.md) · [Finite checks](scripts/wilson_rectangle_deficit.py) · [Lean](UnifiedTheory/Audit/WilsonRectangleDeficit.lean) · [Three spatial shapes](WILSON_FEWER_SHAPES.md)

This gives a sufficient gap test in which no side exceeds four times the shortest side, independently of the scale index. It uses only the log partitions of six ordinary periodic rectangles. The main issue is that second differences cannot see a term linear in each length separately. The entropy estimate in §4 rules out every growing term of this kind except a bulk term, which is already removed by the common subtraction.

**The bound on the refining Wilson sequence remains open.** The argument concerns the same physical rectangular limits, ordered-level comparison and field reconstruction hypotheses as [the scale test](WILSON_SCALE_CLOSURE.md). The finite scalar checks do not establish these analytic inputs.

## 1. The test

On each reference use the actual bare coefficient on all auxiliary shapes, with all electric sectors. Let $n_j=2^{j-1}n_1$ in ticks, where $n_1/D\to L_1>0$ for $D$ ticks per physical unit, so $L_j=2^{j-1}L_1$. Write $Z_k$ for the ordinary integral with $k$ sides $4n_j$ and $4-k$ sides $n_j$, and $Z_*$ for the integral with all four sides $2n_j$. Define
$$
 B_j=\log\frac{Z_0^{16}Z_1^{32}Z_2^{24}Z_3^8 Z_4}{Z_*^{81}}.
$$
The bulk contribution cancels since $(2+4)^4=81\cdot2^4$. Log convexity as a function of each integer clock gives $B_j\ge0$ already at finite cutoff. Use the ordered upper limits $\mathcal U$ with mesh refinement first at each fixed shape, then the large physical reference, or use a common extraction throughout.

Under the hypotheses below, a sufficient condition for separation of zero from positive spectrum is
$$
                  \boxed{\limsup_j j\,\mathcal U B_j<1 .}       \tag{1}
$$
For example, an eventual bound $1/(2j)$ on the limiting log ratio suffices. There is no smallness condition on the partition at the starting scale. The condition is sensitive to changes of shape, even when common multiplicities are large.

For the proof use a fixed integer $b\ge2$ as **length ratio** (not the coupling), $L_j=b^{j-1}L_1$, and put $F=\log Z$ after the common infinite-volume bulk subtraction. Write $F_j(x)=F(L_j x)$ for $x\in[1,b^2]^4$. In a common physical limit define
$$
 J_j=\sum_{k=0}^4 {4\choose k}\frac{b^{4-k}}{(b+1)^4}
        F_j(1^{[4-k]},(b^2)^{[k]})-F_j(b^{[4]}),\qquad
 C_b=\frac{1+3b^4+4b^3}{(b-1)^4}.
$$
Square brackets denote repetitions. This is the mean of the logs after choosing the two endpoints independently in all four coordinates with mean $b$, minus the log at the center of that distribution. In particular $81J_j$ is the limit of $B_j$ at $b=2$. We will prove the following more general result,
$$
 \boxed{\displaystyle
    C_b\limsup_j jJ_j<1\quad\Longrightarrow\quad
    \sup_{L\ \mathrm{large}}Z(L,L,L,L)<\infty,\quad Lh(L,L,L)\to0 .}  \tag{2}
$$
Here $h$ is the largest exponent in the time reading. For $b=2,3,4$ the sufficient thresholds for $\limsup jJ_j$ are respectively $1/81,1/22,81/1025$ on the corresponding geometric sequences.

**Inputs.** Use the symmetric positive discrete readings [K1344](../yang_mills_mass_gap/circle/plaquette_gap_20261211/physical/swarm/sign/thermal_four.md) for every rectangle above a fixed physical threshold. The exponents count integer multiplicities and $h\ge0$. Use the individual comparison [GBR1186–87](../yang_mills_mass_gap/circle/plaquette_gap_20261211/physical/swarm/transfer/swap_branch.md) with the planar slope restored. We require $F(L,L,L,L)=o(L^4)$, a consequence of the common bulk subtraction and the [single reference bound](WILSON_PRESSURE_DYNAMICS.md#1-same-coefficient-pressures). These are physical hypotheses after taking limits. For the field implication use [the additional assumptions in §5 of the scale test](WILSON_SCALE_CLOSURE.md#5-the-remaining-wilson-input).

## 2. Interpolating in all four directions

Let $P_j$ be the polynomial of degree at most one separately in each coordinate agreeing with $F_j$ on the sixteen corners of $[1,b^2]^4$. Its value is the expectation over independent endpoints with the specified coordinate means. The residual $r=P_j-F_j$ is nonnegative by successive convexity, separately concave and zero at the corners. Its value at $b^{[4]}$ is $J_j$.

In one coordinate the value of a nonnegative concave function at $b$ is at least $1/(b+1)$ times its value at any other point of $[1,b^2]$. Use the chord from that point to the opposite endpoint. Applying this four times gives
$$
               0\le P_j(x)-F_j(x)\le (b+1)^4 J_j .             \tag{3}
$$
Only the six shapes in §1 are needed for this uniform estimate.

To bound the growth of the constant coefficient, extrapolate from the two shorter lengths $1,b$ to zero in each coordinate. Denote a point evaluation by $\delta_x$ and put
$$
 Q_j=\left(\frac{b\delta_1-\delta_b}{b-1}\right)^{\otimes4} F_j.
$$
There is no partition function at zero in this definition. We have $Q_j=P_j(0)+O_b(J_j)$ by (3). The same operation at the next index uses $b,b^2$ in the current units. Both evaluations agree on $P_j$, so their difference uses only $r$.

Write $r_{ikl}$ for its value on $i$ copies of $1$, $k$ of $b$, $l$ of $b^2$. Symmetry makes the order irrelevant. Direct expansion gives
$$
 \begin{aligned}
 (b-1)^4(Q_{j+1}-Q_j)
   ={}&-4b^3r_{310}+6b^2r_{220}-4br_{130}\\
      &+(1-b^4)J_j+4b^3r_{031}-6b^2r_{022}+4br_{013}.
 \end{aligned}
$$
Use just three one-coordinate chords,
$$
 b r_{220}\le (b+1)r_{130},\quad
 r_{013}\le (b+1)r_{022},\quad
 r_{031}\le(b+1)J_j-b r_{130}.
$$
The remaining coefficients of $r_{130}$ and $r_{022}$ are $6b(b+1)-4b-4b^4$ and $4b(b+1)-6b^2$, both nonpositive for $b\ge2$. This proves
$$
                       Q_{j+1}-Q_j\le C_b J_j.                 \tag{4}
$$
The coefficient is sharp for this particular extrapolation using separate convexity alone. At grid nodes set $r_{040}=1$, $r_{031}=b+1$ and all others zero, then interpolate separately linearly on each of the $2^4$ smaller cells. Each one-coordinate grid line is concave, and intervening lines are convex combinations of those lines. The function $-r$ attains equality. We make no assertion that such a function arises from positive transfer spectra.

## 3. Which growth can be invisible?

Suppose first just that $J_j\to0$. Write $e_\ell$ for the sum of square-free monomials of degree $\ell$ in four variables, $e_0=1$. By symmetry put
$$
 P_j=\sum_{\ell=0}^4 a_{j,\ell} e_\ell,\qquad
 E_j=\sum_{k\ge0}b^{-k}J_{j+k}.
$$
On the common box $x\in[1,b]^4$, the equality $F_{j+1}(x)=F_j(bx)$ and (3) bound $P_{j+1}(x)-P_j(bx)$ by $O_b(J_j+J_{j+1})$ in absolute value. Values on $\{1,b\}^4$ determine all coefficients by a fixed invertible linear map. Thus
$$
     a_{j+1,\ell}=b^\ell a_{j,\ell}+O_b(J_j+J_{j+1}).             \tag{5}
$$
The constant coefficient is $O(1+j)$. For $\ell>0$ divide by $b^{(j+1)\ell}$ and sum the absolutely converging series. The error from the future tail after restoring the factor $b^{j\ell}$ is $O_b(E_j)$. Consequently for some constants $A_\ell$,
$$
 F_j(x)=Q_j+\sum_{\ell=1}^4 A_\ell b^{j\ell}e_\ell(x)+O_b(E_j)
               \qquad (x\in[1,b^2]^4).                          \tag{6}
$$
The bulk limit forces $A_4=0$. If any positive degree remains let $p$ be the largest such degree. Then $p\in\{1,2,3\}$ and $A_p>0$, since $F$ is nonnegative by $h\ge0$. The next step rules out all three degrees. A function linear in each side separately has exactly zero deficit, so (3) alone cannot do this.

## 4. Entropy cannot follow a positive degree

Set $L=e^u$, $X(u)=F(L,L,L,L)$ and $c(u)=Lh(L,L,L)\le X(u)$. On this cube write
$$
 D_i=-L\eta_i(L,L,L),\quad p_i=e^{-D_i-X(u)},\quad
 \mathcal S=-\sum_i p_i\log p_i=X+\mathbb E D_i .
$$
These are the thermal probabilities of the individual levels, counting multiplicity. By symmetry $X'=-4\mathbb E D_i$. All derivatives in $u$ are along the simultaneous scaling of the four lengths.

Consider $L=xL_j$ with $x$ in a compact subinterval of $(1,b^2)$. Choose a fixed small $\delta>0$ so that $(1\pm\delta)x$ are in the same box. Vary only time. The polynomial in (3) is affine in time, so
$$
 \log \left(\mathbb E e^{\delta D_i}\,\mathbb E e^{-\delta D_i}\right)
            \le 2(b+1)^4 J_j .
$$
The product inside the log equals $\mathbb E\cosh(\delta(D_i-D_{i'}))$ for independent samples. Hence
$$
      \delta^2\operatorname{Var}(D_i)\le e^{2(b+1)^4 J_j}-1=o(1).   \tag{7}
$$
The first derivative at the middle clock is trapped between the neighboring secants. By (3) it differs from the derivative of the affine interpolant in relative time by $O_{b,\delta}(J_j)$. Apply (6), using that $x$ times the first partial of $e_p$ on the diagonal is $(p/4)e_p$ there. If a largest degree $p$ exists, uniformly on this subinterval
$$
 \begin{aligned}
 X&={4\choose p}A_p b^{jp}x^p+o(b^{jp}),\\
 \mathbb E D_i&=-\tfrac p4{4\choose p} A_p b^{jp}x^p+o(b^{jp}),\\
 \mathcal S&=(1-p/4){4\choose p} A_p b^{jp}x^p+o(b^{jp}).
 \end{aligned}                                                    \tag{8}
$$

On the other hand, absolute continuity and the ordered-level estimate give almost everywhere
$$
 |D_i'|\le C\left(|D_i|+c(u)+c(u-\log 2)\right),\qquad
        \mathcal S'=-\operatorname{Cov}(D_i,D_i').               \tag{9}
$$
For the first bound, take the auxiliary length $L/2$ in the [one-side derivative estimate](WILSON_SCALE_CLOSURE.md#3-transport-when-all-three-spatial-lengths-vary). The limiting planar slope times $L^2$ is at most $c(u)$, and $Lh(L/2,L,L)\le8c(u-\log 2)$ by pressure monotonicity. Telescope three spatial increments and include the derivative of the prefactor $L$. This yields the bound with an absolute constant. It applies also at changes of branch by using the locally Lipschitz ordered lists and taking derivatives almost everywhere.

For the second identity differentiate the probabilities. Since $X'=-\mathbb E D_i'$ by the spectral sum, $p_i'=p_i(\mathbb E D_i'-D_i')$. Differentiating $X+\mathbb E D_i$ cancels the remaining mean derivative. These operations are justified on each compact scale interval by the first bound in (9) and a trace at a slightly earlier relative clock. The latter bounds the tails with any fixed polynomial factor in $|D_i|$, uniformly on the interval. In detail the ordered tail energies diverge uniformly if the list is infinite, since $i e^{-rD_i}$ is bounded by the earlier trace for fixed $r<1$. Negative energies are bounded below there.

By (6) and $c\le X$, both vacuum terms in (9) are $O(b^{jp})$, using the preceding scale if needed. From (7)–(8) we have $\mathbb E D_i^2=O(b^{2jp})$. Cauchy–Schwarz now gives
$$
                 |\mathcal S'|\le
       \sqrt{\operatorname{Var}(D_i)}\sqrt{\mathbb E (D_i')^2}
                   =o(b^{jp}) .                               \tag{10}
$$
Integrating over any fixed nontrivial interval in $\log x$ contradicts (8) because $1-p/4>0$. Thus all four growing coefficients vanish. We have proved a conclusion requiring only $J_j\to0$,
$$
              \boxed{\sup_{x\in[1,b^2]^4}|F_j(x)-Q_j|
                         =O_b(E_j).}                           \tag{11}
$$
In particular the log trace is nearly constant on comparable rectangles, with its leading value allowed to depend on the scale.

## 5. Rounding and the field implication

Under (2) choose $\gamma<1$ with $C_b J_j\le\gamma/j$ eventually. Then $E_j=O_b(1/j)$ and (4) yields $Q_j\le C+\gamma\log j$. For $L_j\le L\le bL_j$ put $Z_k=Z(kL_j,L,L,L)$ in bulk-subtracted units, $k=1,2,3$, and $W=Z(L,L,L,L)$. All four rectangles belong to the same interpolation box since $b^2\ge4$. By (11) their logs equal $Q_j+O_b(1/j)$. Thus
$$
             W=O(j^\gamma),\qquad Z_k-W=O(j^{\gamma-1})=o(1).
$$
For the powers $z_i=e^{L_j\eta_i(L,L,L)}$ we therefore have
$$
       0\le\sum_i z_i(1-z_i)^2=Z_1-2Z_2+Z_3=o(1).
$$
The first term bounds $(e^{L_j h}-1)^2$, so $Lh\to0$ since $L/L_j\le b$. Apply the [rounding inequality](WILSON_SCALE_ENDPOINT.md#2-application-to-bounded-increments)
$$
      |\mathbf1_{z\ge1/2}-(3z^2-2z^3)|\le6z(1-z)^2
$$
and sum. The integer count of $z_i\ge1/2$ differs from $W$ by $o(1)$. This holds uniformly for every sufficiently large real $L$. Continuity prevents $W$ from moving between disjoint quarter-neighborhoods of integers. Thus $W$ tends to one finite integer, proving (2). More generally the same reasoning suffices whenever
$$
       J_j\to0,\qquad
       E_j\exp\!\left(C_b\sum_{i=j_0}^{j-1}J_i\right)\to0 .       \tag{12}
$$

Apply [K1345–46](../yang_mills_mass_gap/circle/plaquette_gap_20261211/physical/swarm/sign/thermal_four.md) to get a finite low cluster and positive separation above it. The [field argument](WILSON_SCALE_CLOSURE.md#5-the-remaining-wilson-input) then gives $E_{\mathsf H}((0,\mu))=0$ for some $\mu>0$ on the chosen reconstruction. This gives no value of $\mu$ or vacuum uniqueness. In particular (1) is sufficient by applying (2) on a common extraction bounded by the ordered upper limits at every fixed index.

## 6. A signed comparison of local correlations

The dyadic result has a useful variant. A contribution proportional to spatial volume cancels from the growth of $Q$, even if its coefficient is large. This allows a test of the *variation* across shapes in addition to the absolute bound (1).

Take $b=2$ and write $abc$ for a sorted triple of spectators with entries $1,2,4$. On the spatial box with these sides in units of $n=n_j$ define
$$
 D_{abc}=2\log Z(n)+\log Z(4n)-3\log Z(2n)\ge0 .
$$
Each $D$ is invariant under bulk subtraction. In formulas after extraction use $D$ for its limit at fixed index. With $p=(2\delta_1+\delta_4)/3$,
$$
 J_j=\frac13\sum_{i=0}^3
             (p^{\otimes i}\otimes\delta_2^{\otimes(3-i)})D .
$$
This is telescoping $p^{\otimes4}-\delta_2^{\otimes4}$. All ten shapes occur with positive weight. For $q=2\delta_1-\delta_2$ and $q'=2\delta_2-\delta_4$, the same telescoping gives
$$
 Q_{j+1}-Q_j=-\sum_{i=0}^3
                ((q')^{\otimes i}\otimes q^{\otimes(3-i)})D
              =\sum_X c_X D_X .                               \tag{13}
$$
The following table records the coefficients after sorting by symmetry. Write $v_X$ for the product of the three digits.

| $X$ | 111 | 112 | 114 | 122 | 124 | 144 | 222 | 224 | 244 | 444 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| $c_X$ | −8 | 4 | 4 | −6 | 4 | −2 | −5 | 9 | −5 | 1 |
| $v_X$ | 1 | 2 | 4 | 4 | 8 | 16 | 8 | 16 | 32 | 64 |

Both the positive and the negative parts of $c_X v_X$ have total mass $264$. In particular if $0<\alpha\le1$ and on a common extraction
$$
 \max_X D_X=O(j^{-\alpha}),\qquad
 \limsup_j j\left(\max_X D_X/v_X-\min_X D_X/v_X\right)
                   <\alpha/264 ,                                \tag{14}
$$
then the same gap conclusion holds. Indeed $E_j=O(j^{-\alpha})$ and (13) gives $Q_j\le C+\gamma\log j$ for some $\gamma<\alpha$. In §5 the absolute rounding error is then $O(j^{\gamma-\alpha})$. It suffices even to replace $264$ times the spread in (14) by the signed sum (13).

To see what this asks of local correlations let $n$ be even and put $h=n/2$. For $0\le k\le3h-2$ take $t_k=n+2k$, $w_k=\min(2(k+1),3h-1-k)$. Twice summing differences of step two gives
$$
 D_X=\sum_k w_k\log\frac{Z(t_k)Z(t_k+4)}{Z(t_k+2)^2}.
$$
Use the [two marked-step identity](WILSON_LOCAL_CLOCK.md#2-from-local-terms-to-the-ratio) on this spatial triple. With spatial volume $v_X n^3$, its $W_X(t)$ is $t^5$ times the sum over spatial displacements of the integrated local covariances. Denote the weighted mean of $W_X(t_k)$ with weights $w_k/t_k^5$ by $\bar W_X$. Then exactly at finite cutoff
$$
 \frac{D_X}{v_X}=n^3\left(\sum_k\frac{w_k}{t_k^5}\right)\bar W_X,\qquad
 n^3\sum_k\frac{w_k}{t_k^5}\ \longrightarrow\
       \frac{2+4^{-3}-3\cdot2^{-3}}{48}=\frac{35}{1024}.
$$
Use the same telescoping on $t^{-3}$ and the integral bounds for its second difference in the cited calculation. The multiplicative error is between one and $(1+2/n)^5$. Thus a sufficient local estimate is
$$
 \boxed{\displaystyle
 \mathcal U\max_X\bar W_X=O(j^{-\alpha}),\qquad
 \limsup_j j\,\mathcal U\left(\max_X\bar W_X-\min_X\bar W_X\right)
                              <\frac{128\alpha}{1155}.}          \tag{15}
$$
For example a common contribution of order $j^{-1/2}$ is allowed if the differences are $o(1/j)$. The extrema are over ten fixed spatial shapes. They must be compared on the **same** reference before taking upper limits. No numerical estimate of this spread at the physical coefficients is assumed here.

## 7. An upper bound and a necessary contribution from thermal pressure

There is a comparison available even without the smallness in (1). On one common extraction use $B_j=81J_j$ for the limiting log ratio at length ratio two. Set $X_j=F_j(1,1,1,1)$, $c_j=L_j h(L_j,L_j,L_j)$ and $D_\infty=\lim_{t\to\infty}t^2p_1(t)$ with one finite period in the pressure. Under the one-cube and [directional pressure assumptions](WILSON_PRESSURE_DYNAMICS.md#2-a-triangular-pressure-comparison), put $A_N=N^{-1}\sum_{j=1}^N B_j/L_j^2$, starting above the reference threshold. Then
$$
 \boxed{\displaystyle
    16D_\infty\le\liminf A_N\le\limsup A_N\le2916D_\infty .}     \tag{16}
$$
In particular $B_j=o(L_j^2)$ is equivalent to $D_\infty=0$. There is still a large distance to the $O(1/j)$ required in (1).

**Upper estimate.** The [vacuum bound](WILSON_PRESSURE_DYNAMICS.md#3-cost-of-the-finite-clock-and-sharp-area-coefficient) gives $\limsup c_j/L_j^2\le3D_\infty$ and $c_j\le X_j$. The [cube slope inequality](WILSON_BULK_TRACE.md#2-a-two-sided-remainder) $dX/d\log L\le4c$ gives $\limsup X_j/L_j^2\le6D_\infty$ by integration using the vacuum bound also at intermediate lengths. Enlarging the unit shape to a corner with volume $v$ costs at most $(v-1)c_j$. The mean corner volume is $16$, giving
$$
               0\le B_j\le81(X_j-X_{j+1}+15c_j).                \tag{17}
$$
Dividing by $L_j^2$ and averaging converts the first difference on the right to the mean of $-3X_j/L_j^2$ up to vanishing boundary terms. This gives the upper constant $81\cdot12\cdot3$. If $D_\infty=0$, (17) gives pointwise $B_j/L_j^2\to0$. In the [integrable case](WILSON_PRESSURE_DYNAMICS.md#4-the-residual-at-faster-thermal-decay) with $\int^\infty t^3p_1(t)\,dt<\infty$ and $\kappa=\lim L^4p_2(L,L)$, use (17) without the area divisor. It gives
$$
           \limsup_N\frac1N\sum_{j=1}^N B_j\le3645\kappa
$$
since $\limsup c_j\le3\kappa$ and $X_{N+1}\ge0$. There is a consequence for the actual local sums under these hypotheses. In the expansion of $81J_j$ in §6, the coefficient of $D_X/v_X$ for a triple with $i$ endpoint entries including $k$ fours is $8\cdot3^{3-i}{i\choose k}2^k\ge8$. Therefore on the same extraction
$$
 \limsup_N\frac1N\sum_{j=1}^N \max_X\bar W_X
             \le \frac{128}{35}\,3645\kappa .
$$
If the [shift sign condition](WILSON_RESIDUAL_TEST.md#1-setup-and-result) eliminates $\kappa$, every fixed positive threshold for these local sums is exceeded only on a set of indices of density zero. This controls an average and supplies no pointwise inverse-logarithmic rate.

**Lower estimate.** Write four digits for the arguments of $F_j$ and put
$$
 T_j=-14F_j(1111)+12F_j(1112)-11F_j(1122)+F_j(2222).
$$
We claim the following finite inequality for every symmetric separately convex log partition,
$$
       F_j(1444)-10X_j\le T_j-\tfrac14 T_{j+1}+ B_j/4.           \tag{18}
$$
For the interpolating polynomial $P_j$ the identity without the $B_j$ term holds exactly. Indeed the coefficients of $T_j$ on $e_0,\ldots,e_4$ are $(-12,-54,-95,-72,-18)$, and $T_{j+1}$ applied to that same polynomial scales the degree-$k$ coefficient by $2^k$. Subtraction of one quarter therefore gives $(-9,-27,0,72,54)$, precisely the left side.

Both terms on the left are corner values. Replacing $P_j$ by $F_j$ on the right therefore requires an upper bound on
$$
 12r(1112)-11r(1122)+\tfrac92 J_j-3r(2224)+\tfrac{11}4r(2244)
$$
where $r=P_j-F_j$ now also uses the four-digit notation. Separate concavity gives
$$
 2r(1112)\le3r(1122),\quad 2r(1122)\le3r(1222),\quad
 r(2244)\le3r(2224),\quad 2r(1222)+r(2224)\le3J_j.
$$
These make the display at most $(81/4)J_j=B_j/4$. This proves (18).

Pressure monotonicity gives $F_j(1444)\ge64L_j^4 p_1(L_j)\ge64D_\infty L_j^2$. Divide (18) by $L_j^2$. The left side has lower limit at least $(64-60)D_\infty$. On the right $T_j/L_j^2-T_{j+1}/L_{j+1}^2$ telescopes and its average vanishes because all four normalized logs are bounded by the same enlargement estimate as in (17). This proves (16). It only uses ordinary bounded-aspect shapes. The [rational translation calculation](WILSON_SKEW_AREA.md) describes the same coefficient via a momentum character.

## 8. Verification boundary

The [ordinary three-clock bound](WILSON_THREE_CLOCK_SCORE.md) gives a further test using homogeneous coupling variation on the same shapes. The [finite verifier](scripts/wilson_rectangle_deficit.py) checks the cancellation of all separately affine terms, the extrapolation inequalities on the grid, the signed coefficients, and the weighted clock calculation. The [Lean file](UnifiedTheory/Audit/WilsonRectangleDeficit.lean) checks selected scalar implications. The entropy transport, passage to the physical family, the required smallness on refining Wilson boxes and the field reconstruction remain outside those checks.
