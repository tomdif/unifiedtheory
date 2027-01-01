# Exchange symmetry retains one copy of each unequal pair

26 December 2026 · Correction for review · [Route A MH1AI §1](mass_gap_swarm_20261221/route_a_pressure/MECHANISM_HUNT1AI_INVARIANT_CUBE_AND_CORE_SQUEEZE.md) · [Route E E165 §2](mass_gap_swarm_20261221/route_e_redteam/AUDIT_WAVE165_MH1AH_AND_OPENAI_313.md) · [Invariant cube test](WILSON_INVARIANT_CUBE_TEST.md) · [Independent replay](scripts/wilson_missing_exchange.py)

## 1. Result

E165 identified independent left and right representations on one half of the two-vertex graph of [MH1AH §3](mass_gap_swarm_20261221/route_a_pressure/MECHANISM_HUNT1AH_MIXED_FACE_TORUS_AND_SHORTAGE.md). The same issue survives **after** projection onto exchange symmetry in MH1AI. Its [script](mass_gap_swarm_20261221/route_a_pressure/mechanism_hunt1ai_invariant_cube_and_core_squeeze.py) at lines 589–595 and 619–624 sums only diagonal labels. At lines 634–639 the $U(1)$ charge-conjugation projection at zero winding is also missing.

For the precise graph and symmetries in §2, [intervals](data/wilson_missing_exchange.json) with the old counting rule reproduce all 60 individual four-decimal bounds of the table in MH1AI §1.1. With the corrected rule **47 of those 60 bounds fail**. The two quoted $O(2)$ ratio lower bounds $2.063$ and $2.877$ fail as well. Here are the corrected values displayed to six decimals at $b=2$.

| Group | $T$ | $g_{L_1}$ | $g_{L_2}$ | $g_{L_3}$ |
|---|---:|---:|---:|---:|
| $SU(2)$ | 2 | 2.075492 | 2.726627 | 3.305288 |
| $O(2)$ | 2 | 0.794409 | 1.424877 | 1.843825 |
| $U(1)$ | 2 | 1.202914 | 2.022158 | 2.486863 |
| $SU(2)$ | 4 | 2.255309 | 2.754886 | 3.502398 |
| $O(2)$ | 4 | 0.733073 | 1.512234 | 1.812336 |
| $U(1)$ | 4 | 1.225339 | 2.210029 | 2.508994 |

For example the first entry is in $[2.07549151,2.07549152]$ whereas the diagonal calculation gives $[2.09046869,2.09046870]$. In the full table, all 15 $T=2$ and 8 of 10 $T=4$ lower bounds for $SU(2)$ fail. For $O(2)$ the counts are 10 and 4 failures among 15 and 10 one-sided statements respectively. All ten printed $U(1)$ upper bounds fail under charge conjugation. The five sampled couplings still give strictly larger $SU(2)$ values than either control at the **same** $T$ and rank. This makes no assertion between samples or about the infinite-volume gap.

## 2. Which projection

Use the two parallel links $a,b$ going from vertex 0 to vertex 1 and another pair going back. Each pair contributes one face $ab^{-1}$. This is a graph with two bigons, distinct from the usual square lattice with one direction of length one and two self-loops. Take normalized Haar measure. Each link has time convolution with $e^{b\tau}$ and each pair the spatial multiplier $V=e^{b\tau(ab^{-1})}$. Here $\tau$ is the normalized defining trace, so in $O(2)$ it vanishes on reflections. In $U(1)$ use $\cos\theta$. Write $K$ for the tensor product of the two time convolutions on a half. Use the symmetric transfer $A=K^{1/2} V K^{1/2}$. These power traces also equal those of $VK$.

Impose site gauge invariance, neutrality under the center sign on a half, and invariance under the order-two translation **exchanging the halves** with no exchange of the two parallel edges within either half. In $U(1)$ also impose simultaneous complex conjugation of the link variables as a linear pullback on functions. The latter symmetry is inner for the other two groups when understood as reversal of the connected angular subgroup. No further permutations or reflections of this graph are assumed.

For a half, let $H_{rs}$ denote the multiplicity space with endpoint transformation law $V_r\otimes V_s^*$. Use $p_{rs}(t)=\operatorname{Tr}_{H_{rs}} A_{rs}^t$. Gluing the two halves to stationarity under the two independent gauge actions leaves one copy of $H_{rs}\otimes H_{sr}$ per ordered pair of compatible neutral labels. This follows by contracting the representation indices at the two vertices, each in a one-dimensional intertwiner space. The half swap takes the ordered pair to its reverse. For $r=s$ this is ordinary exchange on two copies of $H_{rr}$, since the two contraction tensors are simply interchanged. For $r\ne s$ the symmetric part is unitarily equivalent to either of the two summands by $v\mapsto(v+\mathrm{swap}\,v)/\sqrt2$. Therefore the projected trace is
$$
 Z(t)=\sum_r\frac{p_{rr}(t)^2+p_{rr}(2t)}2
                       +\sum_{r<s}p_{rs}(t)p_{sr}(t).               \tag{1}
$$
The two half traces in the second term agree by link inversion. The extra $U(1)$ rule is specified in §4. For the two nonabelian examples the omitted terms are strictly positive for $b>0$. Already two spin halves give left spin zero and right spin one. Two unit-frequency real $O(2)$ representations give left trivial and right determinant.

For each $T$, the calculation uses $p_i=Z(iT)$, $1\le i\le4$, Newton's identities for the elementary symmetric functions $e_i$ of that clock list, and $g_{L_R}=-T^{-1}\log(e_{R+1}/(e_R e_1))$. The exponent amplifies small differences in the power sums for the higher ranks.

## 3. A sparse half operator for $SU(2)$

All spin labels in this section are doubled. Use even integers $0\le r\le s$. On the two links put $u=n+d,v=n-d$. The simultaneous triangle rules give exactly the rectangle
$$
                      n\ge s/2,\qquad -r/2\le d\le r/2
$$
in integers, with one copy per point. The convolution diagonal is $K_{n,d}=a_u a_v$, $a_j=2I_{j+1}(b)/b=(I_j(b)-I_{j+2}(b))/(j+1)$. Here $I_j$ denotes a modified Bessel function. Put $w(n,d)=(u+1)(v+1)$. The **fundamental character** $M=\operatorname{Tr}(ab^{-1})$ has only nearest-neighbor entries on this rectangle. On an increasing edge $x=(n,d)\to y$ they are
$$
 M_{xy}=\frac{\sqrt{f(r)f(s)}}{4\sqrt{w(x)w(y)}},\qquad
 f(k)=
 \begin{cases}
 (2n+3)^2-(k+1)^2,&y=(n+1,d),\\
 (k+1)^2-(2d+1)^2,&y=(n,d+1).
 \end{cases}                                                      \tag{2}
$$
Use symmetry on decreasing edges. Then $V=\exp((b/2)M)$ exactly. Both parities of $d\mapsto-d$ are included in the calculation. The even matrix has the factor $\sqrt2$ across $0\leftrightarrow1$, and the odd matrix starts at 1.

For a derivation, multiplication inserts the unnormalized two-spinor singlet of squared norm 2 at each endpoint, using the self-dual fundamental representation. Coupling each inserted spinor to a link gives changes $\pm1$ to its doubled spin. The projectors for the first link on the two resulting dimensions are
$$
 P_+=\frac{u/2+1+\boldsymbol\sigma\cdot J_1}{u+1},
 \qquad P_-=\frac{u/2-\boldsymbol\sigma\cdot J_1}{u+1}
$$
by the spin addition rule. In the normalized singlet the Pauli means vanish and cross moments are $-\delta_{ij}$. At a given endpoint label $k$, $J_1\cdot J_2=(k(k+2)-u(u+2)-v(v+2))/8$. Evaluating $2P_+\otimes P_+$ or $2P_+\otimes P_-$ on that singlet gives the squared amplitude $f(k)/(4w(x))$. One can choose the same sign at the two endpoints. In the symmetric polynomial realization, take highest vectors
$$
 (x_1 y_2-y_1 x_2)^h x_1^{u-h}x_2^{v-h},\qquad h=(u+v-k)/2 .
$$
The raising-raising intertwiner inserts the determinant, and the raising-lowering one is, up to a fixed sign, $x_1\partial_{x_2}+y_1\partial_{y_2}$. It kills the determinant and gives a positive coefficient $v-h$ on admissible moves. The normalizing factors can all be taken positive. Thus the product has positive sign. Multiplication of the two endpoint amplitudes and the Peter–Weyl normalization $\sqrt{w(x)/w(y)}$ gives (2).

There is also a qualitative bound. For every positive integer $t$,
$$
          p_{rs}(t)^2\le p_{rr}(t)\,p_{ss}(t),\qquad
          Z(t)\le \tfrac12\left[\left(\sum_r p_{rr}(t)\right)^2
                                   +\sum_r p_{rr}(2t)\right].       \tag{3}
$$
Indeed the mixed rectangle is the intersection of the two diagonal rectangles. Each entry of (2) is the geometric mean of the two corresponding entries there. Expand the exponential on paths and apply Cauchy–Schwarz on the common paths. Multiplication by the positive diagonal factors and a second Cauchy–Schwarz on closed paths of $t$ steps give (3). An upper bound of this kind still requires the cross terms.

## 4. The circle and both components of $O(2)$

Use $I_j=I_{|j|}(b)$ here. In $U(1)$ the two endpoints have the same signed label $m$. At even $m>0$ conjugation identifies the two signs leaving one symmetric square. Use $n\in\mathbb Z$, $K_{nn}=I_n I_{m-n}$, $V_{ni}=I_{n-i}$. At $m=0$, split into cosine and sine sectors with the usual normalized real basis. The symmetric square of their sum contains also the mixed product. Conjugation removes precisely this mixed product. In the stored calculation the old counting rule includes it.

Write an orthogonal group element as $(\theta,e)$ acting by $\alpha\mapsto\theta+e\alpha$, $e=\pm1$. Under angular transformations on the left and right the Fourier states $(n_1,n_2,e_1,e_2)$ have weights $m=n_1+n_2$, $l=e_1 n_1+e_2 n_2$. Select nonnegative endpoint weights and impose the appropriate reflection character $0_+$ or $0_-$ at weight zero. Left reflection reverses both $e_i$ and both $n_i$. Right reflection reverses only the $e_i$. The single-edge convolution in each $n$ has diagonal $I_n/2$ on the two sheets and off-diagonal $\mathbf1_{n=0}/2$. The face multiplier on equal sheets is $e^{b\cos(\theta_1-\theta_2)}$ and on opposite sheets it is 1.

* For $0\le m<l$ the sheets are opposite. Both link frequencies are nonzero. The scalar half eigenvalue is $I_{(l+m)/2} I_{(l-m)/2}/4$, with two copies for $m>0$ and one per sign at $m=0$.
* For $m=l>0$ use the equal positive sheet with $K_{nn}=I_n I_{m-n}/4$, $V_{ni}=I_{n-i}$, and two opposite-sheet states where $n=0$ or $n=m$. Each extra state has $V=1$, convolution diagonal $I_m I_0/4$ and off-diagonal $I_m/4$ to its matching equal-sheet state.
* At $(0_\sigma,0_\rho)$ use the equal-sheet harmonics of parity $\sigma\rho$. Thus the **unequal** signs use sines with $K_{nn}=I_n^2/4$, $n\ge1$, $V_{ni}=I_{n-i}-I_{n+i}$. The equal signs use cosines with the plus sign, entries $\sqrt2 I_n$ to zero, and $V_{00}=I_0$. Only equal signs have an additional opposite-sheet constant with $V=1$. In the two constants the convolution has both diagonals $(I_0^2+\sigma)/4$ and off-diagonal $(1+\sigma)I_0/4$.

These rules follow by the indicated reflections and Fourier convolution. The two signed zero labels are distinct endpoint representations, even though their rotation weights are identical.

## 5. Spectral errors without cancellation in the tail

Use the nonnegative eigenvalue lists and append zeros. We give the error estimates because Newton cancellation would otherwise compromise the higher ranks.

For (2) retain $n\le J$, and exponentiate the **finite** matrix. First compress $A$ itself. The eigenvalues decrease individually by min–max. Their total decrease is at most
$$
 e^b\sum_{n>J}\sum_d K_{n,d}\le e^b \frac{I_{2J+2}(2b)}{1-(b/(2J+3))^2}.
$$
Indeed $a_u\le I_u(b)$, $\sum_j I_j(b)I_{k-j}(b)=I_k(2b)$, and $I_{j+1}(x)/I_j(x)\le x/(2j+2)$ by the power series. To replace the compressed $V$ by the exponential of the compression, note that a path from row $n$ to row $m$ via a discarded row needs at least $l=2J+2-n-m$ steps. The Taylor tail of each entry is at most $e^b b^l/l!$ since $\|M\|\le2$ and the entries of $M$ are nonnegative. Thus the additional eigenvalue $\ell^1$ error is at most
$$
 e^b\sum_{n,m\le J}
 \left(\sum_d\sqrt{K_{n,d}}\right)
 \left(\sum_d\sqrt{K_{m,d}}\right)\frac{b^{2J+2-n-m}}{(2J+2-n-m)!}.
$$
Use the trace norm bound by the sum of absolute entries and the eigenvalue variation bound for self-adjoint matrices. Equivalently split the matrix error into positive and negative parts and apply min–max twice. This controls the signed effect of replacing the exponential.

For the Fourier blocks truncate at $|n|\le N$ with $N$ larger than all retained windings. The convolution preserves the cutoff, so this is a compression of $A$. Its trace loss is at most $2 e^b I_0(b) I_{N+1}(b)/(1-b/(2N+4))$, using the same series bound. Opposite-sheet scalar blocks have no loss. If $h$ is the largest label retained, each omitted pair with larger label $s=h+2,h+4,\ldots$ has half trace at most $e^b I_s(2b)$ by the convolution identity and the explicit diagonals. There are at most $s/2+2$ such unordered pairs at $s$. Thus the total discarded clock $\ell^1$ cost is bounded by
$$
              \sum_{s=h+2,h+4,\ldots}(s/2+2)\,[e^b I_s(2b)]^{2T}.
$$
The code sums a geometric majorant using ratio $(b/(h+3))^{4T}$ on the power alone.

Given a retained half-list error $\epsilon$, let $c_j$ denote the computed half power trace. The error for the time-$T$ half list is at most $d=T\epsilon(\sqrt{c_2}+\epsilon)^{T-1}$. Therefore the corresponding product list has error at most $d(2c_T+d)$, which also works for the subset of indices $i\le j$ in a symmetric square. For a product of two distinct lists use $d_1(c_{T,2}+d_2)+c_{T,1}d_2$. Sum all costs to give $\Delta$. If $\widehat e_j$ is computed from the finite lists, take $U_0=1$ and
$$
       |e_j-\widehat e_j|\le\Delta U_{j-1},\qquad
                 U_j=\widehat e_j+\Delta U_{j-1}.
$$
Indeed enlarge each list to the componentwise maximum in the given matching. Each increase in $e_j$ is at most the sum of coordinate increases times $e_{j-1}$ of that maximum. This proves the recurrence inductively. Only the finite traces enter alternating sums.

The [replay](scripts/wilson_missing_exchange.py) uses 216-bit Arb, $N=36$ and $(J,h)=(14,8),(15,8),(16,10),(18,12),(22,16)$ in increasing order of coupling. The output intervals are integers scaled by $10^8$. The option `--bits 264 --extended` adds one to $J,N$ and two to $h$. All 180 old-rule and corrected enclosures intersect those from the increased cutoffs.

## 6. Additional checks on the interpretation

* For the clock list $(1,1-\delta,\varepsilon)$ the two limits at fixed $\varepsilon$ as $\delta\to0$ are $(1+2\varepsilon)/(2+\varepsilon)^2$ and $\varepsilon/((2+\varepsilon)(1+2\varepsilon))$. The forms $1/4,\varepsilon/2$ require a further small-$\varepsilon$ approximation.
* The stress test at lines 657–686 selects some nonnegative terms on each side. Comparing those finite subsums does not measure the slack in the full spectral inequality. The [general proof](WILSON_INVARIANT_MULTIPLICITY.md) is independent of those values.
* The photon calculation takes **$T=10$** in the code, although the report states 4. With precisely one modeled level per signed-permutation orbit below 2, including the vacuum, the $P=16$ rank-one values are in $[.77089685,.77089686]$ at 10 and $[.70348382,.70348383]$ at 4. These free dispersion data do not identify either interacting gauge theory's spectrum.
* In that model, for a fixed positive energy cutoff below the maximal pair energy the count grows as $\Theta(P^3)$ by counting a fixed neighborhood of momentum zero and dividing by at most 48. At **fixed** $T$, $g_{L_R}\to\log(R+1)/T$ for each fixed $R$. Indeed $p_1\to\infty$, the largest weight is at most one, and the probability of a collision in $R+1$ independent draws with normalized weights is $O_R(1/p_1)$. Thus $j!e_j/p_1^j\to1$ at both ranks. At the **growing** clock $T=P^5$ the first $R$ nonvacuum energies are $O_R(P^{-1})$, by taking fixed integer momenta, and the list has polynomial size. The elementary ratio bound of the cube test gives $g_{L_R}\to0$ there.

All the calculations here concern auxiliary examples. The needed invariant estimate in the refining four-dimensional Wilson measure remains open.


**Cross-check.** [Route E's subsequent Wave 166 report](mass_gap_swarm_20261221/route_e_redteam/AUDIT_WAVE166_MH3W_MH1AI_AND_OPENAI_314_317.md) also flags the unequal blocks, the $U(1)$ parity, and the photon clock. Its count of $SU(2)$ failures agrees with the fundamental-character calculation. On the curvature issue in the same report see [the full-gradient test](WILSON_INVARIANT_CURVATURE.md).
