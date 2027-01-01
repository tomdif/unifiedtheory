# A local covariance test at half the spatial period

[Two cuts and temporal insertions](WILSON_CLOCK_CURVATURE.md) · [Vacuum pressure](WILSON_ASPECT_PRESSURE.md) · [Arithmetic](scripts/wilson_clock_curvature.py) · [Lean audit](UnifiedTheory/Audit/WilsonClockCurvature.lean)

On an elongated box, a weighted average of spatial sums of two local observables gives an exact log partition ratio. The time separation is comparable to the two shorter spatial sides. Under the hypotheses below, an upper bound of order $1/\log L$ with an explicit constant on the dimensionless average would imply the gap. We derive the criterion and a necessary signal in the absence of a gap. **The upper bound on the actual Wilson correlations remains open.**

There is also a [six-integral test](WILSON_RECTANGLE_DEFICIT.md) with every side between $L$ and $4L$. Its [three-clock upper bound](WILSON_THREE_CLOCK_SCORE.md) uses only ordinary plaquette covariances at homogeneous couplings. For the elongated geometry below, the [entropy estimate](WILSON_LOCAL_SUPPRESSION.md) permits averaging over time periods.

## 1. Three time periods

Take the ordinary periodic isotropic four-dimensional $SU(2)$ Wilson measure in all sectors with probability Haar and the same bare coefficient $b$ on every shape of a reference. Work with $n=n_j=2^{j-1}n_1$ ticks, $4\mid n_1$, $n_1/D\to L_1>0$ with $D$ ticks per physical unit, $L=L_j=2^{j-1}L_1$. Put
$$
 s=n/2,\qquad m=m_j=j^2,\qquad Z(t)=Z(t,mn,n,n),\qquad
 \Xi_{j,R}=\log\frac{Z(s)Z((2R-1)s)}{Z(Rs)^2}.
$$
Use $\mathcal U$ for upper limits with mesh refinement first at each fixed geometry, then the large physical reference, or use a common extraction. In particular $m$ is fixed throughout the limits at index $j$.

For the **field implication**, use the [common physical rectangular limits](WILSON_PRESSURE_DYNAMICS.md#1-same-coefficient-pressures) including the one-cube bound A6, the [directional comparison A76](WILSON_ASPECT_PRESSURE.md#3-comparing-two-different-thresholds), and the spectral growth, propagation and field hypotheses of [the dyadic aspect argument](WILSON_ASPECT_PRESSURE.md#5-two-ways-to-apply-the-result). Either line suffices for separation of zero from the positive spectrum,
$$
 \boxed{\begin{aligned}
      \limsup_j\mathcal U\Xi_{j,7}/j&\le1/3 ,\\
      \limsup_j\mathcal U\Xi_{j,2}/j&\le1/20 .
 \end{aligned}}                                                 \tag{1}
$$
For example take the joint law of two opposite spatial cuts at time period $s$ and compare it with that at period $13s$ on the same elongated spatial box. An eventual lower bound $e^{-j/6}$ on the limiting overlap $1-\mathrm{TV}$ suffices by [the affinity identity](WILSON_CLOCK_CURVATURE.md#1-what-to-measure). For periods $s$ and $3s$ the corresponding sufficient lower bound is $e^{-j/40}$. Both decay as fixed powers of physical length.

The factor $j^2$ is a choice. For any positive integers $m_j$ with $j\log(2j)/m_j\to0$, replace $\Xi_{j,R}/j$ in (1) by $j\Xi_{j,R}/m_j$. At $m_j=j^3$ any inverse polynomial overlap in physical length suffices for either pair.

## 2. From local terms to the ratio

The identities here are **finite-cutoff** statements. Use the [marked step construction](WILSON_CLOCK_CURVATURE.md#5-a-covariance-of-bounded-local-terms) on a ring of $q\ge4$ even base steps with spatial volume $V=mn^3$. Place the two steps in reflected positions. Use independent interpolation parameters $v,w\in[0,1]$, one per step. At zero a step is the original Wilson step, using the product of three temporal connectors. At one it is three successive Wilson steps through two new slices. Thus for the augmented integral $G(v,w)$,
$$
 G(0,0)=Z(q),\quad G(1,0)=G(0,1)=Z(q+2),\quad G(1,1)=Z(q+4).
$$
The scores of the two steps have the form $D_i=b\sum_x d_{i,x}$. At site $x$, $d_{i,x}$ is the sum of the nine new temporal and six interior spatial real plaquette parts minus the three direct temporal parts, anchored in the positive spatial directions. For the direct parts use the product connectors. These gauge-invariant terms have bounded support in ticks and $|d_{i,x}|\le18$.

Differentiate the compact integral and integrate $\partial_v\partial_w\log G$ over the unit square. Spatial translation invariance gives
$$
 \begin{aligned}
 d(q)&=\log\frac{Z(q)Z(q+4)}{Z(q+2)^2}
     =\int_0^1\!\!\int_0^1\operatorname{Cov}_{v,w}(D_0,D_1)\,dv\,dw ,\\
 C_q(r)&=b^2\int_0^1\!\!\int_0^1
              \operatorname{Cov}_{v,w}(d_{0,0},d_{1,r})\,dv\,dw ,\\
 W(q)&=q^5\sum_{r\in\mathbb Z_{mn}\times\mathbb Z_n^2} C_q(r)
          =\frac{q^5}{V}d(q)\ge0 .
 \end{aligned}                                                    \tag{2}
$$
The sign in (2) follows from log convexity of $Z$. Only the spatial sum after integration needs to be nonnegative. There is no pointwise sign assumption on a mixed covariance. The two-parameter integral preserves cancellations, and there is no uniform smallness requirement on the individual $d(q)$.

For any fixed integer $R\ge2$ let $h=(R-1)s/2$ and for $0\le k\le 2h-2$ write $q_k=s+2k$, $w_k=\min(k+1,2h-1-k)$. Form
$$
 T_R=\sum_k w_k/q_k^5,\quad
 \bar W_{j,R}=\frac{1}{T_R}\sum_k\frac{w_k W(q_k)}{q_k^5},\qquad
 \frac{\Xi_{j,R}}{m}=n^3 T_R\bar W_{j,R}.                      \tag{3}
$$
The last equality follows by telescoping the differences (2) over an $h$ by $h$ square. Set $A_R=1-2/R^3+(2R-1)^{-3}$. For $f(x)=x^{-3}$,
$$
 \frac{48}{(q+2)^5}\le
 f(q)-2f(q+2)+f(q+4)
 =\int_0^2\!\!\int_0^2\frac{12}{(q+u+v)^5}\,du\,dv
 \le\frac{48}{q^5}.
$$
The lower bound is Jensen's inequality. Telescope again and use $n=2s$ to obtain
$$
 \frac{A_R}{6}\le n^3 T_R\le (1+2/s)^5\frac{A_R}{6}.
$$
Consequently $\mathcal U(\Xi_{j,R}/m)=(A_R/6)\mathcal U\bar W_{j,R}$ exactly. Since $A_7<1$ and $A_2=85/108$, either bound below suffices for (1),
$$
 \boxed{\begin{aligned}
      \limsup_j j\,\mathcal U\bar W_{j,7}&\le2 ,\\
      \limsup_j j\,\mathcal U\bar W_{j,2}&\le3/8 .
 \end{aligned}}                                                 \tag{4}
$$
For the second line $(85/648)(3/8)=85/1728<1/20$. Only a weighted mean over the indicated time separations is needed. Section 4 improves both constants.

## 3. Recovering the vacuum estimate

Use a common physical extraction and take $S=L/2$. Write $p_k$ for the limiting pressure above bulk with $k$ finite periods, as in [the wide-box comparison](WILSON_BULK_TRACE.md#1-normalization-and-main-estimate). For concise expressions use
$$
 P(x_1,\ldots,x_k)=L^4 p_k(x_1 L,\ldots,x_k L),\quad
 X_j=P(1,1,1,1),\quad c_j=P(1,1,1),\quad B_j=\tfrac14 P(1/2,1,1).
$$
$P$ uses the units of index $j$. For a list $U$ of at most two entries each at least one, and $t\ge1/2$, the [inverse-square comparison](WILSON_CLOCK_CURVATURE.md#2-how-earlier-sizes-bound-a-longer-clock) gives
$$
 P(t,U)\le P(U)+\frac{P(1/2,U)-P(U)}{4t^2}
          \le P(U)+\frac{B_j-P(U)/4}{t^2}.                     \tag{5}
$$
The empty list has value zero. Consequently $P(1)\le B_j$, $P(1,1)\le7B_j/4$ and $c_j\le3B_j$. As in the same comparison, enlarging all sides costs at most the added volume times the largest slope per spectator volume, so $X_{j+1}\le X_j+15 c_j$.

Define $H(t)=t L^3 p_3(t,L,L)$ and $g(t)=H(t)-t L^3 p_2(L,L)$ with $t$ now a physical time. By (5) and the corresponding comparison between any two times,
$$
 g(S)=2B_j-\tfrac12 P(1,1)\ge\tfrac98 B_j,\qquad
 0\le g(uS)\le g(S)/u\quad(u\ge1).
$$
Also $g$ is convex by log convexity and passage to infinite length in the long spatial direction. For $R=7$ the second difference of $g$ at $S,7S,13S$ is at least $5g(S)/7$. For $R=2$ use [the interpolation at $3S/2$](WILSON_CLOCK_CURVATURE.md#6-using-just-the-first-three-multiples-on-a-longer-box) to get at least $g(S)/9$.

Write the log partition above bulk at time $t$ on the elongated shape as $mH(t)+Y_m(t)$, with $Y_m(t)$ the log trace in Perron units along the long side. Monotonicity of this trace in its clock and the slope bound on the original cube imply
$$
 0\le Y_m(RS)\le Y_1(RS)
      \le X_j+(R/2-1)c_j .
$$
In the second difference the linear term of $H$ cancels. Drop both nonnegative endpoint residuals. For $\xi_{j,R}$ the extracted limit of $\Xi_{j,R}$, the two comparisons above give
$$
 (45m/56-15) B_j\le \xi_{j,7}+2X_j,\qquad
 (m/8) B_j\le \xi_{j,2}+2X_j .                                   \tag{6}
$$

For either inequality put $b_i=iB_i$ and multiply by $j/m$. Fix a starting index $i_0$ above all rectangular thresholds. Use $X_j\le X_{i_0}+45\sum_{i=i_0}^{j-1} b_i/i$. The sum of the coefficients of earlier $b_i$ on the right is $90(j/m)\sum_{i=i_0}^{j-1}1/i=o(1)$, and the coefficient on the left tends to a positive number. If $\limsup j\xi_{j,R}/m$ is finite, division gives $b_j\le C+\tfrac12\max_{i_0\le i<j} b_i$ eventually. Induction bounds $b_j$, so $X_j=O(\log j)$ and $jX_j/m\to0$.

Thus (1) gives $\limsup b_j\le56/135$ or $\limsup b_j\le2/5$, respectively. Both are strictly below $32/77$. Equation (5) is exactly the input needed in [the mixed-box argument](WILSON_ASPECT_PRESSURE.md#5-two-ways-to-apply-the-result), with its $D_j$ replaced by $B_j$ and the next index used for the last side. The vacuum correction is $O(1/j)$ throughout the doubling by (5), and its integral against $d\log L$ on that interval is at most $(231/128)\max_{j\le i\le j+2}B_i$. The cumulative coefficient is strictly below $3/4$. The [scale closure argument](WILSON_SCALE_CLOSURE.md#1-statement-and-normalization) now applies even with the growth exponent $4/3$. This proves (1) under the stated hypotheses.

## 4. A sharper bound from the next size

The same conclusion holds for any fixed integer $R\ge2$ if
$$
 \boxed{\displaystyle
 \limsup_j\frac{j}{m_j}\mathcal U\Xi_{j,R}\le\frac{36}{53}\lambda_R,
 \quad\text{equivalently}\quad
 \limsup_j j\,\mathcal U\bar W_{j,R}\le\frac{216\lambda_R}{53 A_R},
 \qquad \lambda_R=\left(\frac{2R-3}{2R-1}\right)^2 .}            \tag{7}
$$
Use the [strict exponent improvement](WILSON_SCALE_MARGIN.md) at equality. In particular the $1/3$ in (1) works already at $R=4$, and $1/2$ works at $R=8$. With just $s,2s,3s$ one may take $4/53$ in place of $1/20$ or $1/2$ in place of $3/8$ in (4).

**Proof.** Interpolate $g(RS)$ between $(R-1/2)S$ and $(2R-1)S$. The first value is at most $2g(S)/(2R-1)$ and its interpolation weight is $(2R-2)/(2R-1)$. Thus the second difference is at least $\lambda_R g(S)$, after dropping a nonnegative multiple of the last value. As in (6),
$$
 m\lambda_R g(S)\le\xi_{j,R}+2X_j+(R-2)c_j .
$$
The boundedness proof still works by $g(S)\ge9B_j/8$ and $c_j\le3B_j$ for this fixed $R$. We can now use the next size in a sharper estimate without requiring any induction from future indices.

In the units of index $j$, $P(1,2,2)=B_{j+1}/4$ exactly. Hence $P(1)\le B_{j+1}/4$ and (5) gives
$$
 P(1,1)\le B_j+\tfrac3{16}B_{j+1},\qquad
 g(S)\ge\tfrac32 B_j-\tfrac3{32}B_{j+1}.
$$
Pass along a subsequence attaining $\beta=\limsup b_j$ and use $\limsup jB_{j+1}\le\beta$. This proves
$$
 \tfrac{45}{32}\lambda_R\beta\le\limsup_j j\xi_{j,R}/m_j .         \tag{8}
$$

Put $M=\max_{j\le i\le j+2}B_i$. In the [four spatial chords](WILSON_ASPECT_PRESSURE.md#5-two-ways-to-apply-the-result) let $h_k$ be $2^k$ times $P$ on three sides with $k$ entries equal to two and the rest one. Then
$$
 \begin{aligned}
 h_0&\le B_j+\tfrac34 P(1,1)\le\tfrac{121}{64}M,\\
 h_1&\le 2[B_j+\tfrac34 P(1,2)]\le\tfrac{19}{8}M,\\
 h_2&=B_{j+1}\le M,\qquad
 h_3=c_{j+1}/2\le\tfrac{121}{128}M .
 \end{aligned}
$$
For $h_1$ use $P(1,2)\le P(1,2,2)$. The integral per doubling is at most $(h_0+h_1+h_2+h_3)/4\le(795/512)M$. Thus $\beta\le128/265$ suffices since $(795/512)(128/265)=3/4$. Apply (8) to obtain (7).

## 5. What a surviving signal must do

For $R=2$, (7) gives a **necessary** inequality if positive physical energies accumulate at zero under the same hypotheses,
$$
 \limsup_j j\,\mathcal U\bar W_{j,2}>
       \frac{2592}{4505}>\frac12.                                \tag{9}
$$
This concerns the three shortest clock multiples only. A more local sufficient estimate uses the shortest periodic representative of $r$ and
$$
 J_{j,2}=\max_{k,r}(q_k^2+|r|^2)^4\, C_{q_k}(r).
$$
It is enough that
$$
 \limsup_j j\,\mathcal U J_{j,2}\le\frac{4}{\pi^2}.
$$
Indeed $q^5\sum_r(q^2+|r|^2)^{-4}$ is bounded above by the sum over all of $\mathbb Z^3$, which tends to $\int_{\mathbb R^3}(1+|x|^2)^{-4}dx=\pi^2/8$ by Riemann sums and the integrable tail. This is uniform for $q\ge s$ as $s$ tends to infinity. The resulting bound in (9) would be at most $1/2$. The condition is one-sided and uses the integrated covariance in (2). The trivial estimate from $|d_{i,x}|\le18$ gives only $|C_q(r)|\le324b^2$, with no decay in separation.

**An ordinary Wilson measurement.** There is also an exact version of (2) with no interpolation of the measure. Use the original ring of length $q+4$ at the corner $(1,1)$. Read the real plaquette parts and direct loops on the two three-step segments and set
$$
 p_{i,x}=\exp[-b(18+d_{i,x})]\in[e^{-36b},1],\qquad
 P_i=\prod_x p_{i,x}.
$$
Reweighting deletes one segment's two extra layers. Integrating the spare spatial variables and two redundant connectors at each site gives
$$
 \mathbb E P_i=e^{-18bV}\frac{Z(q+2)}{Z(q+4)},\qquad
 \mathbb E P_0P_1=e^{-36bV}\frac{Z(q)}{Z(q+4)} .
$$
Thus $d(q)=\log(1+\operatorname{Cov}(P_0,P_1)/(\mathbb E P_0\,\mathbb E P_1))$ exactly. Equivalently attach independent coins given the field, with success chances $p_{i,x}$, and take $A_i$ to mean all successes in segment $i$. Then $e^{d(q)}=\Pr(A_1\mid A_0)/\Pr(A_1)$. This removes the modified measures at the cost of a relative estimate on extensive events whose probabilities can be very small. It gives no reduction to unconditioned two-plaquette correlations on the original ring.

## 6. A one-step energy test on the ordinary transfer

Let $\rho$ be the largest transfer eigenvalue with time as clock on the spatial box $(mn,n,n)$. Write $z(t)=Z(t)/\rho^t$. For the same permitted $m_j$ define
$$
 E_j=s\log\frac{z(s)}{z(s+1)} .
$$
The same gap conclusion holds if
$$
 \boxed{\displaystyle\limsup_j (j/m_j)\mathcal U E_j\le36/53 .}    \tag{10}
$$
In particular an upper bound of the same size on $s$ times the mean energy above the vacuum in tick units suffices. This follows from Jensen applied to $\sum_i p_i e^{-e_i}$ with $p_i=(\lambda_i/\rho)^s/z(s)$ and $e_i=-\log(\lambda_i/\rho)$ on the nonzero spectrum.

To see (10), fix $0<\epsilon\le1$ and take $t=s+\lfloor\epsilon s\rfloor$. By convexity $\log z(s)-\log z(t)\le\epsilon E_j$. In the limit the coefficient of time that is subtracted to normalize this trace, after the common bulk subtraction, is $mL^3 p_3(mL,L,L)\ge mL^3p_2(L,L)$. Hence the left side is bounded below in the limit by
$$
 m[g(S)-g((1+\epsilon)S)]-Y_m((1+\epsilon)S)
     \ge \frac{m\epsilon}{1+\epsilon}g(S)-Y_1((1+\epsilon)S).
$$
Enlarging the three spatial sides of the cube of side $S=L_{j-1}$ and then increasing time by $\epsilon S$ gives
$$
 Y_1((1+\epsilon)S)\le X_{j-1}+7c_{j-1}+\epsilon c_j/2.
$$
First use $\epsilon=1$ for boundedness of $jB_j$ exactly as for (6). For any fixed $\epsilon$ the last display then contributes $o(1)$ after multiplication by $j/m_j$. Along the subsequence in (8) this gives
$$
 \frac{45}{32(1+\epsilon)}\beta
       \le\limsup_j(j/m_j)\mathcal U E_j .
$$
Send $\epsilon$ down to zero to conclude. This does not exchange a spectral derivative with a continuum limit. The normalization $\rho$ still requires a ground-state estimate.

## 7. Size of the outstanding estimate

We can identify two different sources of growth on any one common extraction without assuming (1). Set $U_j=\xi_{j,R}/m_j$, so $U_j$ also equals $A_R/6$ times the extracted dimensionless covariance average by (3). Write $D_\infty=\lim_{t\to\infty} t^2p_1(t)$ and $F_2(t)=t^4p_2(t,t)$.

**Growth like the area.** With the one-cube bound and directional comparison,
$$
 \boxed{\displaystyle
 \lambda_R D_\infty
 \le\liminf_j U_j/L_j^2
 \le\limsup_j U_j/L_j^2\le2D_\infty .}                           \tag{11}
$$
In particular $U_j=o(L_j^2)$ is equivalent to $D_\infty=0$.

For the proof, let $K_j=g(S)-2g(RS)+g((2R-1)S)$. By §4 and monotonicity, $\lambda_R g(S)\le K_j\le g(S)$. The [wide-box estimate](WILSON_BULK_TRACE.md#1-normalization-and-main-estimate) gives $X_j,c_j=O(L^2)$. Thus $U_j=K_j+O_R(L^2/m_j)$ by bounding all three residuals as in §§3 and 6. For any fixed $T$ above the pressure threshold and $S>T$, compare $S$ with $T$ at spectators $L,L$,
$$
 \frac{g(S)}{L^2}\le 2T^2[p_3(T,L,L)-p_2(L,L)] .
$$
Send $L$ to infinity, then $T$ to infinity. For the other direction, $g(S)/L^2\ge 2 S^2p_1(S)-F_2(L)/(2L^2)$. The [triangular estimate](WILSON_PRESSURE_DYNAMICS.md#2-a-triangular-pressure-comparison) gives $F_2'(t)\le4t^3p_1(t)$ almost everywhere with local absolute continuity. Integrating from a fixed large time yields $\limsup F_2(L)/L^2\le2D_\infty$. This proves (11).

**A constant contribution.** Assume additionally $\int^\infty t^3p_1(t)\,dt<\infty$. Then [the residual theorem](WILSON_PRESSURE_DYNAMICS.md#4-the-residual-at-faster-thermal-decay) gives $F_2(t)\to\kappa\ge0$, $t^4p_1(t)\to0$, $\limsup c_j\le3\kappa$ and $P(1/2,1)\to4\kappa$. In this regime
$$
 \boxed{\displaystyle
 \tfrac32\lambda_R\kappa
 \le\liminf_j U_j
 \le\limsup_j U_j\le4\kappa .}                                   \tag{12}
$$
In particular $U_j\to0$ is equivalent to $\kappa=0$ in this case. Neither implication supplies the rate $O(1/j)$.

Indeed $X_j=O(j)$ by the cube increment bound, so the three residuals contribute $O_R(j/m_j)=o(1)$. The lower bound follows from $2g(S)\ge P(1/2,1)-P(1,1)$. For the upper bound apply the directional comparison separately in the two length-$L$ spectators from $S=L/2$. Each replacement weights the shorter side by $1/4$ and the infinite side by $3/4$. This gives
$$
 P(1/2,1,1)\le c_{j-1}+6F_2(S)+9S^4p_1(S).
$$
Subtract $P(1,1)$ and halve to get $\limsup g(S)\le4\kappa$, as required.

**Controls for both orders of growth.** For $m=j^2$ the [companion rectangular family A81](../yang_mills_mass_gap/circle/plaquette_gap_20261211/physical/gap/sharp.md#2-a-rectangular-family) has $D_\infty=\pi/12$. At time $uL/2$ its four modular arguments after the spatial inversions there are $u/(2mL^2)$, $uL^2/(2m)$ and twice $umL^2/2$. Invert the first and use the large-argument expansion to obtain $\log Z/(mL^2)\to D_\infty(2/u+u)$. In particular
$$
 U_j/L^2\longrightarrow 2D_\infty(1-2/R+1/(2R-1)).
$$
This approaches the upper coefficient of (11) as $R$ increases.

A limitation of rectangular proofs can be seen in the [modular example](WILSON_PRESSURE_DYNAMICS.md#5-a-nonzero-residual-with-vanishing-one-period-pressure). With $\kappa=\pi/12$ and $u>0$ fixed, the three modular arguments at time $uL/2$ are $um/2,u/(2m),u/(2m)$. Inversion yields
$$
 \lim_{m\to\infty}m^{-1}\log Z(uL/2,mL,L,L)=\kappa(u/2+4/u).
$$
The linear part cancels but $\xi_{j,R}/m_j\to4\kappa(1-2/R+1/(2R-1))>0$ despite identically zero one-period pressure above bulk. The coefficient here approaches the upper one in (12) as $R$ increases. Both controls concern abstract spectra. The latter has no specified local Wilson scores and [fails additional Wilson translation tests](WILSON_PRESSURE_DYNAMICS.md#6-wilson-translations-exclude-the-exact-residual-example).

The [finite checks](scripts/wilson_clock_curvature.py) include rational comparisons for (3)–(9) and a two-state control for the ordinary-ring deletion identity. The [Lean audit](UnifiedTheory/Audit/WilsonClockCurvature.lean) covers selected scalar steps, including (6), the two basic margins, the improved chord inequalities and the threshold in (9). The covariance bounds for the Wilson theory, analytic pressure comparisons, limits and field implication are outside the audit.
