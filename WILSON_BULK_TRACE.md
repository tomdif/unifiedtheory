# Thermal traces on wide spatial boxes

[One-period pressure](WILSON_PRESSURE_DYNAMICS.md) · [Aspect test](WILSON_ASPECT_PRESSURE.md) · [Companion A76–79](../yang_mills_mass_gap/circle/plaquette_gap_20261211/physical/gap/exterior.md#4-all-thermal-weights-at-once) · [Checks](scripts/wilson_bulk_trace.py) · [Record](data/wilson_bulk_trace.json)

On a spatial cube of side $P$ at physical time $t\le P$, the log thermal trace in Perron units differs from the infinite-volume prediction by at most $C tP$. The estimate is uniform in the aspect ratio after extraction. It gives a summable error in the normalized trace and an integrated estimate for the mean energy at $t=P/j^3$, $P=2^j P_0$. No small thermal seed or mixing estimate is assumed. We use the one-reference pressure hypothesis and the analytic rectangular comparison specified below.

The leading coefficient $D$ on a common extraction exists and is nonnegative. Its value and whether it is zero for the Wilson theory are open here. A positive value would force near-uniform thermal occupation of a growing set of momentum residues in all three directions. Even $D=0$ would leave the quantitative bound required by the gap test unresolved.

The [rational shift identity](WILSON_SKEW_AREA.md) recovers this coefficient from a single translation character in the thermodynamic limit. The [fixed rectangles](WILSON_RECTANGLE_DEFICIT.md#7-an-upper-bound-and-a-necessary-contribution-from-thermal-pressure) give an alternative test using only ordinary integrals.

## 1. Normalization and main estimate

Use the ordinary periodic isotropic four-dimensional $SU(2)$ Wilson integrals in all sectors. The actual bare coefficient is common to the auxiliary rectangles at each cutoff. Assume the [single reference bound A6](../yang_mills_mass_gap/circle/plaquette_gap_20261211/physical/gap/directions.md#1-input-and-conclusions) and a common rectangular extraction with the spectral and analytic comparison [A69–76](../yang_mills_mass_gap/circle/plaquette_gap_20261211/physical/gap/exterior.md). These are the hypotheses of [the one-period calculation](WILSON_PRESSURE_DYNAMICS.md#1-same-coefficient-pressures). All large-size conclusions below take mesh limits first at each fixed physical geometry. We give no joint mesh and volume error estimate.

Let $p_k$ denote the limiting pressure above infinite-volume bulk, per physical four-volume, with $k$ finite periods and the rest infinite. In $p_k(t)$ all $k$ finite lengths equal $t$. The infinite periods are commuting infima, and $p_0=0$. Choose $R$ strictly above the reference and the rectangular thresholds. For $P\ge t\ge R$ put
$$
 \begin{aligned}
 X(t,P)&=tP^3p_4(t,P,P,P),& c(P)&=P^4p_3(P),\\
 Y_P(t)&=\log z_P(t)=X(t,P)-(t/P)c(P),&
 Q_P(t)&=tY_P(t)/P^3,\\
 d(t)&=t^2p_1(t),& D&=\lim_{t\to\infty}d(t).
 \end{aligned}
$$
Here $z_P(t)=\sum_i e^{-t E_i(P)}$ is the extracted trace in units of the Perron eigenvalue, with nonnegative excitation energies in physical units. The identity for $Y$ uses the [infinite-clock identification](WILSON_PRESSURE_DYNAMICS.md#1-same-coefficient-pressures). In particular the vacuum subtraction depends on $P$. By A76, $d$ is nonincreasing, so $D$ exists on this extraction. Different extractions need not be identified.

Take $C_0\ge R^2p_4(R)$ and write $\rho=t/P$. Then
$$
 \boxed{\displaystyle
    -3C_0\rho^2\le Q_P(t)-d(t)\le 6C_0\rho^2 .}                  \tag{1}
$$
In particular the upper bound on $Y_P(t)$ is $tP^3p_1(t)+6C_0tP$. If $P_j=2^j P_0$ and $t_j=P_j/j^3$, then
$$
 Y_{P_j}(t_j)=P_j^2 j^3\,[d(t_j)+O(j^{-6})],\qquad
 \lim_{j\to\infty}\frac{Y_{P_j}(t_j)}{P_j^2 j^3}=D .
$$
If one takes a supremum over a common set of extractions with a uniform $C_0$, the same estimate (1) holds for the two suprema. The limit on the right then uses $\lim_{t\to\infty}\sup d(t)$ by monotonicity. The stronger statements below use one common extraction throughout.

## 2. A two-sided remainder

Define the nonnegative coefficients
$$
 \begin{aligned}
 A(t)&=c(t)/t^2,& E(t)&=X(t,t)/t^2,\\
 M_2(t)&=t^2[p_2(t)-p_1(t)],&
 M_3(t)&=t^2[p_3(t)-p_2(t)] .
 \end{aligned}
$$
We claim the following more precise version, suppressing argument $t$ on the right.
$$
 \boxed{\begin{aligned}
 0\le Q_P(t)-d(t)+\rho^2 A(P)
 &\le \rho^3(E-d)\\
 &\quad +3\rho^2(1-\rho)[(2-\rho)M_2+\rho M_3] .
 \end{aligned}}                                                   \tag{2}
$$
The expression in the middle equals $t^2[p_4(t,P,P,P)-p_1(t)]$, giving the lower bound. For the upper bound use A76 with at least one infinite axis. For $k\le3$, $x\ge s\ge R$ and spectator list $U$ of length $k-1$ this gives
$$
 p_k(x,U)\le (s/x)^2p_k(s,U)+[1-(s/x)^2]p_{k-1}(U).
$$
First use $s=R$ to obtain $d,M_2,M_3\le C_0$ and $A=d+M_2+M_3\le3C_0$. In each finite direction the log partition after bulk subtraction is convex and its derivative is at most the asymptotic slope in that direction. The [real length spectral expansion](WILSON_ENTROPY_SEED.md#2-limits-clocks-and-a-binary-comparison) gives continuous partial derivatives on the interior by secant squeezing. Consequently
$$
 \frac{d}{dL}X(L,L)\le4 L^3p_3(L)\le12C_0 L,\qquad
 \partial_L X(t,L)\le3 t L^2 p_3(t,L,L).
$$
The first inequality gives $E(t)\le6C_0$. For the second, apply the $k\le3$ comparison to the two $L$ periods in succession at $s=t$. With $u=t^2/L^2$,
$$
 p_3(t,L,L)\le (1-u)^2 p_1(t)+2u(1-u)p_2(t)+u^2p_3(t).
$$
It follows that
$$
 \partial_L [X(t,L)-tL^3 p_1(t)]
       \le3t[(2-u)M_2(t)+uM_3(t)] .
$$
Integrate from $L=t$ to $P$ and use $\int_t^P u\,dL=\rho(P-t)$. Multiplying by $t/P^3$ proves (2), including the initial value. With the uniform bounds just proved, its right side is at most $6C_0\rho^2$. Subtract $\rho^2 A(P)$ to get (1).

There is an improvement when $D=0$. The [integrated bound (5)](WILSON_PRESSURE_DYNAMICS.md#2-a-triangular-pressure-comparison) gives
$$
 A(t)\le O_R(t^{-2})+\frac{12}{t^2}\int_R^t s(1-s^2/t^2)d(s)\,ds .
$$
Thus $\limsup A(t)\le3D$ by splitting off any fixed initial interval. The cube derivative above gives $\limsup E(t)\le6D$. When $D=0$ all coefficients in (2) tend to zero, so the error in (1) is $o(\rho^2)$ uniformly over $P\ge t$ as $t\to\infty$.

## 3. An integrated energy estimate

Write
$$
 B_P(t)=\frac{t^2}{P^3}\langle E_i(P)\rangle_t
             =-\frac{t^2}{P^3}Y'_P(t),\qquad
 \frac{d}{d\log t}Q_P(t)=Q_P(t)-B_P(t).
$$
The brackets use thermal probabilities $e^{-tE_i(P)}/z_P(t)$. The derivative follows from a trace at an earlier clock. Let $C=6C_0$ with $C_0$ chosen positive. For $R\le a<b\le P/2$,
$$
 \boxed{\displaystyle
 \int_a^b|B_P(t)-Q_P(t)|\,\frac{dt}{t}
 \le d(a)-d(b)+2C(b/P)^2+6C(b-a)/P .}                            \tag{3}
$$
The absolute value matters. The two terms in the integrand may each have a positive limit. For $0<h\le1/2$, $(1+h)t\le P$, use the right secant of the convex $Y_P$ to get
$$
 B_P(t)-Q_P(t)\ge
 \frac{(1-h)Q_P(t)-Q_P((1+h)t)/(1+h)}h
 \ge-\frac{h d(t)}{1+h}-\frac{2C\rho^2}{h} .
$$
The second inequality uses (1) and monotonicity of $d$. Take $h=\rho$ to bound the negative part by $3C\rho$. Integrate the signed difference exactly, bound its two endpoints by (1) and add twice the integral of the negative part. This proves (3).

For $P_j,t_j$ of §1, take all sufficiently late consecutive intervals $[t_j,t_{j+1}]$ and use spatial side $P_j$ on each. They are disjoint apart from endpoints and $t_{j+1}/P_j\le2j^{-3}$. Hence
$$
 \sum_{j\ge J}\int_{t_j}^{t_{j+1}}|B_{P_j}-Q_{P_j}|\,d\log t
           \le d(t_J)-D+O(C/J^2).
$$
In particular the dissipation estimate pays for a single total drop of $d$, even as the spatial volume changes.

There is pointwise control as well. For $2R\le t\le P/2$, put $\delta=d(t/2)-d(t)$. The left secant at $(1-h)t$ for $0<h\le1/2$ gives
$$
 B_P(t)-Q_P(t)
    \le \frac{Q_P((1-h)t)/(1-h)-(1+h)Q_P(t)}{h}
    \le 2Ch+2\delta/h+2C\rho^2/h .
$$
Taking $h=\min(1/2,\sqrt{\delta/C+\rho^2})$ and using the lower bound above gives
$$
     |B_P(t)-Q_P(t)|\le6C\sqrt{\delta/C+\rho^2} .
$$
Indeed for $x=\sqrt{\delta/C+\rho^2}\in[1/2,\sqrt{5/4}]$ we have $1+4x^2\le6x$. Thus $B_P(t)\to D$ when $t\to\infty$, $t/P\to0$. At the clocks $t_j$ these discrepancies are square summable, since the intervals $[t_j/2,t_j]$ have bounded overlap eventually.

## 4. Momentum residues at the same clock

This part uses the actual Wilson spatial translations. In addition to the ordinary extraction, use mesh sizes divisible by $m$ on the spatial side at each fixed geometry. Rounding the ordinary side to these multiples leaves its limit unchanged. An order $m$ can be chosen separately at every geometry before refinement. On each spatial cube diagonalize the three commuting translations by $P/m$ simultaneously with the transfer. Along a further subsequence the character of each ordered level stabilizes because its range is finite. The earlier trace bound controls the tails at all later clocks, so this gives the sector traces with one common labeling for all those clocks. No continuity of momentum in $P$ is needed. Let $\pi_t(k)$ be the probability of the simultaneous momentum residue $k\in(\mathbb Z/m)^3$ under the thermal weights. For $2\le m\le P/(2t)$,
$$
 \boxed{\displaystyle
  |m^3\pi_t(k)-1|
    \le (m^3-1)\exp\left[
       -\frac{P^3}{t}\left(\frac34 d(t)-C\frac{t}{P}\right)\right] .}  \tag{4}
$$
In particular if $D>0$, $t\to\infty$, $t/P\to0$, the right side is at most $\exp[-(3D/4-o(1))P^3/t]$. This applies to every residue, including the trivial one. It gives no bound of that strength on **exact** zero momentum, which imposes more than a residue condition.

To prove (4), consider any nonzero element of the translation group and put an active coordinate first. The twisted closing has generators
$$
   (t,aP/q,y,z),\quad(0,P,0,0),\quad(0,0,P,0),\quad(0,0,0,P),
$$
where $2\le q\le m$, $\gcd(a,q)=1$, and $y,z$ are the other shifts. Choose $b$ with $ab=1\bmod q$. Replace the first two generators by
$$
  (bt,P/q,by,bz),\qquad(qt,0,qy,qz).
$$
The integer basis change has determinant of absolute value one since $ab-q\lfloor ab/q\rfloor=1$ for a positive representative $b$. Read the first spatial axis as time. The slice now has a skew spatial quotient generated by the second new generator and the last two original generators. Its transfer is positive. The in-slice spatial plaquettes enter as multiplication on the two ends, and the time links give the same positive kinetic factors and averaging over vertex gauges as on a rectangular slice. Dropping the unitary closing shift in the trace thus gives an upper bound. Now the original time reading has ordinary spatial periods $P/q,P,P$ and closing shift $(0,qy,qz)$. Dropping it gives the ordinary rectangle $(qt,P/q,P,P)$. These are the [two readings with transverse shifts](../yang_mills_mass_gap/circle/plaquette_gap_20261211/physical/swarm/transfer/swap_shift.md) at the same coefficient. The bound on the absolute value follows from the trace inequality in the first reading and the nonnegative ordinary integral after each shift is dropped. All four-volumes agree, so bulk subtraction cancels in the ratio.

Write $r=\min(qt,P/q)$, $l=\max(qt,P/q)$. Then $r\ge2t$, $P\ge l\ge\sqrt{Pt}$. By monotonicity of pressure and (2),
$$
 t^2 p_4(qt,P/q,P,P)\le t^2 p_4(r,l,l,l)
       \le (t/r)^2 d(r)+Ct^2/l^2\le d(t)/4+Ct/P .
$$
On the denominator $t^2p_4(t,P,P,P)\ge d(t)$. The twisted ratio is the Fourier coefficient of $\pi_t$ and the four-volume is $tP^3$. Inversion proves (4). For clocks meeting $P^2(1+\log t)=o(Y_P(t))$ the [companion large-momentum test](../yang_mills_mass_gap/circle/plaquette_gap_20261211/physical/swarm/sign/thermal_large_momentum.md) also gives lower bounds for selected large momentum labels at much finer resolution. The modulus range in (4) serves a different purpose.

## 5. Energy counts and information on the two complete cuts

**State counts.** Set $S=P^3/t$ and take $t\to\infty$ with $t/P\to0$. For each fixed $x>0$, the number $N_P$ of states of the extracted transfer counted with multiplicity obeys
$$
       \lim\frac{\log N_P(xP^3/t^2)}{S}=2\sqrt{Dx}.              \tag{5}
$$
For $D>0$ the same limit holds uniformly in every residue class of §4 if $m=o(P/t)$. Indeed for each fixed $s>0$, (1) gives $Y_P(st)/S\to D/s$. Equation (4) changes this limit by zero upon restriction to any such residue, since $\log m=o(S)$. For the upper count use $N_P(xS/t)\le e^{sxS}z_P(st)$ and minimize $sx+D/s$. When $D=0$ take $s\downarrow0$ after the limit and retain the vacuum for the lower bound on the total count. Otherwise tilt the probabilities by $e^{-stE_i}$, within the residue if applicable. The scaled log moment generating function of $tE_i/S$ at argument $uS$ tends to $D/(s-u)-D/s$ for $|u|<s$. Exponential Markov estimates at small positive and negative $u$ give concentration at $D/s^2$. For $s>\sqrt{D/x}$ and $0<y<D/s^2$, undo that tilt on $[y,x]$ to give a lower rate $D/s+sy$. Increase $y$ to $D/s^2$, then decrease $s$ to $\sqrt{D/x}$. This is the [thermal counting argument](../yang_mills_mass_gap/circle/plaquette_gap_20261211/physical/entropy/weyl.md#2-inverting-at-a-growing-energy) in the regime of decreasing energy density. The total energy budget still diverges.

**Opposite-cut information.** The following inequalities hold before extraction at an even integer clock $T$. Write $K$ for the positive gauge-projected transfer in Perron units and $z(T)=\operatorname{Tr}K^T$. Against probability Haar the joint and marginal densities are $w(x,y)=K^{T/2}(x,y)^2/z(T)$ and $p(x)=K^T(x,x)/z(T)$. Put $i=\log[w/(p\otimes p)]$. For $0<\alpha<1$ with $z((1-\alpha)T)$ finite,
$$
 \mathbb E_w e^{-i/2}\le z(T)^{-1/2},\qquad
 \mathbb E_w e^{\alpha i}\le
                 \frac{z((1-\alpha)T)}{z(T)^{1-\alpha}} .         \tag{6}
$$
The first bound tests $K^{T/2}$ on $\sqrt p$. For the second put $L=K^T/z(T)$ and $v_y(x)=\sqrt{w(x,y)/p(y)}$. Then $\|v_y\|_2=1$ and $\int v_y\otimes v_y\,p(y)dy=L$. In positive operator order,
$$
 L\le M_y,\qquad M_y=\text{multiplication by }p(x)/v_y(x)^2 .
$$
Indeed $|L(x,x')|\le\sqrt{p(x)p(x')}$ by the Gram inequality, and
$(\int |f|\sqrt p)^2\le\int |f|^2p/v_y^2$ by Cauchy–Schwarz. Each finite-cutoff density is continuous and strictly positive. The resolvent inequality
$(M_y+s)^{-1}\le(L+s)^{-1}$ for $s>0$ follows by conjugation and inversion. Integrate against $s^{-\alpha}ds$, using $\int_0^\infty s^{-\alpha}/(a+s)\,ds=c_\alpha a^{-\alpha}$ for $a>0$. Test on $v_y$ and average over $p(y)dy$. The left side after division by $c_\alpha$ is $\mathbb E e^{\alpha i}$. The right side is $\operatorname{Tr}L^{1-\alpha}$ by the spectral expansion and nonnegative integration, including zero eigenvalues via the resolvent. This gives (6).

By Jensen and the right derivative at zero, the mutual information is between $\log z(T)$ and the Shannon entropy of the thermal eigenvalue weights. The latter is $\log z(T)-T(\log z)'(T)$, using a finite earlier trace. On the common extraction these two endpoints divided by $S$ converge to $D$ and $2D$ by §§1–3. No existence of a limiting joint law of complete continuum cuts is needed. For each $\epsilon>0$ the two events
$$
     i/S<D-\epsilon,\qquad i/S>2D+\epsilon
$$
have probabilities exponentially small in $S$, in the mesh-first upper limits. For the first event use the first half of (6). For the second use a small fixed $\alpha>0$ in (6), since
$D[(1-\alpha)^{-1}-(1-\alpha)]/\alpha\to 2D$ as $\alpha\downarrow0$. This bounds the fluctuations outside an interval. It does not identify a single typical value.

## 6. What the size error and the coefficient allow

**Rectangular comparison.** The order $\rho^2$ cannot in general be improved for positive discrete rectangular spectra. Take the [sum over omitted orientations](WILSON_ASPECT_PRESSURE.md#6-how-close-is-the-coefficient) with the parameter $g=1$ held fixed on all shapes. Write $B$ for [A80](../yang_mills_mass_gap/circle/plaquette_gap_20261211/physical/gap/sharp.md#1-a-modular-function-with-nonnegative-integer-coefficients), $b_0=\pi/12$. On the cube of side $P>1$ at clock $t$ the bulk-subtracted partition is
$$
           B(tP)^3+3B(tP)^2 B(t/P^3).
$$
The top exponent is $3 b_0 P$. Since $B(x)=B(1/x)$ and $\log B(x)=b_0 x+O(e^{-\pi x})$ at infinity, one has $d(t)=b_0$ by taking $P\to\infty$ at fixed $t$. As $t\to\infty$, $t/P\to0$, the second term dominates, giving
$$
       Y_P(t)= b_0P^3/t-b_0tP+\log3+o(1).
$$
Thus the normalized error is $-b_0\rho^2+o(\rho^2)$. No Wilson shift structure or local action is asserted for this example.

**Finite transfer.** On $P^3$ independent bits, $P$ an integer, take a symmetric stochastic two-state transfer on bit $k$ with eigenvalues $1,e^{-k/P^3}$, $1\le k\le P^3$. Then
$$
    Y_P(t)=\sum_{k=1}^{P^3}\log(1+e^{-tk/P^3}),\qquad
    d(t)=\lim_{P\to\infty}Q_P(t)=\int_0^t\log(1+e^{-u})\,du .
$$
Here the finite-cutoff model has a high-energy endpoint, so its $d(t)$ **increases**. To implement the monotone limiting law, instead take $P^4$ bits with the same exponents $k/P^3$, ending at $k=P^4$. Then $d(t)=D=\int_0^\infty\log(1+e^{-u})\,du>0$ for every $t>0$. The Riemann sums for $Q_P,B_P$ both tend to $D$ for $t\to\infty$, $t/P\to0$, by integration by parts for the second. For an even clock the correlation of the two opposite readings of bit $k$ is $r=2e^{-u/2}/(1+e^{-u})$, $u=tk/P^3$. Its mutual information is
$[(1+r)\log(1+r)+(1-r)\log(1-r)]/2$. The integral of this last function over $u>0$ gives the limiting $I/S$ by the same Riemann sums. Both bit families have a closing gap $P^{-3}$ and positive time kernels, with no four-axis or spatial Wilson hypothesis. They test (6) without using Wilson dynamics.

The [finite checks](scripts/wilson_bulk_trace.py) include rational arithmetic for (2)–(3), basis changes for all three shifts, finite transfer checks of (6), and the two spectral examples. Run `python3 -B scripts/wilson_bulk_trace.py` for the [record](data/wilson_bulk_trace.json). The examples do not evaluate a Wilson integral. In particular even the improved error when $D=0$ allows growth far above the [short-clock sufficient condition](WILSON_ASPECT_PRESSURE.md#5-two-ways-to-apply-the-result). No positive physical gap follows here.
