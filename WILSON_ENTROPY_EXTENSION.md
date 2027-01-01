# Wilson lattice gaps through coupling 0.813

[Progress](WILSON_MASS_GAP_PROGRESS.md) · [Earlier fourth moment](WILSON_STRONG_EXTENSION.md) · [Verifier](scripts/wilson_entropy_extension.py) · [Witnesses](data/wilson_entropy_witnesses.json) · [Record](data/wilson_entropy_extension.json) · [Lean calculations](UnifiedTheory/Audit/WilsonEntropyExtension.lean)

The [shifted operator comparison](WILSON_SHIFTED_RESOLVENT.md) uses the two-link estimates below to improve both rates and extend the coupling range through $b=0.814$.

## 1. What the calculation gives

Take the ordinary periodic isotropic four-dimensional $SU(2)$ Wilson model with probability Haar, $\tau=\operatorname{Tr}/2$ and weight $\exp(b\sum_p\tau(U_p))$. Include every electric flux sector. In units of the largest transfer eigenvalue let $U(t;\mathbf M)$ be the sum of the $t$-th powers of all other eigenvalues on a spatial torus of three lengths $\mathbf M$ in ticks. The following are **lattice** bounds under the analytic transfer and comparison results listed below.

| Bare coefficient | Upper bound on $U(4;5,5,5)$ | Lower bound $g$ on the gap per tick |
|---|---:|---:|
| $0\le b\le0.810$ | $0.001584$ | $2/5$ |
| $0\le b\le0.813$ | $0.002656$ | $1/9$ |

For either row,
$$
 U(t;\mathbf M)\le e^{-gt}\qquad(t\ge120,\quad 5\le M_i\le 2t).    \tag{1}
$$
In particular every spatial rectangle with all $M_i\ge5$ has gap at least $g$, since one can let $t$ grow at fixed $\mathbf M$. This improves the [earlier $1/3$ through $0.810$](WILSON_STRONG_EXTENSION.md). It also gives absolute upper bounds for bounded readings of growing slabs, including signed energies, as detailed in §6.

The argument uses three improvements. We bound a tilted plaquette moment by comparing numerator and denominator together. We keep the conditional covariance of the four one-link averages in a projection estimate. Finally we propagate a binary power-sum bound after the first spatial length change. This preserves a useful part of the denominator in later steps.

The analytic inputs are those of [the original comparison](WILSON_ISOTROPIC_BOUND.md#scope-and-inputs) and [the normalized path estimate](WILSON_STRONG_EXTENSION.md). In particular we use the [projection and path expansion](../yang_mills_mass_gap/circle/plaquette_gap_20261211/physical/fourlink/path.md), [short returns](../yang_mills_mass_gap/circle/plaquette_gap_20261211/physical/memory/loops.md), [tilted bond correlation](../yang_mills_mass_gap/circle/plaquette_gap_20261211/physical/star/pair.md), [local matrices](../yang_mills_mass_gap/circle/plaquette_gap_20261211/physical/star/square.md), [cut inequality](../yang_mills_mass_gap/circle/plaquette_gap_20261211/physical/star/cuts.md), and [spectral comparison M1–M5](../yang_mills_mass_gap/circle/plaquette_gap_20261211/physical/sharp/moment.md). The numerical hypotheses are checked at the indicated endpoints. These results do not establish a gap along $b\to\infty$.

## 2. A smaller bound for the plaquette second moment

Work on the magnetic $5^3$ slice at $0\le b\le B$. Write $\chi_j$ for the character of dimension $d_j=j+1$, $c_j(t)=I_{j+1}(t)/I_1(t)$ with continuous values at zero, $a_j=c_j(3B)$, $Z_1(t)=\int e^{t\tau(U)}\,dU$. The normalized central tilt is $\sum_j d_j c_j(t)\chi_j$. The multipliers are nonnegative and increasing, with $c_j(t)\le(t/2)^j/(j+1)!$, as in the path expansion.

Fix an elementary plaquette $p$, condition on all links outside it, and first remove its interaction. Its four links now have independent translated radial laws with fields of norm at most $3B$. No other face touches two of them. The holonomy has a translated central convolution density. The coefficient multiplying $d_j\chi_j$ after central averaging has absolute value at most $a_j^4$. Indeed the Fourier transform of each radial translate is its scalar multiplier times a unitary matrix. Reversing a link replaces the center matrix by its inverse.

For $B=0.813$ set $m=0.12701$. To bound the restored expectation of $\chi_2$ by $m$, integrate $(\chi_2-m)e^{b\tau}/Z_1(b)$ against this convolution. The coefficient of $\chi_j$, $j\ge1$, in the integrand is
$$
      \sum_{k=|j-2|,\,|j-2|+2,\ldots,j+2}d_k c_k(b)-m d_j c_j(b).
$$
Because the sum includes $k=j$, the expression is nonnegative and nondecreasing. This permits using upper multipliers even if the translated character changes sign. The constant is $3c_2(b)-m$.

For $p'=2,4$ put
$$
 E_{p'}=2\cdot13^2\big((3B/2)^{12}/13!\big)^{p'} .
$$
The sum of $d_j^2 a_j^{p'}$ from 12 onward is bounded by $E_{p'}$ using the factorial majorant and a geometric ratio below $1/2$. Since $-1\le\chi_2\le3$, the convolution tail contributes at most $3E_4$. The script sums the first eleven nonconstant terms against $d_j a_j^4$, with the constant and tail, and obtains a strictly negative upper bound. Restoring the positive denominator therefore gives
$$
               \mathbb E\chi_1(U_p)^2=1+\mathbb E\chi_2(U_p)
                            \le Q=1.12701 .                       \tag{2}
$$
This is a bound before the path sum is exponentiated. Only the later centering adjustment is restricted to isolated single-plaquette features.

## 3. Keep the covariance of two link averages

Let $\phi=\chi_1(U_p)$ and $E_i$ be conditional expectation over link $i$, $E_{ij}$ over two distinct links. In the full magnetic law put
$$
 f_i=E_i\phi-2c_1(b),\qquad f_{ij}=E_{ij}\phi-2c_1(b).
$$
The single-link calculation (M4)–(M5) with majorant $0.03+1.07t^2$ in the angular variable gives $\mathbb E f_i^2\le D_1$ with $D_1\le0.34539363$ for $B=0.813$. The checker subdivides 7,061 boxes.

### The two-link mean

Condition again on the plaquette exterior. In its four independent radial laws before restoring $p$, integrate the two chosen links against the normalized tilt $e^{s\tau}/Z_1(s)$, obtaining $\Xi_s$ as a function of the two remaining links. Differentiate **only this tilt**, holding all four background fields fixed, and evaluate at $s=b$. The derivative of $\log Z_1$ is $c_1$. Thus $f_{ij}=2\Xi'_b/\Xi_b$. With $\mathbb E_0$ over the remaining two independent background laws, their restored law is reweighted by $\Xi_b$. Consequently
$$
             \mathbb E(f_{ij}^2\mid\text{exterior})
                   =4\,\frac{\mathbb E_0[(\Xi'_b)^2/\Xi_b]}{\mathbb E_0\Xi_b}.
                                                                    \tag{3}
$$
This works for opposite and adjacent links. In the holonomy product replace each integrated representation matrix by the matrix of its center times its multiplier, in its original position.

For $p'=2,4$ set
$$
      L_{p'}=1-\sum_{j=1}^{11}d_j^2 c_j(B)a_j^{p'}-E_{p'}.
$$
The same character bounds give $\Xi_b\ge L_2$ and $\mathbb E_0\Xi_b\ge L_4$. To estimate the derivative, for $j\ge1$ use
$$
 0\le c'_j(s)\le \frac{j(s/2)^{j-1}}{2(j+1)!},\qquad |c'_j(s)|\le1 .
$$
Indeed $c_j(s)/s^j$ decreases by the decreasing ratios of the coefficients of the two normalized Bessel series. Positivity of the derivative follows by writing $c_j$ as a product of increasing successive Bessel ratios, as in the path estimate. The last bound follows by covariance of $\chi_j/d_j$ with $\tau$ under the central tilt. These estimates justify differentiation of the series on this compact interval.

In degree one, the remaining product of two links and two fixed centers has second character moment $\mathbb E_0\chi_1^2\le1+3a_2^2$. Use $d_1 c'_1\le1/2$ and take the triangle inequality in $L^2$ for the other degrees. This gives
$$
 \|\Xi'_b\|_2\le
    a_1^2\sqrt{(1+3a_2^2)/4}
      +\sum_{j=2}^{11}d_j^2 a_j^2\frac{j(B/2)^{j-1}}{2(j+1)!}
      + E_2=:J_* .
$$
The certified lower bounds on $L_2,L_4$ are $0.79500427,0.95069985$, and $J_*\le0.15107375$. By (3) we can take $D_2=4J_*^2/(L_2L_4)\le0.12078836$ for $\mathbb E f_{ij}^2$.

### Average over the four links

Given the exterior of $i,j$, both $f_i,f_j$ have conditional mean $f_{ij}$. Their fluctuations are functions of opposite members of the conditional pair, whose maximal correlation is at most $C=0.199$. Hence
$$
      \mathbb E f_i f_j\le C D_1+(1-C)D_2 .
$$
This uses twice the product of conditional standard deviations bounded by the sum of conditional variances. With $\Pi$ subtracting the magnetic mean, $H=\sum_i(I-E_i)$ on the slice and $P_i=I-E_i$, the four diagonal and twelve ordered cross terms give
$$
 \|(I-H/4)\Pi\phi\|^2=
     \operatorname{Var}\left(\tfrac14\sum_{i\in p}E_i\phi\right)
      \le\frac{(1+3C)D_1+3(1-C)D_2}{4}=:D_*
      \le0.21046202 .                                             \tag{4}
$$
Here $P_i$ kills $\phi$ off the plaquette. Subtracting $2c_1(b)$ instead of the exact mean can only enlarge the variance upper bound.

## 4. From the local inputs to a fourth moment

Use the normalization and notation of [the $0.810$ proof](WILSON_STRONG_EXTENSION.md#3-normalization-and-centering-over-the-entire-interval). In particular set $u=c_1(B)$, $\mathcal L(x)=1+1500x^6$ and scale each centered compression by $\mathcal L(u)/\lambda_0$. The same monotonicity applies with (2), since $Q>1$, $4u^2<0.16$ and $1500u^6<0.1$. The elementary feature has upper squared norm $Q_c=Q-4u^2$ in the endpoint estimate. For (4) separately use the monotonicity of $x^4/\mathcal L(x)$. The path charge uses the previous $q_*=1.008$ and $\rho=0.677376$ with all scalar conditions rechecked, including $5u<1$. The single-plaquette subtraction is made **after** exponentiation.

For $B=0.813$, the two-link Gram calculation uses field widths $8,32,64$ in units of $1/1024$ on grid indices $[0,384],[384,640],[640,\lceil4B\cdot1024\rceil]$, truncating the last interval. The 99 intervals give $C_{ij}\le0.19897609<0.199$. Ten [rational dual witnesses](data/wilson_entropy_witnesses.json) cover 3,060 four-spin boxes. Each is checked by exact substitution in the local matrix inequalities. This preserves the coefficients $0.735,0.5$ for the plaquette heat-bath inequality. The original heat packet still gives $\gamma\ge0.633$.

For the four flux packets, multiply **both** every weight and its associated cut lower bound by $122/125$. The ratio in the pivot matrix is unchanged. The verifier checks the new capacity inequalities by dividing the available capacities by $122/125$ before verifying the old weights, then multiplying the returned lower bounds by the same fraction. This uses the [previous tree witnesses](data/wilson_strong_extension.json) with new capacities from the determinant calculation. The resulting bounds per sector are

| Odd directions | Multiplicity | Trace $X_f$ upper | $y_f$ upper | Cut lower | $v_f$ upper |
|---:|---:|---:|---:|---:|---:|
| 0 | 1 | 2.04601894 | 0.08305219 | 0.54022575 | 0.11811782 |
| 1 | 3 | 0.47351874 | 0.05003250 | 0.53867391 | 0.07421448 |
| 2 | 3 | 0.27495193 | 0.03796666 | 0.52076236 | 0.05471454 |
| 3 | 1 | 0.21469213 | 0.03354865 | 0.51328327 | 0.04722158 |

By [M1–M3](../yang_mills_mass_gap/circle/plaquette_gap_20261211/physical/sharp/moment.md), each scaled compression $D_f$ is bounded above on the centered subspace by $A_f=y_f I+(v_f-y_f)\gamma H^{-1}\preceq v_f I$ and $\operatorname{Tr} D_f^4\le\operatorname{Tr}(D_f A_f^3)$. For the neutral sector $y_0/v_0\le0.708$, and for $h\ge\gamma=0.633$ the checked scalar bound is
$$
       (0.708+0.292\gamma/h)^3\le0.432+0.805(1-h/4)^2.
$$
Use this spectral majorant on the 375 elementary features in the last trace and $A_f^3\preceq v_f^3 I$ for the rest. Equations (2) and (4) give the new elementary bound $P_*=0.432Q_c+0.805D_*\le0.58863199$. Interlacing then gives
$$
     U(4;5,5,5)\le
       \frac{\sum_f X_f v_f^3-375u^4 v_0^3(Q_c-P_*)}{\mathcal L(u)^4}
                     \le0.00265514.                               \tag{5}
$$

For $B=0.810$ use the original $Q$, the original flux bounds and the original one-link residual from the [separate verifier](scripts/wilson_strong_extension.py), all at that endpoint. Only the pair calculation and (4) are needed to improve the elementary term to get $D_*\le0.20906222$. In (5) first subtract the elementary correction from $X_0$ and then multiply the remaining positive bound by the rounded **upper** $v_0^3$. The result is $U(4;5,5,5)\le0.00158208$. The thresholds in §1 include rounding slack.

## 5. Carrying a power sum between integer clocks

We use the [binary comparison and axis exchange (14)–(15)](../yang_mills_mass_gap/circle/plaquette_gap_20261211/physical/fourlink/growth.md#10-a-rectangular-comparison). For thermal probabilities $\pi_i$ at time $t$, define
$$
    H_v=-\log\sum\pi_i^v,\qquad
    h_v(z)=v\log(1+e^{-z})-\log(1+e^{-vz}) .
$$
If $H_v\le h_v(z)$ for $v>1,z>0$, then $U(t)\le e^{-z}$. At the actual matching parameter $z_*\ge z$ one has $H_w\le h_w(z_*)$ for $w\ge v$, with the comparison reversed for $1<w<v$. This follows by the [binary tangent argument](WILSON_ENTROPY_SEED.md#2-limits-clocks-and-a-binary-comparison), applied to $-x^{(w-1)/(v-1)}$ below $v$ and $x^{(w-1)/(v-1)}$ above. A point mass is immediate. The function $h_w$ decreases in $z$ and increases in $w$.

Start at $t=4,l=5$. In a step from reference side $l$ to $k>l$ take $v=l/t$. For a single spatial change, axis exchange in the denominator and the power bound in the numerator give
$$
                   H_v(\mathrm{new})\le H_{k/t}(\mathrm{old}).
$$
For the very first change bound the right side directly by $(k/t)\log(1+U(4;5,5,5))$, retaining only the leading term in its denominator. At every later change use $h_{k/t}(z)$ where the incoming bound is $H_v\le h_v(z)$. Find a new positive parameter $z'$ with $h_v(z')$ greater than this upper bound. Repeat over three axes. This choice of when to use the first raw bound avoids inverting it at the initial order $5/4$ and then immediately changing order.

After the three changes put $s=(t+1)/t$ and $w=k/(t+1)$. Since $1<s\le v$ and $sw=k/t\ge v$, on the fixed new box the next clock has cost
$$
         H_{sw}-wH_s\le h_{sw}(z_*)-w h_s(z_*)=h_w(sz_*)\le h_w(sz).
$$
Here $z$ is the final lower parameter after the spatial changes. Carry $sz$ into the next step. The [two lists of sides](data/wilson_entropy_witnesses.json) each have 116 steps. Bisection proposes the spatial parameters, with strict outward-rounded comparisons checked again before acceptance. The output at time 120 and spatial side 240 is

| Endpoint | Fourth-moment input | Lower bound for $z_{120}$ |
|---|---:|---:|
| 0.810 | 0.001584 | 51.20689660 |
| 0.813 | 0.002656 | 16.39175828 |

**Clipping.** For a target $\mathbf M$ use actual lengths $\min(l,M_i)$ and then $\min(k,M_i)$. Every growing direction starts at $l$, so the calculation works with the actual enlarged length and then with $k$ by monotonicity in order. A frozen direction costs nothing. This also handles a frozen first direction by bounding the original order $5/4$ directly. The clock comparison requires no size assumption on the spectators.

**Infinite tail.** Suppose $l=2t$, $t\ge120$, $z_t\ge15$. Increase the sides to $2(t+1)$ at clock $t$. It suffices to spend $1.001/t$ in $z$ per spatial change. Indeed throughout the three changes $y=e^{-z}\le e^{-15+3.003/120}<10^{-5}=\varepsilon$. By concavity in order,
$$
 h_{2+2/t}(z)-h_2(z)\le(2/t)y(1+12\varepsilon)
$$
since $y\log(1/y)\le12\varepsilon$. On increasing $y$ by a factor $e^{1.001/t}$ the derivative of $h_2$ with respect to $y$ is at least $2(1-\varepsilon)/[(1+\varepsilon)(1+\varepsilon^2)]$. The increase covers the order cost since $1.001(1-\varepsilon)>(1+12\varepsilon)(1+\varepsilon)(1+\varepsilon^2)$. The next time change now gives
$$
 \frac{z_{t+1}}{t+1}\ge\frac{z_t}{t}-\frac{3.003}{t^2}.
$$
For the $g$ in the table the initial comparison is $z_{120}/120\ge g+3.003/119$. Inductively $z_t/t\ge g+3.003/(t-1)$, since $1/(t-1)-1/t\ge1/t^2$. In particular $z_t\ge15$ at every step. This proves (1), with clipping as above. The [Lean induction](UnifiedTheory/Audit/WilsonEntropyExtension.lean) checks this last argument from the one-step inequality.

## 6. Pressure and signals on the ordinary Wilson cube

This gives an actual pressure upper bound in the stated coupling ranges. Write $Z(n)$ for the equal-side integral. For $n\ge120$ telescope the four doublings. Each cost $2\log Z_{\rm old}-\log Z_{\rm new}$ equals $2\log(1+U(n))-\log(1+U(2n))$ on the corresponding spatial triple. By (1) this is between zero and $2e^{-gn}$. The four multiplicities are $8,4,2,1$, hence
$$
       0\le16\log Z(n)-\log Z(2n)\le30e^{-gn}.                    \tag{6}
$$
For an equal-side ring of length $L\ge240$, take any real reading $|F|\le1$ in a slab of width $w\le L/4$. There is no restriction on its spatial coverage. Apply [the signed-band calculation](WILSON_ENTROPY_SEED.md#signed-spectral-mass) with $S_T=U(T;L,L,L)$ at $T=L-2w,L-w,L$. Each time is at least $L/2\ge120$, so
$$
    \boxed{\displaystyle
         \nu_{F-\mathbb E_L F}((-\infty,g))\le4e^{-g(L-2w)}.}      \tag{7}
$$
The [two-period calculation](WILSON_SLAB_PERIODS.md#4-observations-up-to-half-the-period) extends (7) to all $2w<L$ with the same constants. The periodic infinite-volume state and its site-reflection gap follow under [the cylinder and longest-side argument](../yang_mills_mass_gap/circle/plaquette_gap_20261211/physical/fourlink/growth.md#12-the-periodic-vacuum-and-the-os-gap). The geometric summation there works with (1), starting at the later clock 120. No assertion about all boundary conditions follows.

Equation (6) does not extend to the weak-coupling continuum regime by continuity at one endpoint. In particular, the path computation uses $5c_1(B)<1$, which fails eventually as $B$ grows. A uniform [finite-size test along refinement](WILSON_FINITE_ENTROPY.md#7-covering-a-matched-coupling-interval) still needs an independent estimate there.

## 7. Replay

Run `python3 -B scripts/check_flux_gaps.py --wilson` from the repository. It uses python-flint and the sibling Wilson sources. The $0.810$ input table is recertified separately by the existing strong-coupling run. The new [Python verifier](scripts/wilson_entropy_extension.py) checks the $0.813$ endpoint, both residual calculations and both growth lists. The [Lean audit](scripts/CheckWilsonEntropyExtension.lean) covers specified scalar implications and the infinite induction. Neither component is a formal verification of the underlying gauge integral, operator comparisons or infinite-volume reconstruction.
