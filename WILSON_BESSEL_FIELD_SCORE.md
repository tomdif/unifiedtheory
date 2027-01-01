# A conditional field estimate and a finite change of electric coefficient

27 December 2026 (New York) · Proof for review · [Interval verifier](scripts/wilson_bessel_field_score.py) · [Numbers](data/wilson_bessel_field_score.json) · [Lean comparisons](UnifiedTheory/Audit/WilsonBesselFieldScore.lean)

## 1. Two uses of the center estimate

Use the ordinary periodic four-dimensional $SU(2)$ Wilson law, weight $\exp(b\,\tau(U_p))$ with $\tau=\operatorname{Tr}/2$. Let $H_b$ be the gauge-projected transfer on $6^3$ divided by its top eigenvalue, $U_k(b)=\operatorname{Tr}H_b^k-1$, $L=648$ and $b_*=1.020$. Combining the [parallel contact argument](WILSON_PARALLEL_CONTACTS.md#8-the-fourth-moment-and-propagation) with [the pressure growth estimate](WILSON_PRESSURE_GROWTH.md) gives
$$
  \boxed{1.0199591\le b\le1.0200345\quad\Longrightarrow\quad
  U_4(b)<.01050,\qquad \gamma_b(\mathbf M)\ge .0110
  \quad(M_i\ge6).}                                                   \tag{1}
$$
The [periodic limits along even cubes](WILSON_INFINITE_TRANSFER.md) admit the same gap in lattice units. This can be joined to [the interval up to the center](WILSON_MAGNETIC_INTERVAL.md). There is no refinement limit here. In (1) the estimates are for review and rely on the earlier analytical and combinatorial work.

We use the earlier expansion twice. The first use gives $U_4(b_*)<.01020$. The second, before its cubic comparison, gives
$$
                         U_2(b_*)<.459 .                              \tag{2}
$$
To see (2) take the [actual compression](WILSON_EIGENVALUE_BUDGET.md#2-scaling-the-actual-compression) $P T_\mu^2P/\ell_0^2$ with scale one. Interlacing bounds $U_2$ by its trace. Sum the directional charge **before** interpolating in $z$, the positive square root of an eigenvalue. For $f_i=i2^{i-1}$ the square charges satisfy
$\sum_{h,i} f_i x_i(h)\le .191773$. The gains $G_i$ incorporating the linear terms satisfy $G_i/f_i\le G_1<1.41424$ through degree 648. Use all nine full trace bounds $T$ from [the adjoint comparison](WILSON_ADJOINT_DETOURS.md#6-resulting-comparison) and the four per-sector bounds from [parallel contacts](WILSON_PARALLEL_CONTACTS.md). Thus
$$
 U_2\le 1.41424\cdot.191773+.107809+.036820+.003045+.005565
                   +.01663+3\cdot.00435+3\cdot.00136+.00056<.459 .
$$
The $.036820$ includes the $.00146$ for the vertex replacements and higher representations, including the non-neutral ones [charged separately in the fourth moment](WILSON_EIGENVALUE_BUDGET.md#6-a-cubic-inequality-and-the-flux-split). No directional cap on $z$ is required for these trace estimates.

## 2. An upper bound that uses the mean strength of a field

Use [the conventions for the two coefficients](WILSON_THERMAL_SLOPES.md#2-a-vacuum-pressure-estimate-with-a-deleted-face)
$$
 Z(x)=2I_1(x)/x,\qquad r_i(x)=I_{i+1}(x)/I_i(x),\qquad
 c_j(x)=I_{j+1}(x)/I_1(x).
$$
Here is a bound valid on tori with all four lengths at least four, even for **independently chosen coefficients** in $[0,A]$ on spatial faces and $[0,B]$ on temporal ones. In particular any subset may be deleted. We use caps $1<A,B<1.21$ subject to the checks below. Suppose $m_s,m_t$ bound the respective means of $\tau(U_p)$ throughout this class. Start both at one.

Delete the target. Its four boundary links are now conditionally independent given the other links. Each has a field whose strength $h$ is the norm of the sum of the five other weighted staples, viewed as quaternions. If $h\le H$, then
$$
 c_j(h)^4\le .07458\left(\frac{c_j(H)}{r_1(H)}\right)^4 h r_1(h)
                    \qquad(j\ge1,\ H^2\le40).                       \tag{3}
$$
Indeed $c_j/r_1=\prod_{i=2}^j r_i$ is increasing by the tilted-mean representation. For $r_1(h)^3\le .07458 h$ use the recurrence $r_i(h)=h/(2i+2+h r_{i+1}(h))$. Starting at $r_{12}=0$ gives an upper bound $hN(h^2)/D(h^2)$ for $r_1$ by eleven order reversals. The verifier checks the degree-16 polynomial $7458 D(X)^3-100000 XN(X)^3$ on $[0,40]$ by positivity of all 680 Bernstein coefficients on the forty unit intervals, using integers. All expressions extend to $h=0$ by continuity.

The gain in (3) comes from the identity
$$
 \mathbb E_{\rm del}[h r_1(h)]
    =\sum_{q\ne p:\ e\in q} b_q\,\mathbb E_{\rm del}\tau(U_q),          \tag{4}
$$
where $b_q$ is the actual coefficient. This follows by integrating the incident part of the exponent in that one link $e$. In particular the following table gives upper bounds $H$ for the field and $D$ for the expectation in (4). Only the upper caps are used in the last column, even if some terms in (4) have negative means.

| Target | Link | Count | $H$ | $D$ |
|---|---|---:|---|---|
| spatial | spatial | 4 | $3A+2B$ | $3A m_s+2B m_t$ |
| temporal | spatial | 2 | $4A+B$ | $4A m_s+B m_t$ |
| temporal | temporal | 2 | $5B$ | $5B m_t$ |

For an upper bound on the target itself, increase its coefficient alone to the cap $x=A$ or $B$ by the variance identity. With $s_j(x)=j/x+r_{j+1}(x)$ set
$$
 \begin{aligned}
 v_j(x,H)&=.07458(j+1)^2 c_j(x)[c_j(H)/r_1(H)]^4,\\
 V(x,H)&=\sum_{j=1}^{37}v_j(x,H),\\
 W(x,H)&=\sum_{j=1}^{37}v_j(x,H)s_j(x)+3\cdot39^3(x/4)^{38}.
 \end{aligned}
$$
Use $\langle\cdot\rangle$ for the average over the four links using the table. The following update is valid for both types simultaneously whenever the result lies in $[0,1]$ and $s_j(x)\ge1$ for $j\ge1$:
$$
        m'=\frac{r_1(x)+\langle W(x,H)D\rangle}
                      {1+\langle V(x,H)D\rangle}.                    \tag{5}
$$
To prove it, the deleted expectation of $\chi_j(U_p)/(j+1)$ is at most the expected product of the four $c_j(h)$ by conditional integration. Bound the product by the average of the fourth powers. Apply (3) and (4) in the expansion of $e^{x\tau}(\tau-m')/Z(x)$, whose nonconstant coefficients are $(j+1)c_j(x)(s_j(x)-m')\ge0$. The constant term is $r_1(x)-m'$. For the tail use $c_j(x)\le(x/4)^j$, $s_j\le j+1$, $c_j(H)/r_1(H)\le1$ and successive majorant ratios below $2/3$. Thus the integral is at most $r_1(x)-m'+\langle(W-m'V)D\rangle=0$, proving (5). This argument uses no sign conjecture for mixed plaquette covariances.

We use 24 iterations starting at $(1,1)$ for each cap pair. The verifier checks $1/x+r_2(x)>1,\ 2/x>1$ and the ranges of all updates. At $A=B=1.02016$ both means are at most $.361572358$.

## 3. Propagation of the second moment on the six-cube

Use $T_{a,b}=M_a K_b P_{\rm g} M_a$, $M_a=e^{aS/2}$ with $S$ the sum of the $L$ spatial traces $\tau$, $K_b$ the product of normalized convolutions, and $P_{\rm g}$ gauge projection. Let $\ell(a,b)$ be its highest eigenvalue and $p(a,b)=\log\ell(a,b)+L\log Z(b)$. On a band $l\le b_*\le r$ let $I$ be the common result of (5) at $A=B=r$ and $q=r_1(l)$. Then
$$
             2qL\le \frac{d}{db}p(b,b)\le 2IL
$$
by the [deleted face reflection lower bound](WILSON_THERMAL_SLOPES.md#2-a-vacuum-pressure-estimate-with-a-deleted-face) and (5) on long even tori, passing to the pressure. In particular $\partial_a p(a,b)\ge Lr_1(a)$ holds also along the negative magnetic increment below.

For a time length of two the raw partition is $Z(b)^{2L}\operatorname{Tr} T_{b,b}^2$. Its log derivative is between zero and $2L(J_s+J_t)$. The lower bound follows from convexity and derivative zero at zero, since even the temporal face has four distinct links. To get $J_s$ use [the aligned bound](WILSON_THERMAL_SLOPES.md#3-four-links-give-upper-bounds-on-the-same-pressure) with $x=r,\ H=5r$ and all four links. For $J_t$ condition on everything except the two time-directed links of the deleted target. Those two are conditionally independent. The two spatial links would **also** occur together in the other temporal face. Thus use
$$
 J=\frac{\sum_{j=0}^{37} (j+1)^2 c_j(r)c_j(5r)^k s_j(r)+3\cdot39^3(r/4)^{38}}
          {\sum_{j=0}^{37} (j+1)^2 c_j(r)c_j(5r)^k},
 \qquad k=4,\ 2
$$
respectively. The same sign test as in (5) verifies the result.

Subtract $2p(b,b)$ from the raw log partition to get $\log(1+U_2(b))$. Integrating from the center gives on each indicated half
$$
 \begin{aligned}
 U_2(b)&\le C_R=1.459\exp[2L(r-b_*)(J_s+J_t-2q)]-1 && (b\ge b_*),\\
 U_2(b)&\le C_L=1.459\exp[2L(b_*-l)\,2I]-1 && (b\le b_*).
 \end{aligned}                                                       \tag{6}
$$
Write $R_i=\ell_i/\ell(b,b)$ for the excited positive eigenvalues divided by the vacuum eigenvalue and $E_i=-\log R_i$. Use weights $R_i^4/U_4$ for the bar. If $U_4\ge F$, Jensen applied to $e^{2E_i}$ now gives
$$
       \overline E/L\le e_\sigma:=\frac1{2L}\log(C_\sigma/F),
                         \qquad \sigma=R,\ L                         \tag{7}
$$
on the corresponding half. The vacuum was subtracted in both moments.

## 4. Use the same state at a different electric coefficient

Take $h=.16$. The following per-degree comparison is computable uniformly for $l\le b\le r$:
$$
 0\le (\log c_j)'(b)\le
    K \log\frac{c_j(b+h)}{c_j(b)} .                                  \tag{8}
$$
Both sides vanish at $j=0$. For $1\le j<32$ divide $j/l+r_{j+1}(r)-r_1(l)$ by
$$
  j\log(1+h/r)+\int_0^h [r_{j+1}(l+s)-r_1(r+s)]\,ds.
$$
This denominator is positive in the verifier and is a lower bound for the increment by monotonicity of the ratios and Bessel differentiation. Integrate $r_i$ using $\log(I_i(x)/x^i)$. For $j\ge32$ use the bound $(1/l)/[\log(1+h/r)-h r_1(r+h)/32]$ on the quotient since $r_{j+1}(r)\le r/68<r_1(l)$. Use the maximum for $K$.

For an excited state $\psi_i$ put $d_{\mathbf j}(b)=\prod_e c_{j_e}(b)$ and take the probability $\nu_i$ giving a joint degree $\mathbf j$ the weight
$$
       \frac{d_{\mathbf j}(b)}{\ell_i}
         \big\|\Pi_{\mathbf j} P_{\rm g}M_b\psi_i\big\|^2 ,
$$
with $\Pi_{\mathbf j}$ the product harmonic projection. We get
$$
 \begin{aligned}
 \mathbb E_{\nu_i}(\log d_{\mathbf j})'(b)
   &\le K\log\mathbb E_{\nu_i}\frac{d_{\mathbf j}(b+h)}{d_{\mathbf j}(b)}\\
   &= K\log\frac{\langle\psi_i,T_{b,b+h}\psi_i\rangle}{\ell_i}\\
   &\le K\big[E_i+\log\ell(b,b+h)-\log\ell(b,b)\big].
 \end{aligned}                                                       \tag{9}
$$
The first step is (8) and Jensen. The Rayleigh bound also proves the required integrability. This uses a small positive electric increment instead of estimating the whole inverse electric weight.

Set $h_m=.15,\ h_n=.17$. Let $A_m,A_e$ be the averages of the respective outputs of (5) for the following panels:
$$
 (r+j/500,r),\quad 1\le j\le75\qquad\text{and}\qquad
 (r,r+j/500),\quad 1\le j\le80.
$$
They bound the respective raw pressure increments per unit coefficient and link, since each right endpoint bounds the coefficients throughout its panel. Put
$$
 Q_e=\frac{\log Z(l+h)-\log Z(l)}h,\qquad
 Q_n=\frac{\log Z(l)-\log Z(l-h_n)}{h_n}.
$$
Convexity of $\log Z$ gives lower bounds for both chords with $l$ replaced by $b$. Therefore the last log difference in (9) is at most $hL(A_e-Q_e)$. For the magnetic readings, the bound
$\langle e^{xS}\rangle_i\le\ell(b+x,b)/\ell_i$
follows by conjugating $T_{b,b}\ge\ell_i|\psi_i\rangle\langle\psi_i|$ by $e^{xS/2}$. At $x=h_m,-h_n$ it gives
$$
      Q_n-E_i/(h_n L)\le \langle S\rangle_i/L
                            \le A_m+E_i/(h_m L).
$$

## 5. The two slopes and the crossing test

The [differentiated trace identity](WILSON_THERMAL_SLOPES.md#5-scores-in-the-individual-states) gives
$(\log U_4)'/4=\overline m-m_0$ with
$m_i=\langle S\rangle_i+\mathbb E_{\nu_i}(\log d_{\mathbf j})'$ and
$q\le m_0/L\le2I-q$.
Consequently on $U_4\ge F$,
$$
 \begin{aligned}
  (\log U_4)'/(4L)&\le A_m+e_R/h_m+K[h(A_e-Q_e)+e_R]-q &&(b\ge b_*),\\
 -(\log U_4)'/(4L)&\le 2I-q-Q_n+e_L/h_n &&(b\le b_*).
 \end{aligned}                                                       \tag{10}
$$
For example $l=1.01980,\ r=1.02016,\ F=.009$ give $e_R\le.003299706$, $e_L\le.003422692$, $K\le6.817743327$. The right and left upper bounds in (10) are $.323984020$ and $.273133258$ respectively, rounded after combining.

If $U_4(b_*)\le s$ and $F\le s<.01050$, a first crossing of $.01050$ must be preceded by a last point with $U_4=s$. The intervening distance times the relevant rate in (10) times $4L$ must reach $\log(.01050/s)$. This gives the following sufficient intervals for (1), with the first row using the earlier contact proof. The remaining rows are implications for alternative inputs. The second uses the rounded [Route A Hunt 1K](mass_gap_swarm_20261221/route_a_pressure/MECHANISM_HUNT1K_PURE_WILSON_1020_CLOSURE.md) value if its hypotheses are verified.

| $s$ | left endpoint | right endpoint |
|---:|---:|---:|
| .01020000 | 1.0199591 | 1.0200345 |
| .00923402 | 1.0198186 | 1.0201529 |
| .00900000 | 1.0197834 | 1.0201820 |
| .00879000 | 1.0197502 | 1.0202099 |
| .00800000 | 1.0196195 | 1.0203186 |

~~~sh
python3 -B scripts/wilson_bessel_field_score.py
~~~

The script checks the Bernstein coefficients with integers and repeats the other bounds at 160 and 256 bits. It imports the square gains and trace table. It does not regenerate the earlier graph estimates. The Lean checks concern finite scalar comparisons only. The measure, pressure and spectral arguments require mathematical review.

