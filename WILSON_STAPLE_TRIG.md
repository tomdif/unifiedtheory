# A spatial sweep bound with exponent $33/20$

[Base theorem](WILSON_STAPLE_RELAXATION.md) · [Exact checks](scripts/wilson_staple_trig.py) · [Record](data/wilson_staple_trig.json)

In the ordinary $SU(2)$ Wilson setting of the [base theorem](WILSON_STAPLE_RELAXATION.md), its estimates (1), (6), (7) and (8) hold with the cost
$$
                    B_b=C(1+b)^6 e^{33b/20}
$$
and the corresponding exponent in the one-link bound. In particular $33/20<5/3$. The improvement uses the exact rotation of the three links in each temporal staple. Only the path estimate in §4 of the base proof changes.

For a unit vector $f$ of transfer energy at most a fixed physical $E_*$, take an order of conditional updates on the same auxiliary cut, measurable in $t$ and independent of the sampled links, with at most $m$ updates of each spatial link. As in (7) of the base proof,
$$
       \int_0^1 \|(I-W_t) F_t\|_{\pi_t}^2 dt
            \le 2 a E_* m C(1+b)^6 e^{33b/20}.
$$
If $\log(1/a)/b\to3\pi^2/11$, the error vanishes even for $\lfloor e^b\rfloor$ complete sweeps. More generally $m\le e^{\eta b}$ works for every $\eta<3\pi^2/11-33/20$, including $1.04$. This conclusion still permits a collective low-energy signal. The missing bound for a uniform physical gap is a lower estimate on spatial relaxation, as in the last section of the base theorem.

## 1. Keeping the exact rotations

Use the modified density $p$ from (3) of the base theorem and $L=b^{-1}\log p$. Its pointwise comparison with the actual one-link law costs absolute constants. At endpoint $p_i$ use the conditional law of the private links and fields from that integral. Write $m=m_\epsilon(p_i)=\mathbb E_{p_i}T_\epsilon$ on each side, and $H(p_i)=S+\sum_\epsilon m_\epsilon(p_i)$ for the combined field.

Use the path of §4 with distinct unit endpoints $p_0,p_1$, distance $D=|p_1-p_0|$, weights $w_0=1-s,w_1=s$ for $0<s<1$, and $w=s(1-s)$. Put
$$
 x=\sum_i w_i p_i,\quad R=D\sqrt w,\quad q=x+Rn,\quad
 l_i=|p_i-x|,\quad e_i=(p_i-x)/l_i .
$$
Here $n$ is a continuous unit normal to both endpoints and to $\sum_i w_iH(p_i)$, constructed in the base proof. Thus $0<R\le1$. For endpoint $i$ let $J$ denote left multiplication by the unit imaginary quaternion $n\bar e_i$. Then $J$ is orthogonal and skew, $Je_i=n$ and $Jn=-e_i$. Set
$$
   \theta=R/3,\qquad
   \alpha=1-\cos\theta,\qquad r=\sin\theta,\qquad
   h=3\sin(\theta/3).
$$

Rotate the three private links of a side by the triangular change in §4, using the original prefixes $P_j=z_1\cdots z_j$, $P_0=1$. Each link becomes
$$
   z_j'=\cos(\theta/3)z_j+\sin(\theta/3)U_j,
   \qquad U_j=P_{j-1}^{-1}J(P_{j-1}z_j).
$$
The product becomes $\cos\theta\,T+\sin\theta\,JT$. This preserves product Haar. Differentiating the unchanged integral **at $p_i$** in the rotation angle at zero, for this side alone, gives
$$
         \sum_{j=1}^3\mathbb E_{p_i} H_{\epsilon j}\cdot U_j
                        =-3p_i\cdot Jm .
$$
This uses only the bounded fields and invariance of the integral. In particular no independence of the fields between sides is needed.

Change both triples in the integral at $q$ and use Jensen under the unrotated law at $p_i$. Besides $H(p_i)\cdot(q-p_i)$ the lower bound on $L(q)-L(p_i)$ gains, on each side, at least
$$
   -\alpha\, q\cdot m + r\, q\cdot Jm-h\,p_i\cdot Jm
                              -15(1-\cos(\theta/3)).
$$
The last term uses $|H_{\epsilon j}|\le5$ on the three links. Average over the endpoints. The terms in $Rn$ cancel by the choice of normal and the common field $S$ cancels on the chord. Using skew symmetry and $|m|\le1$ on each side gives
$$
 \sum_iw_iL(p_i)-L(q)
   \le 2\sum_i w_i |A_i|+30(1-\cos(\theta/3)),
 \qquad A_i=l_i e_i+\alpha q+rJq-hJp_i .                       \tag{1}
$$

## 2. The scalar bound

Write $l=l_i$, $e=e_i$. Directly from the chord,
$$
 e\cdot p_i=D/2,\quad e\cdot q=D/2-l,\quad
 e\cdot Jq=-R,\quad q\cdot Jp_i=RD/2,\quad q\cdot p_i=1-Dl/2 .
$$
For instance $q=p_i-le+Rn$, and $n\cdot Jp_i=e\cdot p_i$. Expanding the norm in (1) gives
$$
 |A_i|^2=l^2(1-2\alpha)
             +l[D\alpha-2Rr+hrD]+\alpha^2+(r-h)^2-h\alpha RD.   \tag{2}
$$
Since $R\le1$, the elementary alternating series bounds give
$$
 \frac{11}{200}R^2\le\alpha\le R^2/18,\quad
 \frac{53}{162}R\le r\le R/3,\quad
 \frac{485}{1458}R\le h\le R/3 .
$$
The identity $r-h=-4\sin^3(R/9)$ implies
$$
  \alpha^2+(r-h)^2\le(1/324+16/9^6)R^4\le R^4/320,\qquad
  h\alpha\ge R^3/55 .
$$
Consequently
$$
 |A_i|^2
   \le l^2(1-11R^2/100)+lR^2(D/6-53/81)
                            +R^4(1/320-D/55).                     \tag{3}
$$
Use Cauchy–Schwarz in the form
$(\sum_i w_i|A_i|)^2\le(\sum_i w_i l_i)(\sum_i w_i |A_i|^2/l_i)$.
Here $\sum_i w_i l_i=2wD$ and $\sum_i w_i/l_i=(1-2w)/(wD)$. Inserting (3) and $R^2=wD^2$ yields
$$
 \sum_i w_i |A_i|\le 2wD\sqrt{A(D,w)},\qquad
 A(D,w)=1-cD+(u-vw)D^2-(1-2w)D^3/110,
$$
where
$$
 c=53/162,\qquad u=1/12+1/640,\qquad v=11/100+1/320 .
$$
This retains the signed last term of (3) even when its coefficient is negative. The last cost in (1) is at most $5R^2/27$. The total loss is therefore bounded by
$$
                    4wD\sqrt{A(D,w)}+5wD^2/27 .                   \tag{4}
$$

On $0\le D\le2$, $0\le w\le1/4$, this expression increases in both variables. Indeed $A\ge1-2c-8/110>0$ since $u-v/4>0$. To differentiate the square of the first term it suffices to check
$$
 \begin{aligned}
 2A+D\partial_D A
   &\ge 2-6c+D^2[4(u-v/4)-1/11]>0,\\
 2A+w\partial_w A
   &\ge 2-4c-8/55+D^2[2u-3v/4]>0.
 \end{aligned}
$$
At $D=2,w=1/4$, the upper bound is $2\sqrt{763799/1425600}+5/27<33/20$. The exact squared margin is
$$
 (33/20-5/27)^2-4A(2,1/4)=83/32076 .
$$
Thus the entire path, including the endpoints by continuity, satisfies
$$
                  p(q)\ge e^{-33b/20}\min_i p(p_i).
$$
Identical endpoints use the constant path. The cap comparison and the integrated sweep argument in §§5–6 of the base proof now give the stated result with the same polynomial prefactor.

## 3. Checks

The [script](scripts/wilson_staple_trig.py) checks the rotation identities in rational quaternion examples and verifies the rational bounds in (2)–(4). It also checks polynomial positivity on the full rectangle using exact Bernstein coefficients. Run it with Python 3 to reproduce the [record](data/wilson_staple_trig.json). The finite checks certify algebra and arithmetic. The physical conclusions rely on the analytic interpolation and conditional measures above.
