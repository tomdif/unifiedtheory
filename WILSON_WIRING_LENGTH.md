# How long a passage is needed to forget a Wilson replica sign?

24 December 2026 AST · Proof for review · [Short passages](WILSON_SHORT_WIRINGS.md) · [One-window inequality](../yang_mills_mass_gap/circle/plaquette_gap_20261211/physical/swarm/transfer/swap_short.md) · [Transfer bounds](WILSON_SHARED_TRANSFER.md)

## 1. The length threshold

Write $n=2L$ for the ordinary time period, $N=2n$ for the three spatial periods, $K$ for the single-copy Wilson transfer, $z_N(t)=\operatorname{Tr}(K/\|K\|)^t$, and $\mathcal P=z_N(2n)/z_N(n)^2$. Use the [double experiment](WILSON_TWO_WIRINGS.md) with direct and interchanged passages. For a passage of width $1\le w\le L$ let
$$
                   D_N(w)=\mathbb E F_w^2
$$
for its posterior mean sign $F_w$ given the two double cuts. The complementary passage and any ordinary intervals disappear by integration. The same formula makes sense at $w=L$, with just the two double cuts emerging between the two passages. Then $D_N$ is nonincreasing and
$$
           D_N(L)=\frac{1-\mathcal P}{1+\mathcal P}.                \tag{1}
$$
At fixed $0<b\le0.835$ and any fixed $0<\delta<1$, the least width with $D_N(w)\le\delta$ satisfies
$$
        c_b\log N\ \le\ w_\delta(N)
                   \ \le\ \frac{3}{2g}\big(\log N-\log\log N\big)
                                  +O_\delta(1),                     \tag{2}
$$
for large $N$, where $g=0.15522095$ throughout this interval. One can use a larger $g$ wherever the corresponding trace estimate in §3 is available. The lower bound holds without the upper restriction on $b$, uniformly on $b\ge b_*>0$, if the level is ever reached. The upper bound uses the [fixed-spacing result](WILSON_SHARED_TRANSFER.md#6-summation-propagation-and-checks). Thus in this regime the width order for loss of sign information is rigorously logarithmic, even though the physical correlation length in lattice ticks stays bounded.

In the other direction, (1) converts any upper bound $D_N(w)\le1/60100$ at **one** $w\le L$, $n\ge1000$, into a gap of at least $7.99/n$ on every cube of side at least $N$. In fact $1/60100<1/(1+e^{11}+e^{-11})$. Use [the one-box implication](WILSON_ONE_BOX_LEAN.md). There is no proof of that upper bound at unbounded bare coupling here.

## 2. The one-window law

Use the [positive and signed kernels](../yang_mills_mass_gap/circle/plaquette_gap_20261211/physical/swarm/transfer/swap_short.md#1-a-positive-and-a-signed-transfer)
$$
          S_w=\tfrac12(I+J)(K\otimes K)^w,\qquad
          A_w=\tfrac12(I-J)(K\otimes K)^w,
$$
where $J$ interchanges the copies and commutes with the transfer. Each family composes separately. Write $d_w=A_w/S_w$ for the pointwise quotient. The two-copy endpoint law has density $S_w(x,y)S_{n-w}(y,x)/Z_+$ with $Z_+=\operatorname{Tr}S_n$. Under it $F_w=d_w(x,y)$ has mean zero and
$$
     D_N(w)=\frac{1}{Z_+}\int d_w(x,y)^2 S_w(x,y)S_{n-w}(y,x)\,dx\,dy .
$$
At $w=L$ the integral before division is $\operatorname{Tr} A_n$ by symmetry. This gives (1).

Insert an intermediate double cut at $w$ on a length $w+u$ arc from $x$ to $z$, and use the normalized product of the $S$ kernels on the resulting three intervals. The bridge identity $\mathbb E[d_w(x,y)d_u(y,z)\mid x,z]=d_{w+u}(x,z)$ gives an exact sum of two nonnegative terms
$$
 \begin{split}
 D_N(w)-D_N(w+u)={}&\mathbb E\big[d_w^2(1-d_u^2)\big]\\
                 &+\mathbb E\big[(d_w d_u-d_{w+u})^2\big]
                                    \quad (w+u\le L).               \tag{3}
 \end{split}
$$
This proves monotonicity. The first loss measures uncertainty about the new sign even given the intermediate cut. The second measures the effect of forgetting that cut. In a partition into at most $N$ increments $u\le c_*\log N$ the total first loss is bounded by $C N e^{-cN^{1/16}}$ by [the short-passage theorem](WILSON_SHORT_WIRINGS.md). The same bound applies to $1-D_N(1)$. Hence for a partition from $1$ to $L$ of this kind,
$$
  \frac{2\mathcal P}{1+\mathcal P}
        = \sum_{\rm steps}\mathbb E[(d_w d_u-d_{w+u})^2]
                           +O(N e^{-cN^{1/16}}) .                   \tag{4}
$$
All quantities in (3) have definite signs. The constants in (4) require only a positive lower bound on $b$. In particular an argument using solely the first loss across short increments cannot establish the desired purity.

This also explains a limitation of the bounded test (GBR1008). There the ordinary-ring expectation equals $\mathbb E_+[1-d_w^{2m}]/(1+D_N(L))$ with $m=\lfloor L/w\rfloor$. It is at most $m(1-D_N(w))$ and hence at most $CNe^{-cN^{1/16}}$ for $w\le c_*\log N$. This conclusion holds for every $b\ge b_*$, independently of the selected-history hypotheses used for the much larger width range in [the physical-window argument](../yang_mills_mass_gap/circle/plaquette_gap_20261211/physical/swarm/transfer/swap_tail.md).

## 3. A trace bound beyond the usual aspect

Suppose that at one bare coefficient we have, for a fixed $g>0$,
$$
      z_{M_1,M_2,M_3}(t)-1\le e^{-gt}\quad
                         (t\ge t_0,\ 5\le M_i\le2t).               \tag{5}
$$
The [shared-transfer proof](WILSON_SHARED_TRANSFER.md#6-summation-propagation-and-checks) supplies this at $t_0=1800$ with the above uniform $g$. We give the large-spatial-side consequence. For $t\ge\max(5,t_0)$ and $N\ge2t$,
$$
       \boxed{\quad\log z_N(t)
                 \le (N/(2t))^3 e^{-gt}(1+e^{-gt}) .\quad}          \tag{6}
$$
Write $p$ for log partition per four-site and $f$ for its bulk limit. Power comparison gives monotonicity in each side, and positivity gives the common infimum. When one side $r$ is doubled with the other three between $r$ and $2r$, the decrease in density is at most $e^{-gr}/(r V_\perp)$, where $V_\perp$ is the product of the three other sides. This follows by subtracting the two Perron-normalized log traces per four-site and using (5). Double the four sides of an $r$-cube in turn, then iterate dyadically. The sum of the costs is at most
$$
       (1+1/2+1/4+1/8)(1-2^{-4})^{-1} e^{-gr}/r^4
                               =2e^{-gr}/r^4 .
$$
Starting with $(t,2t,2t,2t)$, first double the short side and apply the cube estimate at $r=2t$. Since
$$
       \log z_N(t)/(t N^3)=p(t,N,N,N)-p(\infty,N,N,N)
                                \le p(t,2t,2t,2t)-f ,
$$
we obtain (6). The factor $t^{-3}$ is useful near the logarithmic threshold.

## 4. Loss of the sign

Normalize $K$ by its Perron value. Since $|d_w|\le1$, Cauchy and the two trace formulas give
$$
 \begin{split}
  D_N(w)&\le\mathbb E|d_w|
           \le\|A_w\|_{\rm HS}\|S_{n-w}\|_{\rm HS}/Z_+\\
  &=\frac{\sqrt{(z_N(2w)^2-z_N(4w))
       (z_N(2n-2w)^2+z_N(4n-4w))}}{z_N(n)^2+z_N(2n)} .             \tag{7}
 \end{split}
$$
The last equality evaluates the norm bound. Because $2n-2w\ge n$ the second factor in the root is at most $z_N(n)^2+z_N(2n)$. Thus
$$
                  D_N(w)\le\sqrt{(z_N(2w)^2-1)/2}.
$$
Take $2w\ge t_0$ and $w\le L$. Apply (6) with $t=2w$. If $w=\lceil(3/(2g))(\log N-\log\log N)+c\rceil$ the upper bound on $\log z_N(2w)$ has limit superior at most $(g/6)^3 e^{-2gc}$. A sufficiently large $c$ gives the upper bound in (2) for any prescribed $\delta$. The lower bound follows from (1) in [the short-passage proof](WILSON_SHORT_WIRINGS.md#1-uniform-result). In a refining regime one must obtain a suitable sign-loss bound at an allowed physical size. Taking (5) as an input to (7) is a consistency check in an already controlled range.

## 5. Alternating whole slices, with no contour remainder

Here is a separate sufficient test with an exact finite propagation identity. Use $w<L$ with $D=L-w$ even. Fuse the endpoint pair of each passage into a single site, leaving a cycle of $2D$ sites. Sites are double spatial slices, or paired double slices at the two exceptional locations. The positive density is a product of site and consecutive-edge factors. Both $F,G$ read even sites at distance $D$ and have mean zero. Write $P,Q$ for the conditional projections onto the even and odd sites respectively. Define the positive contraction
$$
         M=PQP \quad\text{on the even functions},\qquad
                       m=D/2 ,
$$
where even functions means measurable with respect to the even sites, with no symmetry under sign change intended. This heat bath redraws all sites of one parity at once, independently given the other parity.

For **every** polynomial $p$ of degree at most $m$,
$$
              \langle F,p(M)G\rangle
                     =p(1)\frac{1-\mathcal P}{1+\mathcal P}.         \tag{8}
$$
For $0\le j<m$ the support of $M^j G$ on the even sites is within $2j$ steps of the initial site, by the Markov property. This omits the support of $F$. Given the odd sites the two readings are conditionally independent. Thus $\langle F,M^jG\rangle=\langle QF,QM^jG\rangle=\langle F,M^{j+1}G\rangle$. Use (1) or the original corner identity for $j=0$. This finite propagation argument is related to [the buffer argument](WILSON_BUFFER_GAP.md#4-transfer-and-physical-rate), with the parity projections taken on the two-copy measure itself.

For $0<\lambda<1$ use $v=1-\lambda$ and
$$
 p(x)=\frac{T_m(2x/v-1)}{T_m(2/v-1)},\qquad
 R=\mathbf1_{(v,1)}(M)p(M),\qquad U_\pm=F\pm G ,
$$
where $T_m$ is a first-kind Chebyshev polynomial. The only fixed functions of $M$ are constants, because the density is strictly positive on the full product. On $[0,v]$ the absolute bound on $p$ is $\operatorname{sech}(D\operatorname{artanh}\sqrt\lambda)$, using $\operatorname{arcosh}(2/v-1)=2\operatorname{artanh}\sqrt\lambda$. On $[v,1]$ we have $0\le p\le1$. Consequently
$$
 \left|\frac{1-\mathcal P}{1+\mathcal P}-
   \frac{\langle U_+,R U_+\rangle-\langle U_-,R U_-\rangle}{4}\right|
                \le\operatorname{sech}(D\operatorname{artanh}\sqrt\lambda).
                                                                        \tag{9}
$$
The rates here are those of $I-M$. The [earlier diffusion filter](WILSON_TWO_WIRINGS.md#3-applying-the-variance-estimate) uses a different generator. The signed differences below are for the whole numerator before division by four.

| Size and width | $\lambda$ | Sufficient upper bound on signed difference | Consequence |
|---|---|---|---|
| $L\ge1750,\ D>7$ | $49/D^2$ | $0.116$ | $\mathcal P\ge0.94$, gap $\ge3/(160L)$ |
| $L\ge500,\ D>13$ | $169/D^2$ | $0.000048$ | $\mathcal P\ge(1+e^{-22})/(1+e^{-11})^2$, gap $\ge7.99/(2L)$ |

Indeed $\operatorname{artanh} u\ge u$. Add $\operatorname{sech}(7)$ to $0.029$, or $\operatorname{sech}(13)$ to $0.000012$ and compare to $3/97$ or $1/60100$, respectively. Both conclusions use the same original transfer as in §1.

For the small widths in [the short-passage theorem](WILSON_SHORT_WIRINGS.md) the unsigned variant fails even on these whole-slice updates. For $U$ measurable on even sites, $\langle U,(I-M)U\rangle=\|(I-Q)U\|^2$. By (1) there and the two-cut decisions this is at most $C e^{-cN^{1/16}}$ for $U_\pm$. Outside $(v,1]$ divide by $\lambda$ to bound the mass. Within $(v,1]$, $0\le1-p(x)\le 2m^2(1-x)/v$ by $T_m'(\cosh t)/T_m(\cosh t)=m\tanh(mt)/\sinh t\le m^2$. Therefore the **weighted** plus term is at least $2-o(1)$ for both rows. Only the signed difference can be small. At longer widths the unsigned test remains possible. No low-mode estimate on refining Wilson boxes is inferred from (9).

## 6. Checks and scope

The [exact replay](scripts/wilson_wiring_length.py) checks 236 bridge splits of positive binary and ternary transfer matrices. It checks the two likelihood products, the error of the cut decision, (1), both terms in (3), their telescope, and (7). For six additional even and odd site projections covering 76,546 assignments it verifies the prescribed degree in (8) and the first failure after that degree. The [outward-rounded record](data/wilson_wiring_length.json) agrees at 192 and 320 bits. For example at $N=2^{256}$ with the independently proved input (5), $w=1701$ gives $D_N(w)<0.00001511$ using (6)–(7). This evaluates an analytic upper bound with an onset condition.

The [Lean file](UnifiedTheory/Audit/WilsonWiringLength.lean) and [axiom replay](scripts/CheckWilsonWiringLength.lean) cover 26 scalar and Hilbert space steps across these two notes, including propagation of the parity moments, the two threshold deductions and the signed polarization. They do not formalize the Wilson integral estimates.

