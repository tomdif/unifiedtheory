# A square tube criterion at the inverse square root up to logarithms

24 December 2026 AST · Conditional proof for review · [Root potential](WILSON_ROOT_POTENTIAL.md) · [Earlier test](WILSON_TUBE_POWER.md) · [Thermal bound](WILSON_BULK_TRACE.md)

## 1. A sufficient input at a single width

Keep the hypotheses of the [square tube comparison](WILSON_QUARTER_GAP.md), including one common real rectangular extraction, integer multiplicities, the planar and bulk identifications, the short-clock determinant, (A76) and the reference pressure bound. Use every electric sector and the neutral spectrum in measuring $\gamma$. Count a repeated highest level as gap zero. Write $\ell_r=1+\log r$ in fixed physical length units with $r\ge1$.

For some finite $K$ depending on the reference data, the following at **one sufficiently large** width $r$ implies a uniform positive physical transfer gap on every sufficiently large spatial rectangle of the extraction and of each sufficiently fine original mesh,
$$
 \boxed{\displaystyle
   \gamma(r,r,sr)\ \ge\ K\,r^{-1/2}\ell_r^{5/4}
       \qquad(1/4\le s\le K\,r^{3/2}\ell_r^{-1/4}).}                \tag{1}
$$
Hence for each fixed $0\le\alpha<1/2$, it also suffices to have $\gamma\ge K_\alpha r^{-\alpha}$ for $1/4\le s\le K_\alpha r^{1+\alpha}\ell_r$. The logarithm at $1/2$ matters. The proof supplies no estimate of $\gamma$ for those Wilson tubes.

More directly, let $U$ be the excited trace in Perron units, $Y=\log(1+U)$ and put
$$
 \begin{split}
 P&=1+Y(r/8;r,r,r),\quad B=C_B(1+P/Q)[1+\log(1+P/Q)],\\
 t&=1+2P/Q,\qquad \ell_Q=1+\log Q .
 \end{split}
$$
For absolute $Q_*$ large, $C_B$ large and $c_*>0$ small, take $Q\ge Q_*$ and the lower reference threshold below $r/32$. Sufficient hypotheses are
$$
            P\le c_* Q^4/\ell_Q^5,\qquad
        r\,\gamma(r,r,sr)\ge Q\quad (1/4\le s\le11B).               \tag{2}
$$
The conclusions for an absolute $c>0$ include
$$
 U(rt;2rt,2rt,2rt)\le e^{-cQ},\qquad
           \gamma(X)\ge cQ/(4rt)\qquad(\min_i X_i\ge2rt).          \tag{3}
$$

## 2. Proof

Measure lengths in units of $r$ and exponents in units of $1/r$, multiplying pressures by $r^4$. Set $h(s)=s[p_3(1,1,s)-p_2(1,1)]$. By [the large-aspect estimate](WILSON_QUARTER_GAP.md#21-the-large-aspect-bound), using only the gap condition and the formula for $B$,
$$
        h(1/8)\le2P,\qquad
        0\le s h(s)\le e^{-Qs/4}\qquad(B\le s\le 3B).
$$
Use $M=1+16P/Q^2$ to fix $n,\epsilon$ from [the root potential bound](WILSON_ROOT_POTENTIAL.md). Since $M\le1+16Q^2$ when $c_*\le1$, we have $\epsilon\ge c'\ell_Q^{-2}$ and $h(B)<\epsilon Q$ eventually. If $h(1/4)>\epsilon Q$, continuity supplies $s_0\in[1/4,B]$ with $h(s_0)=\epsilon Q$. Put
$$
           H(x)=h(s_0+x/Q)/Q,\qquad A=Q/8,\qquad T=QB.
$$
Then $1+H(-A)/A\le M$ by $s_0-1/8\ge1/8$. The real gap is at least one on $[0,10T]$ by $s_0+10B\le11B$, and $H\le e^{-T/4}$ on $[T,2T]$. All hypotheses of the new bound hold. It yields
$$
 Q/8\le C\sqrt{M}(1+\log M)^{5/2}
       \le C'\left(\ell_Q^{5/2}+\sqrt{c_*}\,Q\right).
$$
First choose $c_*$ small and then $Q_*$ large. This contradiction establishes $h(1/4)\le\epsilon Q$.

The [real tail theorem](WILSON_VACUUM_TAIL.md) from $1/4$ gives $h(1/2)\le C Qe^{-c'Q}$ using its original, fixed threshold. The two applications of (A76) in [the square estimate](WILSON_SQUARE_GAP.md#3-from-large-aspect-to-a-fixed-aspect) give $p_3(1,1,1)\le(32/9)h(1/2)$. At time $t$ the unit cube has $U\le e^{P-Q(t-1/8)}\le e^{-Qt/2}$. The absolute pressure now controls enlargement at fixed clock,
$$
           Y(t;2t,2t,2t)\le e^{-Qt/2}+8t^4 p_3(1,1,1),
$$
by convexity in each side and the limiting bound on the slope. Since $t\le1+2Q^3$, the right side is exponentially small in $Q$. Conversion to $U$ gives (3) at the initial shape. The [dyadic growth proof](WILSON_SQUARE_GAP.md#4-growing-the-three-spatial-periods) gives the remaining assertion. In particular the cost at one doubling is $U_{\rm next}\le2^{14}U^2$ while $U\le2^{-14}$. At an original cutoff take the nearest clock to $rt$ and spatial sides twice that clock. Convergence at this fixed geometry supplies the initial trace bound with a decreased exponent for every sufficiently fine mesh. The growth proof then applies at each cutoff separately.

Finally $P\le1+(35/4) C_0 r^2$ by the [thermal estimate](WILSON_BULK_TRACE.md). With $Q=K_0\sqrt r\,\ell_r^{5/4}$, $\ell_Q\le2\ell_r$ eventually for fixed $K_0$. Take $K_0$ sufficiently large to obtain (2)'s pressure hypothesis. Then $11B\le C' r^{3/2}\ell_r^{-1/4}$ eventually, proving (1) with $K\ge\max(K_0,C')$. For fixed $\alpha<1/2$ take $Q=K_0r^{1-\alpha}$ instead. Its fourth power beats $r^2\ell_Q^5$ and the shorter aspect range stated after (1) suffices.

The contrapositive forces a violating tube at every sufficiently large width in a gapless extraction. Two measured channels on a few tubes at one bare coupling cannot exclude such levels. A continuum result would also need construction and identification of the nontrivial limiting field theory.
