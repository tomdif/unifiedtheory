# A gap test on a single family of square cross sections

23 December 2026 AST · Conditional research proof for review · [Uniform vacuum tail](WILSON_VACUUM_TAIL.md) · [Three long periods](WILSON_THREE_LONG_PERIODS.md) · [Pressure limits](WILSON_SYM27_TERMINAL_TEST.md) · [Thermal bounds](WILSON_BULK_TRACE.md)

## 1. The proposed criterion

Take an extracted Wilson rectangular table with the positive real-period spectra, common bulk and comparison hypotheses of the linked arguments. Use every electric sector and write $U(t;X)$ for the excited trace in Perron units, $Y=\log(1+U)$ and $\gamma(X)$ for the first excitation, counting multiplicity. Fix a physical length $r$ with the reference range extending below $r/32$. The following criterion uses only the shapes $(r,r,sr)$ and **one** short trace. Use dimensionless quantities
$$
   P=1+Y(r/8;r,r,r),\qquad Q\ge Q_*,\qquad B=Q(1+\log Q).
$$
There are numerical constants $Q_*<\infty,c_*,c>0$ such that the hypotheses
$$
 \boxed{\displaystyle
      r\,\gamma(r,r,sr)\ge Q\quad(1/4\le s\le 11 B),\qquad
                              P\le c_* Q^2 }                        \tag{1}
$$
imply, writing $t=1+2P/Q$,
$$
 \begin{split}
   U(rt;2rt,2rt,2rt)&\le e^{-c Q},\\
   \gamma(X)&\ge c Q/(4rt)\qquad(\min X_i\ge2rt).
 \end{split}                                                        \tag{2}
$$
The second line also holds on the original refining sequence at all sufficiently fine cutoffs of this extraction, after rounding the starting lengths and decreasing the constant. An earlier two-torus ratio can bound $P$: $Y(a)\le 2\log Z(a)-\log Z(2a)$ on the same spatial cube with $a=r/8$. All volume factors in that ratio cancel.

A direct estimate at a clock of order $r$ using the gap alone subtracts a quantity of order $Q$ from the earlier log trace. Here the allowed earlier log trace grows **quadratically** in $Q$. No favorable assumption on the coefficient $c_*$ is intended. The proof below uses very small absolute constants. The claim is a reduction. The two estimates in (1) have not been established for the Wilson family at any scale in the infrared.

## 2. The logarithmic cost on a long rectangle

Use units of $r$ for the rest of the proof. Scale exponents by $r$ and pressures by $r^4$. Use the notation $p_j,F$ of [the comparison with three long periods](WILSON_THREE_LONG_PERIODS.md), and take the fixed spectator pair $1,1$. Put
$$
 \begin{split}
 D(s,v)&=F(1,1,s,v)-s v p_2(1,1),\\
 H(s)&=s[p_3(1,1,s)-p_2(1,1)],\qquad
 D(s,v)=v H(s)+Y(v;1,1,s).
 \end{split}
$$
From [A76](../yang_mills_mass_gap/circle/plaquette_gap_20261211/physical/gap/exterior.md#4-all-thermal-weights-at-once), $s H(s)$ is nonincreasing. In particular
$$
 H(1/8)\le D(1/8,1)=P-1+H(1)/8
                 \le P-1+H(1/8)/64 .
$$
Thus $H(1/8)\le 2P$, $H(1)\le P/4$ and $D(1,1)\le 2P$. Also $H$ is nonincreasing and convex. Bounding the derivative of $D(s,s)$ by $2H(s)$ gives, for $s\ge1$,
$$
                 D(s,s)\le 2P+(P/2)\log s .                         \tag{3}
$$

For $B\le s\le3B$, pressure monotonicity gives
$$
  Y(s/2;1,1,2s)\le D(2s,s/2)\le4D(s/2,s/2)\le C P(1+\log s).
$$
Use a sufficiently small numerical $c_*$ and sufficiently large $Q_*$ to bound this by $Q s/4$. This is possible by the choice of $B$ and $P\le c_*Q^2$. The gap at $2s$ gives $U(s;1,1,2s)\le e^{-Qs/4}$. Read $D(s,2s)$ in both directions, as in (8) of the three-period argument. We obtain
$$
              s H(s)\le s[2H(s)-H(2s)]\le e^{-Qs/4}
                                         \qquad(B\le s\le 3B).     \tag{4}
$$

## 3. From large aspect to a fixed aspect

We claim $H(1/4)\le\epsilon Q$ with the numerical $\epsilon$ from the vacuum-tail estimate. Otherwise by (4) and continuity there is $x_0\in[1/4,B]$ with $H(x_0)=\epsilon Q$. Apply (2) of the [vacuum-tail proof](WILSON_VACUUM_TAIL.md#1-a-uniform-estimate) with $g=Q$ at $s_0=x_0$. Its two required intervals lie in the gap range of (1) and the small-pressure range of (4), respectively. Thus for a fixed sufficiently large numerical $K$,
$$
                     H(x_0+K/Q)\le \epsilon Q/2.
$$
We have increased $Q_*$ to ensure $K/Q\le B$. Convexity bounds the preceding secant by the following one. Since $x_0-1/8\ge1/8$,
$$
              2P\ge H(1/8)\ge H(x_0)+(x_0-1/8)
                                 \frac{\epsilon Q^2}{2K}
                            \ge \frac{\epsilon Q^2}{16K}.
$$
Taking $c_*<\epsilon/(32K)$ excludes this possibility. Now apply the same vacuum-tail estimate from $s_0=1/4$ to get
$$
                     H(1/2)\le C Q e^{-c_1 Q}.                      \tag{5}
$$

It matters that removing the planar subtraction requires no new gap hypothesis on a different cross section. In fact (A76) also applies with one or two spectators infinite, by taking monotone limits. Set $p_*=p_3(1,1,1/2)$. We have
$$
 \begin{split}
        p_2(1,1)&\le\tfrac14 p_2(1/2,1)+\tfrac34 p_1(1),\\
        p_1(1)&\le\tfrac14 p_1(1/2),\\
        p_2(1/2,1)&\le p_*,\qquad p_1(1/2)\le p_* .
 \end{split}
$$
Consequently $p_2(1,1)\le(7/16)p_*$, $2H(1/2)=p_*-p_2(1,1)$, and
$$
         0\le p_3(1,1,1)\le p_*\le (32/9)H(1/2)
                                       \le C' Q e^{-c_1 Q}.         \tag{6}
$$

## 4. Growing the three spatial periods

At the original spatial size the spectral gap gives
$$
       U(t;1,1,1)\le e^{P-Q(t-1/8)}\le e^{-Qt/2},\qquad t=1+2P/Q .
$$
At every shape whose lengths are at least one, the derivative of $F$ in any one length is at most the product of the other three lengths times $p_3(1,1,1)$, by the limiting slope and pressure monotonicity. Increase all three spatial sides to $2t$ at fixed time $t$:
$$
 \begin{split}
       Y(t;2t,2t,2t)&\le F(t,2t,2t,2t)\\
          &\le Y(t;1,1,1)+t(2t)^3 p_3(1,1,1)
                      \le e^{-Qt/2}+8t^4 C' Q e^{-c_1 Q}.
 \end{split}
$$
Here $t\le1+2c_*Q$, so this yields the first estimate in (2), with a smaller positive $c$. The derivative step uses the **absolute** pressure bound (6). Without removing the planar term, the volume factor on the last line would spoil the assertion.

For completeness, use §5 of the three-period argument with three active axes. At each stage start growing sides at twice the current clock and at most double them, stopping at their individual targets. Before doubling the clock the cost in $Y$ is at most $4^3=64$. If the incoming excited trace is $U_j\le 2^{-14}$, then the new excited trace at that same time is at most $128 U_j$. On doubling time,
$$
                     U_{j+1}\le 2^{14} U_j^2 .
$$
By induction the rate lost relative to $-\log U_0$ at the starting clock is at most $14\log 2$. After the targets are reached, take the clocks to infinity. Restoring units proves (2) for sufficiently large $Q_*$. On actual meshes take the nearest integer clock in units of the lattice tick and spatial sides twice that clock. Convergence of the normalized traces at this fixed real shape gives $U_0\le e^{-cQ/2}$ eventually. The dyadic induction takes place on each original lattice, keeping the same bare coefficient. It controls **all** integer targets above the rounded sides.

## 5. A consequence for the proposed infrared tests

On a single extraction put $D_\infty=\lim_{s\to\infty}s^2 p_1(s)$, which exists by (A76). If $D_\infty=0$, then $F(s,s,s,s)=o(s^2)$ by §2 of [the bulk-trace estimate](WILSON_BULK_TRACE.md). Briefly, for any fixed $l$ take $s\to\infty$ in
$$
    s^2[p_j(s,\ldots,s)-p_{j-1}(s,\ldots,s)]
                                  \le l^2 p_j(l,s,\ldots,s)
                    \qquad(j=2,3).
$$
The right side tends to $l^2 p_1(l)$. Send $l$ to infinity. Thus $s^2 p_3(s,s,s)\to0$, and the cube derivative is bounded above by $4s^3p_3(s,s,s)=o(s)$. Integration gives the stated estimate. By monotonicity $P\le1+8^3 F(r/8,r/8,r/8,r/8)=o(r^2)$.

In this case it suffices that along an unbounded sequence of $r$ the lowest gaps on the **one-parameter** family $X=(r,r,sr)$, $1/4\le s\le11\delta r(1+\log(\delta r))$, all exceed a fixed $\delta>0$. Indeed take $Q=\delta r$. The conclusion includes the short trace and the original-lattice bound on arbitrary larger spatial rectangles, without a uniform earlier clock bound on those rectangles. Conversely (2) at one successful test implies $D_\infty=0$ by the exponential estimates of the dyadic induction on cubes and (6) applied at large scales using the resulting small traces (alternatively use the elementary pressure comparison below).

For the latter implication take any large side $s$ and its clock $s/2$. In the scale of §2, $Y(1/2;1,1,1)$ bounds $H(1/2)-H(1)/2\ge(3/4)H(1/2)$. By (6) before its last estimate, this bounds the entire vacuum term $s^4p_3(s,s,s)$ up to an absolute factor. It suffices to use a sequence of dyadic sides with $Y\to0$ given by the preceding induction. Thus $s^2p_1(s)\to0$ by monotonicity. No bound on $D_\infty$ for a general Wilson extraction is assumed to follow just from positivity. This result does not construct a continuum field or establish its mass gap.

