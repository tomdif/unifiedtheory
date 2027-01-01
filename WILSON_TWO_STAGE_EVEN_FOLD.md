# Two time scales and four copies of the reflected trace

28 December 2026 · Conditional reduction · [Four-copy lemma](WILSON_FOUR_FOLD_RIGIDITY.md) · [Even-power calculation](WILSON_EVEN_FOLD_DEFECT.md) · [Two earlier clocks](WILSON_TWO_LENGTH_FOLD.md) · [Conditional rank test](WILSON_WALL_RANK_TEST.md)

## 1. Only one weak spatial shape

Use the compatible Wilson rectangular extraction of the second link, at all fixed positive ratios and a common bare coefficient. Use its notation $G_I,G_0,G_-$ on the scaled spatial periods $(1,1,s)$, $P=1+Y(1/8;1,1,1)\le c_*Q^4/(1+\log Q)^5$. The group in $G_I$ fixes the two short axes as a pair and includes their exchange. Fix $d>10$, take $Q$ sufficiently large for the fixed $d$, and set
$$
 \delta=Q^{-d},\quad B=2^{\lceil(d/2+5)\log_2 Q\rceil},\quad
 T_1=\lceil Q^5/\delta\rceil,\qquad T_2=\lceil QB/\delta\rceil.
$$
The following are sufficient inputs for a positive uniform physical neutral gap on all sufficiently large even cubes of all sufficiently fine meshes of the extraction:
$$
 \begin{array}{rl}
 G_0(B),G_-(B)&\ge100\delta,\\
 G_I&\ge Q\quad\text{on the invariant grid through }11B,\\
 G_I&\ge Q\quad\text{at }B/8,B/4,B/2,B,2B,4B,8B,\ 8T_1,8T_2 .
 \end{array}                                                       \tag{1}
$$
The grid parameter $\beta$ is sufficiently small. The first line asks only for the union of two neutral spaces at zero longitudinal momentum: those **even under $R_y$ at transverse momentum zero** and those **odd under $R_y$ at any transverse momentum**. In particular a weak lower bound is needed on just one spatial shape. The strong tests use only $G_I$. All these estimates concern the refining Wilson family and remain unproved.

## 2. Estimates common to the two clocks

As before $D(s,T)=T h(s)+Y(T;1,1,s)$ after ordinary bulk and planar subtraction, $0\le s h(s)\le P/4$ for $s\ge1/8$, and $s h(s)$ is nonincreasing. In either application choose $T=T_1,T_2$, set $M=\delta T$ and use
$$
              s_i=B(1-w+iw/4),\quad 0\le i\le4
$$
for rational $0<w\le1/4$. Assume for now
$$
  G_0(s_i),G_-(s_i)\ge40\delta,\qquad
            T h(B/2)=o(QB).                                      \tag{2}
$$
In both applications $M\ge Q^5$, $M\le 2QB$, $T\ge 2B$ and $\log T=O_d(\log Q)$. For $B/2\le s\le B$, the square comparison gives
$$
   Y(T/2;1,1,s)\le D(s,s)\le 2P+(P/2)\log B=o(M).
$$
Define $q=\exp(-M/10^7)$. All estimates below use the large-parameter limits **after** mesh limits. We will apply the four-copy lemma at sufficiently fine finite meshes with slack, separately at each fixed set of parameters.

Write $K(T,s;\alpha)$ for the neutral trace closed by $R_y$ and transverse translation $\alpha$, with the same two subtractions as $D$. Normalize by a common factor independent of $i$:
$$
    f_i(\alpha)=e^{-T h(s_0)}K(T,s_i;\alpha),\qquad
    R_i=f_i^{*4}(0),\qquad V_i=e^{-4T h(s_0)}K(4T,s_i;0).
$$
We use the following estimates up to an error tending to zero on the meshes:
$$
 \begin{split}
  \|f_i\|_\infty&\le e^{o(M)},\\
  |\bar f_i-e^{T(h(s_i)-h(s_0))}|&\le e^{-M/3},\\
  |R_i-V_i|&\le e^{-M/3}.                                        \tag{3}
 \end{split}
$$
For the first, drop the closing and use monotonicity of $h$. For the others use [the signed Fourier reading](WILSON_ODD_FOLD_TUBES.md#2-what-the-odd-power-preserves). At each transverse integer label at most one level below $\delta$ can survive by the modulus argument and (2). Its sign is positive by the odd test. The longitudinal order-two alias leaves bounded energies by the integer lift. The total omitted absolute weight after normalization at $T$ is at most $e^{-M/2+o(M)}$ by the earlier clock, and at $4T$ it is at most $e^{-2M+o(M)}$. The fourth power of the leading Fourier term at each label is the leading term at $4T$. The cost of restoring the tails in the powers uses three sup bounds $e^{o(M)}$. The zero coefficient has just the vacuum on the retained list. This proves (3), by extraction at fixed shapes if needed.

## 3. Two moment representations

For each $\alpha$ at finite mesh the [shifted fold](WILSON_FOLDED_MOMENTA.md#2-a-positive-integral-bounding-every-fourier-coefficient) gives $f_i(\alpha)=\int z^i\,d\mu_\alpha(z)$ with positive weights. The lengths are chosen with the required even ticks. Spectral slopes $\xi$ per unit of $s$ give $z=\exp((wB/4)\xi)$. The functions are even in $\alpha$ by reversal of the transverse axes. The mass is at most $e^{o(M)}$ by (3). Here is a support bound avoiding any spectral assumption on the shifted spatial seams. At this same cutoff and fixed $\alpha$, the positive folded sum at all larger even lengths $s$ is bounded, before the common normalization, by the ordinary rectangular partition at $(s,T)$. In the ordinary $s$ reading the top exponent is at most $D_{\rm mesh}(T,T)/T$ by retaining its contribution at clock $T$, with the same subtractions. Letting $s$ tend to infinity **on this mesh** bounds every contributing slope above by this top exponent. The square estimate at $T$ bounds
$$
       (wB/4)D_{\rm mesh}(T,T)/T
                 \le O(P(1+\log T))+o_{\rm mesh}(1)=o(M)+o_{\rm mesh}(1).
$$
Thus the first representation meets the support and mass bounds $q^{-1}$.

The second representation is at zero translation. By [the exchange decomposition](WILSON_EXCHANGE_CLOCKS.md#3-keeping-a-single-additional-folded-level), $V_i$ is a sum of two nonnegative parts with even part at least odd part, now referring to **exchange** of $u,v$. The folded cut has long length $8T$. In the even part only the vacuum needs retaining below $Q/10$, and in the odd part at most one state survives by the two-vector modulus argument from $G_I(8T)\ge Q$. Thus
$$
        V_i=a x^i+b y^i+e_i,\qquad x=e^{wB h(8T)/8}\ge1,\qquad
        0\le y\le x,\quad a,b\ge0.                                \tag{4}
$$
Here one may take limiting values after extraction of the two terms, setting the odd coefficient to zero if absent. The discarded contributions are bounded by the folded sum at $B/2$ and propagation over $s_i-B/2\ge B/4$. Indeed $h(8T)=o(Q)$, so for large parameters the discarded slopes are at most $-Q/24$. Since $D(B/2,4T)\le4T h(B/2)+o(M)=o(QB)$,
$$
                    0\le e_i\le e^{-QB/110}.
$$
Use a slightly reduced strict cutoff in a mesh proof. The slopes follow from the transfer over half the $s$ length with the volume subtractions, and the earlier folded sum is bounded by the time reading without projection or closing. The bounds also justify subsequence extraction at each fixed set of lengths. Here $x\le e^{o(M)}$, and $a+b\le e^{o(M)}$ by (3). Since $f_0$ is even,
$$
            R_0=\int (f_0*f_0)^2\ge\bar f_0^4\ge1-o(1).
$$
Hence $a\ge1/3$ for large parameters by even dominance at $i=0$ and the error bound. Equations (3) and (4) imply (1) of [the four-copy lemma](WILSON_FOUR_FOLD_RIGIDITY.md), since $M\le2QB$ and $q^{10000}=e^{-M/1000}$. Use the limiting $a,b,x,y$ as comparison numbers on sufficiently fine meshes. This avoids interchanging a spatial group limit with a decomposition into bins.

By that lemma and (3),
$$
     \bar f_1\ge q^{20},\qquad
     e^{-T(h(s_1)-h(B))}\ge 1-2q^{26}
$$
in the limit. The second estimate divides only by the first lower bound and absorbs the two errors $e^{-M/3}$. Thus
$$
                \tfrac34 w T h(B)
                \le T[h(s_1)-h(B)]\le4q^{26}.                      \tag{5}
$$
We used the nonincrease of $s h(s)$. The first sample $s_0$ itself need not have a stable ratio with $B$.

## 4. Producing (2) twice

The ordered comparison with left reference $B/2$ transports either test at $B$ to $s_i$ with lower bound
$$
               (1-2w)100\delta-2w h(B/2).
$$
See [the projection details](WILSON_EVEN_FOLD_DEFECT.md#1-a-test-confined-to-one-reflection-parity).

First take $T=T_1$ and choose rational $w$ between $w_0=\min(1/16,\delta B/(64P))$ and $2w_0$. Then $h(B/2)\le P/(2B)$ gives the gap bound in (2) and
$$
      \frac{T_1 h(B/2)}{QB}
        \le \frac{T_1 P}{2 QB^2}=O(Q^{-2}).
$$
Since $1/w$ grows at most polynomially in $Q$, (5) yields $h(B)\le e^{-10^{-6}Q^5}$.

Use [the intermediate continuation](WILSON_TWO_LENGTH_FOLD.md#4-an-intermediate-continuation). The seven added invariant shapes supply the real gap $Q/8$ on $[B/8,5B]$ in the common enlarged projection. The small parameter there is at most $16P/(QB)\to0$. In the disk $|s-B|<3B/4$ the ordinary leading branch divided by $Q/8$ is bounded by one. On $[B,5B/4]$ it is exponentially small by monotonicity. The slit has harmonic measure at least $1/54$ at $B/2$, so $h(B/2)=o(\delta)$.

Now take $T=T_2$, $w=1/4$. Both estimates (2) follow, the second from $T_2=O(QB/\delta)$. Equation (5) gives
$$
                      B h(B)\le e^{-10^{-6}QB}.
$$
The [root potential and vacuum return](WILSON_ODD_FOLD_TUBES.md#4-returning-to-finite-aspect) applies for a sufficiently small fixed grid parameter, giving $p_3(1,1,1/2)\le e^{-cQ}$. Return $G_0(B)$ to 1 with left reference $1/2$ to get $G_0(1)\ge\delta/B$ for large $Q$. It is enough that $B/\delta$ is polynomial for [the dyadic conclusion](WILSON_DYADIC_MOMENTUM.md#8-removing-the-short-length-growth-assumption-for-the-gap-criterion). The additional local and reconstruction hypotheses for a continuum field statement remain as in [the neutral comparison](WILSON_NEUTRAL_TUBES.md#5-neutral-trace-large-cubes-and-local-observables).

