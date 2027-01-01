# One unshifted reflected closing in place of a moving-state estimate

28 December 2026 · Conditional proof for review · [Seven-copy lemma](WILSON_SEVEN_FOLD_RIGIDITY.md) · [Four-copy comparison](WILSON_TWO_STAGE_EVEN_FOLD.md) · [Shorter widths](WILSON_KLEIN_CONTINUATION.md)

## 1. One rectangle for the weak tests

Use the common isotropic Wilson rectangular extraction of [the even comparison](WILSON_EVEN_FOLD_DEFECT.md), compact at all fixed positive ratios, with common coefficients, compatible refinements and integer momentum lifts. Lengths are in units of the physical width $r$, and energies are multiplied by $r$. Write $Y$ for the log ordinary thermal trace in Perron units, $G_0$ for the electric-neutral zero-momentum gap and $G_I$ for that gap in the invariants of the three site reflections and exchange of the two equal short axes. Remove the ordinary vacuum once in each gap. Take
$$
 \begin{split}
  &P=1+Y(1/8;1,1,1)\le c_*Q^4/(1+\log Q)^5,\qquad
    d\ge0,\qquad \delta=Q^{-d},\\
  &B=2^{\lceil(d+5)\log_2 Q\rceil},\qquad T=\lceil QB/\delta\rceil,
       \qquad M=T\delta.
 \end{split}
$$
Here $d$ is fixed, $Q$ sufficiently large and $c_*$ sufficiently small. On spatial sizes $(1,1,s)$ with long coordinate $y$, write
$$
        J(t,s)=\operatorname{Tr}(\Pi_{\rm neutral} R_y
                          T_{\rm Perron}^{nt})
$$
at $n$ ticks per scaled unit. This is an ordinary neutral Wilson integral with time closed by **site reflection of $y$ alone** and normalized by the ordinary top eigenvalue. It is positive at each fixed mesh. No shifts or test observables appear. The following suffice:
$$
 \boxed{\begin{aligned}
  G_0(B)&\ge100\delta,\\
  G_I&\ge Q\quad\text{on the invariant grid through }11B
                          \text{ and at }14T,\\
  \liminf_{\rm mesh}J(3T,B)&\ge \exp(-10^{-12}M).
 \end{aligned}}                                                     \tag{1}
$$
Use the grid and sufficiently small fixed $\beta$ of [the invariant test](WILSON_INVARIANT_TUBES.md#4-choosing-the-samples). The conclusion is a uniform positive physical gap on the neutral space of all sufficiently large even spatial cubes of sufficiently fine meshes on the extraction. These assumptions, including the very small lower estimate in (1), are **open**. The [local conclusion](WILSON_NEUTRAL_TUBES.md#5-neutral-trace-large-cubes-and-local-observables) requires its own additional hypotheses.

One may replace $J$ by the reflected integral divided by the **ordinary partition integral** at the same periods. This ratio is at most $J$, and can be used without the vacuum normalization. One can also use the identity electric bit alone if the lower bound has a factor eight of slack. Each of the eight integrals in the neutral projection is positive in configuration coordinates. Their average is at least one eighth of any one term.

## 2. Both odd powers preserve the signs

Write $K(t,s;\alpha)$ for the neutral trace with the same reflection and transverse translation $\alpha$, in ordinary bulk and planar subtraction. Thus
$$
        K(t,s;0)=e^{t h(s)}J(t,s),\qquad
        h(s)=s[p_3(1,1,s)-p_2(1,1)]
$$
in a common limit. All finite-mesh statements about leading exponents use their actual subtracted versions before passage to the limit. As in [the two-stage comparison](WILSON_TWO_STAGE_EVEN_FOLD.md#2-estimates-common-to-the-two-clocks), take
$$
        s_i=B(1-w+iw/4),\quad i=0,\ldots,4,\qquad
        f_i(\alpha)=e^{-T h(s_0)} K(T,s_i;\alpha),\qquad
        q=e^{-M/10^9}.
$$
For (1) use $w=1/4$. More generally the argument below uses the following conditions:
$$
 \begin{aligned}
   &0<w\le1/4,\quad Q^5\le M\le2QB,\quad T\ge2B,\quad
      \log(BT/w)=O_d(\log Q),\\
   &G_0(s_i)\ge40\delta,\qquad G_I(14T)\ge Q,\qquad
                        T h(B/2)=o(QB),\\
   &3T[h(s_0)-h(B)]\le10^{-11} M,\qquad
            \liminf_{\rm mesh} J(3T,B)\ge e^{-10^{-11}M}.
 \end{aligned}                                                     \tag{2}
$$
Here $w$ is rational. For (1), $h(B/2)\le P/(2B)=o(\delta)$ by the [square bound](WILSON_SQUARE_GAP.md#2-the-logarithmic-cost-on-a-long-rectangle). The [ordered projection comparison](WILSON_INVARIANT_TUBES.md#4-choosing-the-samples) with left reference $B/2$ gives $G_0(s_i)\ge(1-2w)100\delta-2w h(B/2)$. Thus (2) holds.

Use the finite group of transverse translations at each mesh. As in [the signed reading](WILSON_ODD_FOLD_TUBES.md#2-what-the-odd-power-preserves), on each of the five spatial shapes:
* Among states with $p_y=0$ and a given transverse label at most one level below $\delta$ can occur. This follows by taking moduli of all unit combinations of two hypothetical eigenvectors and using $G_0$. The order-two longitudinal alias exits every bounded energy list.
* After the normalization at $s_0$ the discarded absolute weight costs at most $\exp(-M/2+o(M))$ at time $T$. Indeed $Y(T/2;1,1,s_i)\le D(s_i,s_i)\le2P+(P/2)\log B=o(M)$ in the limit. Here $D(s,t)=t h(s)+Y(t;1,1,s)$. At $jT$ the cost has $-jM/2$ instead.
* The remaining term has sign $\pm1$, so its $j$-th power has the correct sign at $jT$ for **both** $j=3,7$. At the zero label the retained level is just the vacuum.

Thus up to errors tending to zero with the mesh,
$$
 \begin{split}
    \|f_i\|_\infty&\le e^{o(M)},\quad
       |\bar f_i-e^{T(h(s_i)-h(s_0))}|\le e^{-M/3},\\
    |f_i^{*j}(0)-e^{-jT h(s_0)}K(jT,s_i;0)|&\le e^{-M/3}
                                                        \quad(j=3,7).
 \end{split}                                                       \tag{3}
$$
For the last estimate expand the powers at each Fourier label, summing one absolute tail and bounding the other factors by the total absolute sum $e^{o(M)}$. Equations (2) and (3) at $i=4$ give $f_4^{*3}(0)\ge q$ on sufficiently fine meshes, with slack.

## 3. The second reading and the pressure estimate

For each $\alpha$ the folded sum gives the five $f_i(\alpha)$ as moments of a positive measure. Their symmetries and support bounds are [those of the four-copy proof](WILSON_TWO_STAGE_EVEN_FOLD.md#3-two-moment-representations). In detail the mass is at most $e^{o(M)}$, and a contributing exponent per unit of $s$ cannot exceed $D_{\rm mesh}(T,T)/T$, by varying to arbitrarily large lengths at the same mesh and dropping the time closing. Thus the support is bounded by $\exp[(wB/4)D_{\rm mesh}(T,T)/T]\le q^{-1}$ for sufficiently fine meshes.

For $j=7$, the folded cut at zero shift has spatial aspect $14T$. Apply [the exchange decomposition](WILSON_EXCHANGE_CLOCKS.md#3-keeping-a-single-additional-folded-level). With the same normalization as (3), the retained terms give
$$
          a x^i+b y^i,\qquad
          x=e^{wB h(14T)/8}\ge1,\quad 0\le y\le x,\quad a,b\ge0 .
$$
Only the even vacuum and at most one exchange-odd level below $Q/10$ are needed. The latter multiplicity follows from the modulus argument on exchange-odd combinations and $G_I(14T)$. All omitted terms have folded slopes at most $-Q/24$ for large $Q$ since $h(14T)=o(Q)$. Propagating from $B/2$ costs at most
$$
           \exp\{D(B/2,7T)-(B/4)Q/24\}\le e^{-QB/110},
$$
as $D(B/2,7T)\le7T h(B/2)+o(M)=o(QB)$. The even part dominates the odd part **before** truncation at $i=4$, so $a x^4\ge b y^4-e^{-QB/110}$. The limiting $x,y$ and $a,b$ are at most $e^{o(M)}$ by the square bound and the estimate at $i=0$. These assertions can be read after further extraction at each fixed choice of parameters. With $M\le2QB$, the comparison numbers and the finite group moments satisfy (1) of [seven-copy rigidity](WILSON_SEVEN_FOLD_RIGIDITY.md) with slack on sufficiently fine meshes. The mesh is taken fine at fixed $Q,B,T$ before increasing those parameters.

From that lemma $\bar f_1\ge q^{14}$ and $\bar f_4\ge(1-q^{16})\bar f_1$. Use (3) and the nonincrease of $s h(s)$ to get in the limit
$$
           \tfrac34 w T h(B)
              \le T[h(s_1)-h(B)]\le 4 q^{16}.                      \tag{4}
$$
In (1) this gives $B h(B)\le\exp(-10^{-8}QB)$. Apply [the root potential and vacuum return](WILSON_ODD_FOLD_TUBES.md#4-returning-to-finite-aspect) with a sufficiently small fixed grid parameter to obtain $p_3(1,1,1/2)\le e^{-cQ}$. The return comparison from $G_0(B)$ with left reference $1/2$ gives $G_0(1)\ge\delta/B$. The [dyadic conclusion](WILSON_DYADIC_MOMENTUM.md#8-removing-the-short-length-growth-assumption-for-the-gap-criterion) applies since $B/\delta$ grows polynomially. Only the zero-momentum spaces were tested directly.
