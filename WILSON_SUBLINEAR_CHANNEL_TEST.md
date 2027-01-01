# A sufficient conditional rank growing almost linearly with the aspect ratio

28 December 2026 · Conditional comparison · [Four copies](WILSON_TWO_STAGE_EVEN_FOLD.md) · [Orbit argument](WILSON_REFLECTION_ORBIT_GAP.md) · [Earlier thresholds](WILSON_WALL_RANK_TEST.md)

## 1. One channel

Use the compatible rectangular extraction, $P\le c_* Q^4/(1+\log Q)^5$, and grid of the first link. Fix $d>10$. Take $Q$ sufficiently large, $c_*$ sufficiently small, and
$$
   \delta=Q^{-d},\qquad B=2^{\lceil(d/2+5)\log_2 Q\rceil},
   \qquad T_1=\lceil Q^5/\delta\rceil,\qquad T_2=\lceil QB/\delta\rceil .
$$
Retain the strong tests $G_I\ge Q$ on the indicated grid through $11B$, at $B/8,B/4,B/2,B,2B,4B,8B$ and at $8T_1,8T_2$. In the neutral space on $(1,1,B)$ require
$$
             G_+(B)\ge100\delta,\qquad
             \liminf_{\rm mesh} L_{Bn}\ge200\delta B .              \tag{1}
$$
Here $G_+$ is the **zero-momentum** gap even under the long reflection with all transverse parities. For the second test $n$ is the number of ticks per scaled unit, and $L_{Bn}$ uses the two long-axis reflection walls and padding limit of [the orbit bound](WILSON_REFLECTION_ORBIT_GAP.md#2-positive-separation-bounds). These requirements and the continuum inputs remain unproved.

Indeed use $g=Q$ in that bound to obtain $G_-(B)\ge100\delta$. The two spaces in (1) of [the four-copy criterion](WILSON_TWO_STAGE_EVEN_FOLD.md#1-only-one-weak-spatial-shape) then both meet their thresholds. Its conclusion gives a uniform physical neutral gap on all sufficiently large even cubes of sufficiently fine meshes on the extraction. The local statement still uses the additional [field hypotheses](WILSON_NEUTRAL_TUBES.md#5-neutral-trace-large-cubes-and-local-observables). The weak zero-momentum test in (1) can now have size $100\delta$ even when $1/B$ is much larger.

It suffices, for a fixed $\rho\in(0,1)$, to prove **one** of
$$
 \begin{aligned}
  \liminf_{\rm mesh}\limsup_{h\to\infty}\mathbb E_h[1/d_\rho(W)]
         &\ge6400\delta B/(1-\rho^2),\\
  \liminf_{\rm mesh}\limsup_{h\to\infty}\mathbb E_h e^{-I_W}
         &\ge200\delta B/c_0,\qquad c_0=(2/e)(1-1/\sqrt2).
 \end{aligned}                                                     \tag{2}
$$
A lower probability at least $c B^{-\zeta}$ of $d_\rho(W)\le C B^\eta$ **or** $I_W\le\eta\log B+\log C$ is enough provided
$$
                        \eta+\zeta<\frac{d-10}{d+10}.              \tag{3}
$$
Take $c,C>0$ and $\eta,\zeta\ge0$ fixed. The union is allowed since $L(W)$ takes a maximum before averaging. This follows from $\delta B\asymp B^{-(d-10)/(d+10)}$. At a fixed positive probability any prescribed exponent $\eta<1$ is admissible by choosing $d$ sufficiently large. This does require estimates at the corresponding lengths, for the full fine record.

## 2. Two orientations and one exchange sign

Here is another sufficient replacement for (1) that leaves a direct weak test on just one symmetry type. Retain the same strong $G_I$ tests. At $(1,1,B)$ require
$$
 \begin{array}{rl}
 G_{\rm ex}(B)&\ge1/B,\\
 \liminf_{\rm mesh} L^{(y)}_{Bn},\quad
 \liminf_{\rm mesh} L^{(u)}_{Bn}&\ge200\delta B .
 \end{array}                                                       \tag{4}
$$
The exchange space is neutral with zero momentum, all three site parities even and **odd** under interchange of the equal axes. The two records now condition on site walls normal to $y$ and $u$, respectively, on the same box with the same time separation. No simultaneous conditioning is used. Each orientation can use either estimate of (2) or the event in (3). By symmetry $v$ has the same bound as $u$.

Indeed the gap $G_E$ in the all-site-even zero-momentum space is at least $1/B$ by the two exchange tests. At momentum zero choose simultaneous site parities. If the state is odd under $u$ or $v$, its modulus lies in this all-site-even space. Apply the scalar phase proof of [the odd estimate](WILSON_ODD_CHANNEL_GAP.md#1-finite-cutoff-statement) with $G_E$ for the modulus, and use the corresponding conditional loss of [the orbit calculation](WILSON_REFLECTION_ORBIT_GAP.md#2-positive-separation-bounds). The resulting lower bound is at least $200\delta B/(B+B)=100\delta$. There is no need to diagonalize exchange simultaneously with the two different short-axis signs. The $y$ estimate from §1 still controls every longitudinally odd state needed, including those with transverse momentum. This proves (1).

In (4) a weaker exchange estimate $G_{\rm ex}\ge b$ with $100\delta\le b\le Q$ is also sufficient if the $u$ threshold is replaced by $100\delta(B+1/b)$. This tradeoff comes from the phase projection term alone. A bound on the unconditional information between time slices does not by itself bound the information **after** conditioning on the entire wall history.
