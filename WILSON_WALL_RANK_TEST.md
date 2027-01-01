# A test on just one conditional half cylinder and zero-momentum levels

28 December 2026 · Conditional reduction for review · [Two time scales](WILSON_TWO_STAGE_EVEN_FOLD.md) · [Wall law](WILSON_WALL_CONDITIONING.md) · [Channel gap](WILSON_ODD_CHANNEL_GAP.md) · [Information](WILSON_HALF_RANK_INFORMATION.md)

## 1. A sublinear rank threshold

Take the compatible rectangular Wilson family with the hypotheses and scaled length units of the first link, in particular $P\le c_*Q^4/(1+\log Q)^5$ with $Q$ large. Fix $d>10$ and use
$$
  \delta=Q^{-d},\quad B=2^{\lceil(d/2+5)\log_2 Q\rceil},\qquad
  T_1=\lceil Q^5/\delta\rceil,\qquad T_2=\lceil QB/\delta\rceil .
$$
Use only the following **direct spectral tests**.

* On $(1,1,B)$ require $G_+(B)\ge1/B$ on neutral zero-momentum states even under reflection of the long axis, retaining both parities along the other axes. Remove the ordinary Perron state once.
* Require $G_I\ge Q$ on the [invariant grid](WILSON_INVARIANT_TUBES.md#4-choosing-the-samples) through $11B$, at the seven lengths $B/8,B/4,B/2,B,2B,4B,8B$, and at $8T_1,8T_2$. This sector also imposes the two short-axis site symmetries and their exchange.

For the remaining input, use only the spatial shape $(1,1,B)$ at time separation $B$. With $n$ ticks per scaled unit set $l=Bn$. Sample at finite padding $h$ with both outside ends free as in [the exact wall construction](WILSON_WALL_CONDITIONING.md#1-an-open-temporal-interval). Conditional on the full record of links along the two reflection walls, look at just one of the two arms. Write $d_\rho(W)$ for the number of singular values greater than $\rho$ of the conditional expectation between its two endpoint slices, including the constant mode. For some fixed $0<\rho<1$ require
$$
 \boxed{\displaystyle
   \liminf_{\rm mesh}\limsup_{h\to\infty}
      \mathbb E_h\frac{1}{1+d_\rho(W)^2}
              \ \ge\ \frac{9600\,\delta B}{1-\rho^2} .}            \tag{1}
$$
All laws at fixed mesh use the same bare coefficient. The right side tends to zero as $Q$ grows. An ordinary count need only be controlled on a portion of the wall records.

**Consequence.** The direct tests and (1) imply a positive physical neutral gap on all sufficiently large even spatial cubes at sufficiently fine mesh on the indicated extraction, for large enough $Q$ and small enough $c_*$. Indeed (2) of [the channel gap estimate](WILSON_ODD_CHANNEL_GAP.md#2-a-scale-independent-normalization) with $g=1/B$ and $\tau=B$ gives $G_-(B)\ge100\delta$. Also $1/B\ge100\delta$ for large $Q$. Thus the first line and the strong tests of [the four-copy criterion](WILSON_TWO_STAGE_EVEN_FOLD.md#1-only-one-weak-spatial-shape) hold. That criterion proves the claim, with the same additional conditions for [selected continuum fields](WILSON_NEUTRAL_TUBES.md#5-neutral-trace-large-cubes-and-local-observables).

For clarity about sizes, suppose the lower probability (same order of limits) of $d_\rho(W)\le C Q^a$ is at least $c Q^{-b}$ for some $a,b\ge0$, $C,c>0$. It suffices to use $d>10+4a+2b$ for these bounds on that family. Equivalently at fixed positive probability a count at most $C B^\eta$ works whenever
$$
                  0\le\eta<\frac{d-10}{2(d+10)} .                 \tag{2}
$$
This permits any prescribed power strictly below $1/2$ by choosing $d$ large. The inequalities on the actual law must hold for the corresponding tested lengths.

## 2. A matching or information test

At the same separation use $\Omega_W$ and $I_W$ of [the matching calculation](WILSON_HALF_RANK_INFORMATION.md). One may replace (1) by **either** of the following lower bounds, with the identical two limits on the left:
$$
 \begin{aligned}
 \liminf_{\rm mesh}\limsup_{h\to\infty}\mathbb E_h\Omega_W
                             &\ge 200\,\delta B,\\
 \liminf_{\rm mesh}\limsup_{h\to\infty}\mathbb E_h e^{-2I_W}
                             &\ge 50 e^2\,\delta B.
 \end{aligned}                                                     \tag{3}
$$
Indeed the information inequality implies the first from the second. The first gives the required odd gap by (2) of the same link. For example a conditional information bound $I_W\le\eta\log B+C$ on a fixed positive fraction of these wall records suffices under (2). In this scalar inequality $e$ is the base of the natural logarithm.

The two endpoints can be assigned between the two arms by a general decision rule after the wall record has been given. The first test in (3) requires an average Bayes error at least $100\delta B$ with a fair prior. A coarse approximation to the record can increase this error. Therefore success with a few Wilson loop measurements or a particular classifier would not establish (3) for the fine cuts.

The two spectral tests, the conditional estimates, and the hypotheses needed for a common continuum family are **unproved** in this application. The estimates do not follow simply from independence of the two arms at a fixed record. In particular that independence goes across space, while the rank and matching estimates concern time transmission within one arm.

