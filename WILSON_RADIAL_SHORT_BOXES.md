# Small boxes and high energies of the limiting periodic Wilson spectrum

26 December 2026 · Conditional proof for review · [Radial iteration](WILSON_RADIAL_EXTENSION.md) · [Clock](WILSON_DYADIC_SCALE.md) · [Finite-dimensional integral](WILSON_SYM27_REFINED_TRACE.md) · [Wide boxes](WILSON_WIDE_TRACE.md) · [Limiting spectrum](WILSON_PERIODIC_TRACE_LIMIT.md)

## 1. Conclusions, in units of $2^n$ ticks

Assume the estimates of the radial construction through the positive representation, the limiting trace and the analytic estimates in the linked finite-dimensional calculation. We detail the change of blocking rule below. Use $E_j(u,X)$ and $z_u(X,t)=\sum_j e^{-t E_j(u,X)}$ from the limiting spectrum, $V_X=X_1 X_2 X_3$, $P_u$ with true bulk subtraction from [the pressure result](WILSON_UNIFORM_BULK_LIMIT.md), and $S_u(t)=t P_u(\infty,\infty,\infty,t)$. Set
$$
 a=\pi^2/15,\qquad b(t)=\kappa\log_2(1/t),\qquad
 \kappa=11\log2/(3\pi^2),\qquad
 A(L)=\frac{L^{-9/2}}{2^{9/2}\sqrt\pi}
      \prod_{j\in\mathbb Z^3\setminus\{0\}}(1-e^{-2\pi L|j|})^{-6}.
$$
For $m\downarrow0$ and $L$ in a compact subinterval of $(0,\infty)$,
$$
 z_u((m,m,m),Lm)
          = b(m)^{3/2} A(L)\log b(m)
                                      (1+O(1/\log b(m))).             \tag{1}
$$
In particular the log ratio $D_u(m)$ of [the aspect test](WILSON_PERIODIC_TRACE_LIMIT.md#5-a-sharp-alternative-for-one-observable) diverges as
$$
        \tfrac32\log b(m)+\log\log b(m)+2\log A(1/2)-\log A(1)
                                      +O(1/\log b(m)).
$$
This already forces infinitely many finite levels in every box by [the rank alternative](WILSON_REAL_SHAPE_LEVELS.md#4-a-rank-alternative-requiring-just-one-ultraviolet-test).

More quantitatively there exists $\delta>0$ such that as $t\downarrow0$,
$$
 \begin{aligned}
     t^3 S_u(t)&=a+O(b(t)^{-3\delta}\log b(t)),\\
     \frac{t^3}{V_X}\log z_u(X,t)
          &=a+O(b(t)^{-3\delta}\log b(t))\quad
                                     (\min X_i\ge t b(t)^\delta).
 \end{aligned}                                                        \tag{2}
$$
All statements are uniform on compact intervals of $u$. For $R\to\infty$ and $X$ in any fixed compact subset of the positive orthant the number of finite energies, with all multiplicities, satisfies
$$
 \boxed{\displaystyle
 \log\#\{j:E_j(u,X)\le R\}
     =4\left(\frac{a V_X R^3}{27}\right)^{1/4}
       \left[1+O\!\left((\log R)^{-{3\delta}/{2}}
                                      \sqrt{\log\log R}\right)\right].} \tag{3}
$$
Thus at fixed $X$ the spectrum is unbounded but discrete in every bounded energy window. The leading entropy depends on the spatial lengths only through their product. These results do not assume simplicity of the top or uniqueness of a spatially infinite vacuum.

## 2. The radial integral on short terminal periods

For clarity distinguish the coupling $b=b_j$ at the actual stop $j$ from its leading proxy $b(t)$. Use $W_i$ for the number of sites, $m_i$ for the shortest period at level $i$, and first take exact divisions. Define the positive regular integral
$$
 Z_j^0=\int_{\mathcal R_\epsilon}
       \exp[-b A_j-D_j-\sum_y f_{j,y}]\,dU
$$
on a fixed sufficiently small face-chord domain with the periodic lift. Use the radial scalar $K_j$ from [the positive representation (1)](WILSON_RADIAL_EXTENSION.md#1-output-measure) defined using the cover densities regardless of the final periods. For $m_j$ above a fixed threshold and the running prescription valid in the high region, we have
$$
 \begin{split}
 |\log Z_B-\log K_j-\log Z_j^0|
     &\le C W_j(e^{-c b}+e^{-c m_j})
                            +\exp[-c b+C W_j(1+\log b)] .             \tag{4}
 \end{split}
$$
Here $Z_B$ is the original bare partition function. We verify the inputs for the switch in [the earlier last-step proof](WILSON_SYM27_LAST_STEPS.md), since the positive representation cannot be applied unchanged when $m_j\ll b$.

* Use a last index $l\le j$ with $m_l\ge C_* b_l$ and $D\sigma>\log16$ in the prefix. By (1)–(4) of the positive representation the upper comparison with $K_l I_l e^{-L_l}$ and the lower one at empty marks cost $C W_l e^{-c b_l}$ in log. Here $L_i=b_i\mathcal B_i+D_i^{\rm ext}+\sum f_{i,y}^\#$. If there is no such level start from the initial Wilson weight at $l=0$ with the same comparisons by its initial witness allocation. The number of last steps is $O(1+\log b)$ since $m_{j-h}=2^h m_j$ and $b_{j-h}\le b+C(1+h)$. In particular $W_l/W_j\le C b^8$ for large $b$.
* In a last step from $i$ use [the marked integral (1) and §6](WILSON_MARKED_FLUCTUATIONS.md#1-statement) with the true untruncated prices, stationary centers, corrections and radial normalizers. Keep the original witnesses. Use a fixed large $L$ in that estimate. Relative to $\mathcal N_{b_i} e^{-b_i\mathcal B_{i+1}}$ the upper bound for prescribed marks and exceptional set is
  $$
      \exp[-\mathcal J_A-c b_i(|\Gamma|+|\Gamma'|+|T|)] .
  $$
  For empty input and output marks use the compact term $T=\varnothing$ for the lower bound. It is exactly the regular integral defining $\mathcal J_A$ at the prescribed empty output, since [the strict backward margin](WILSON_REGIONAL_INSERTIONS.md#2-a-local-test-with-a-strict-backward-margin) makes all input tests automatic there and no new mark is born. This is a statement on $I_{i+1}=1$.
* In that formula,
  $$
     \mathcal J_A=(d_i+d_i^{\rm rem})W_{i+1}+L_{i+1}
                       -b_i\mathcal B_{i+1}
                  +O(|\Gamma'|+ W_{i+1}e^{-c m_{i+1}}).
  $$
  Indeed use [the compact normalization argument §5](WILSON_RADIAL_RECURSION.md#5-localization-near-prescribed-output-marks) **before** the finite-range replacement. At an anchor distance $r$ from the holes use a completion on a small fixed fraction of $\min(r,m_{i+1})$, and take $r=\infty$ with no holes. The comparison by freezing the exterior vectors, interpolation and decoupling costs $C(e^{-c r}+e^{-c m_{i+1}})$. Only centered classical terms enter this comparison with coefficient $b_i$, and their constant and linear Taylor terms have been subtracted before using the scaled vector moments. The remaining leading replacement has coefficient $b_{i+1}-b_i=O(1)$. The same two errors bound comparisons of clamped tilts by the common regular cube estimate. Near the holes the regular and clipped contributions cost a bounded amount per anchor. Summing gives the displayed error. This version uses no embedding of a patch of radius $C_* b_i$. It also applies when the original one-segment tilt assignment is used throughout the run, which suffices here.
* Absorb the hole count in the loss on marks. The sums over old marks and exceptional variables cost at most $(1+e^{-c b_i})^{65 W_{i+1}}$ after reducing $c$. Including $d_i^g$ from the cover even in these steps costs $O(W_{i+1}e^{-c b_i})$ by [the small-source recursion](WILSON_RADIAL_EXTENSION.md#3-summation-and-the-term-with-no-extra-price). Thus the same scalar per site works on all shapes, regardless of $l$. The errors sum as in §3 of the earlier last-step proof using $W_{j-h}=16^hW_j$, the polynomial bound on $W_l/W_j$, and $\sum_h16^h e^{-c 2^h m_j}\le C e^{-c' m_j}$.
* At the last level empty marks and small enough chords give exactly the displayed regular action. Its integral is at least $\exp[-C W_j(1+\log b)]$ by identity caps of radius $c/\sqrt b$. Off that event the leading price costs at least $c b$ by [the exterior lower bound](WILSON_EXTERIOR_MARKS.md#1-result-and-which-transition-it-uses). The remaining bounded densities and mask count cost at most $C W_j$ in log. This proves (4).

## 3. From the terminal integral to the two temperature ranges

We specify exactly which finite-dimensional results are used. For integer terminal periods between $c b^\omega$ and $C b^{2\omega}$ with $\omega$ sufficiently small take $\epsilon'=b^{-1/2+1/50}$. The log cost from (4) is smaller than any fixed inverse power of $b$. The same is true of restricting all chords to $\epsilon'$: $W_j(1+\log b)=o(b(\epsilon')^2)$. On the restricted domain the replacements
$$
            b A_j+D_j+\sum f_{j,y}\ \longrightarrow\ b S_j^+
$$
cost at most $C W_j(b(\epsilon')^3+(\epsilon')^2+b^{1-P})=O(b^{-c})$. Use the three-face remainder of [the radial saddle proof](WILSON_ISOTROPIC_SADDLES.md), the two-face terms of [the coefficient recursion](WILSON_ISOTROPIC_COEFFICIENTS.md), and the uniform regular correction bound. The signed transfers disappear on a full periodic sum. The positive action at positive depth contains $S_W/8$ and squared rows with exponentially bounded transported face kernels. Its flat quadratic multiplier on the curl range is uniformly elliptic and the extension differs from identity by $O(|p|^2)$ at zero, with uniform kernel moments of each fixed order, by [the saddle proof (3)](WILSON_ISOTROPIC_SADDLES.md#2-a-uniform-analytic-branch). At depth zero use the bare Wilson action. The paths act on the faces by adjoint transport and center operations preserve the action.

These are the inputs of [the finite chart §§2–5](WILSON_SYM27_REFINED_TRACE.md#2-the-action-entering-the-chart) and [the short fourth side calculation §§2–4](WILSON_WIDE_TRACE.md#2-the-determinant-for-a-short-fourth-side). In particular the shifted Gaussian determinants apply to this positive reference, and the constant-column leading quartic is $2\sum_{i<l}|A_i\times A_l|^2$ in their unit-Jacobian coordinates. The torus-dependent determinant corrections from the smooth multiplier are bounded by its uniform Fourier tails. All radial pin normalization terms have been included before this calculation. There are no pins in the terminal chart.

Here is the precise use of those estimates, conditional on their analytic justifications. Take a spatial cube of integer side $N$ and an integer clock $s$ in original ticks, and write $z_B$ for its ordinary normalized transfer trace. Use $\omega$ small enough for all the strict polynomial margins there and then $0<\delta<\omega/16$ sufficiently small.

1. For $N/2^j\asymp b^\omega$ and compact $L=s/N>0$ one has
   $$
        z_B(s;N,N,N)=b^{3/2} A(L)\log b\,(1+O(1/\log b)).
   $$
   Use the Perron subtraction by two longer clocks in §5 of the finite chart. The scalar $K_j$ is exponential in the original volume and drops out. Rounding to arbitrary integers uses the pressure **after** subtraction of the common term there. No convergence of a coarse eigenvalue is required.
2. For $s/2^j\asymp b^\omega$ and $x=\lceil s b^\delta\rceil$, let $p$ denote the original pressure per site, and $p_*$ the common term per site at the stop. For $y=x,2x,4x,8x,16x$ the same chart and the shorter-side estimate give
   $$
   \begin{aligned}
     s^4[p(s,y,y,y)-p_*]&=a+O(b^{-3\delta}\log b),\\
     s^4[p(y,y,y,y)-p_*]&=O(b^{-4\delta}\log b).
   \end{aligned}
   $$
   These follow from the thermal sum $T(r)=a r^3+O(1+\log r)$ at $r=y/s$ and an $O(\log b)$ contribution to the log integral after the extensive terms are removed. The comparison permits any fixed constant factor in $x$. Now use [the pressure inequality (9)](WILSON_WIDE_TRACE.md#4-sending-the-other-lengths-to-infinity-without-a-chart-there) on three and four axes respectively. This proves the two estimates also at $y=\infty$. By separate monotonicity they hold for **every** spatial triple $\mathbf M$ above $x$, in the first line with clock $s$ and in the second with clock $\infty$. Hence
   $$
         s^4[p(s,\mathbf M)-p(\infty,\mathbf M)]
                   =a+O(b^{-3\delta}\log b).
   $$
   Finite triples give $s^3\log z_B(s;\mathbf M)/\prod M_i$ on the left. The triple of infinities gives the thermal pressure difference. In particular there is no assumption about the spatial aspect ratios beyond the lower bound on each side.

For (2) at small fixed $t$ let $k=\lceil\log_2(b(t)^\omega/t)\rceil$, take $j=n-k$ and $s/2^n\to t$. By [the scale result (4)](WILSON_DYADIC_SCALE.md#1-a-common-scale-parameter),
$$
       b_j\to t_k=\kappa k+O(1+\log k)
                      = b(t)+O(1+\log b(t)).
$$
In this application of the bounds for large $b$, choose $t$ small first, hence $t_k$ large, and then take all sufficiently large $n$. The constants in the bounds are independent of $j$. This gives the second range at the stated shapes by the trace and mixed pressure limits, including the allowed fixed factors in $x$. For (1) make the same choice using $m$ instead of $t$ in $k$, $N/2^n\to m$, $s/2^n\to Lm$, and apply the first range. Replacing $t_k$ by $b(m)$ changes the main factor by relative $O(\log b(m)/b(m))$. This proves (1)–(2). It uses the large-$n$ limit at each fixed shape, with uniform inequalities, rather than an interchange with a shrinking time without an error estimate.

## 4. A quantitative count

Fix a compact set of positive spatial shapes. For large $R$ put
$$
 t=(3 a V_X/R)^{1/4},\quad A=a V_X/t^3,\quad
 \varepsilon=(\log R)^{-3\delta}\log\log R .
$$
Then $tR=3A$ and, uniformly for $1/2\le w\le2$,
$$
                        \log z_u(X,wt)=A(w^{-3}+O(\varepsilon)).
$$
The upper bound on the log count is $tR+\log z_u(X,t)\le4A+O(A\varepsilon)$. For the lower bound use probabilities proportional to $\exp(-wt E_j)$ at $w=1+\eta$, $\eta=K\sqrt\varepsilon$, $K$ a sufficiently large fixed constant. With $Y=tE_j$ and $v=3A/w^4$,
$$
       \log\mathbb E_w e^{h(Y-v)}
                   \le A(C h^2+C\varepsilon),\qquad |h|\le1/4 ,
$$
by Taylor's inequality on $(w-h)^{-3}$ when $R$ is large. Markov's bound with $h=\pm c\eta$ for a small fixed $c$ and then $K$ large gives
$$
                 \Pr_w\{|Y-v|>A\eta\}\le 2e^{-c' A\eta^2}.
$$
The retained interval lies below $3A$ since $3-3/(1+\eta)^4>\eta$ for small positive $\eta$. On it $Y\ge v-A\eta$. Removing the weight therefore gives a lower log count at least
$$
        \log z_u(X,wt)+w(v-A\eta)+\log(1-2e^{-c'A\eta^2})
                      \ge 4A-O(A\eta).
$$
Since $A=(a V_X R^3/27)^{1/4}$ and $A\eta^2\to\infty$, this proves (3).

There is a further distinction between the two limits. The many states in (1) occur in shrinking boxes at clock comparable to the spatial side. The estimate (3) counts states at increasing energy in a fixed box. Neither excludes a sequence of low energies approaching zero in growing boxes. The entire discussion concerns the spectrum extracted from periodic partition functions. A construction and identification of the local fields would require additional arguments.

