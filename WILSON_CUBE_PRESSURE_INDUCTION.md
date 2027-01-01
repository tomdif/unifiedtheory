# From one cube to a uniform pressure bound by adding one period at a time

28 December 2026 · Conditional estimate for review · [Matched slice construction](WILSON_RECTANGULAR_SLICE_REPAIR.md) · [Tilted midpoint](WILSON_TILTED_MIDPOINT_GAP.md) · [Pressure extraction](WILSON_SYM27_TERMINAL_TEST.md#3-a-compact-family-of-limiting-pressure-functions)

## 1. Inputs and conclusion

Fix **one** physical size $r\ge64$, $16\mid r$, $H=rD_N$. Assume the [single-cube repair hypotheses and uniform product conclusion](WILSON_SIMULTANEOUS_CUBE_REPAIR.md#1-statement-and-inputs) on the actual periodic $H^4$ Wilson cube at the given isotropic coefficient, with the smaller fixed inherited loss explained in [the covering argument](WILSON_RECTANGULAR_SLICE_REPAIR.md#3-a-fixed-number-of-stages). No initial pressure bound on the other geometries is used in this deduction. All lengths below are in ticks and use that same coefficient. Set
$$
     V(L)=\prod_{i=1}^3 (L_i/H), \qquad L_i\ge H .
$$
Let $Z_L(t)$ denote the thermal trace of the ordinary transfer over time $t$ on this spatial section in Perron units. Then at sufficiently fine mesh, uniformly in the indicated tick lengths,
$$
 \boxed{\begin{split}
       &\log Z_L(t)\le C_r V(L) \qquad(t\ge H),\\
       &0\le \log\mathcal Z(L_1,L_2,L_3,t)-t L_1L_2L_3 f_\infty
                         \le C_r(t/H)V(L) \qquad(t\ge H).
 \end{split}}                                                       \tag{1}
$$
Here $\mathcal Z$ is the unnormalized periodic partition and $f_\infty$ its infinite-volume log density **at this cutoff**. The constants can depend on the fixed reference and the assumed uniform data. This supplies an ordinary compact pressure input above the fixed reference scale. No bound below that scale or on renormalized field correlations is inferred.

We also get the following surgery on the period-$H$ ring, for any $\epsilon>0$. Begin with any pair of fields with individual marginal log bounds $m\ge1$ against the ordinary probability. Keep a positive part, normalize, and change only within physical distance 1 of a specified time to make the complete slices there equal. Final marginal log bounds are at most
$$
                     C_{r,\epsilon}(m+V(L))^{1+\epsilon}.          \tag{2}
$$
On either branch one may include an arbitrary passive variable in its marginal bound against the same reference times an independent probability for that variable. The passive variable stays unchanged.

## 2. A trace estimate from the surgery

Here and below a marginal log bound $b$ means domination by $e^b$ times the indicated reference. Suppose for some $L$ the surgery is available at starting cost 1 with output cost $b$. Start with independent fields in the true periodic law. Let $X,Y$ be two opposite cuts of the first field and retain $Y$ as a passive variable **on the second branch only**. Each marginal bound holds, with the independent true marginal of $Y$ as its passive reference. Make the cuts at $X$ agree. The first branch still contains its original $Y$ since the support misses that cut. Consequently there is a probability $\omega$ on pairs of cut records dominated by both $e^b\mu_{XY}$ and $e^b\mu_X\otimes\mu_Y$.

The affinity of these latter two probability laws is at least $e^{-b}$ by integration of their common lower bound. For the ordinary transfer $T$ per tick in Perron units, the joint density against two slice Haar measures is $T^{H/2}(x,y)^2/Z_L(H)$. If $p$ is the common marginal density, the affinity is exactly
$$
         \frac{\langle\sqrt p,T^{H/2}\sqrt p\rangle}
                         {\sqrt{Z_L(H)}} \le Z_L(H)^{-1/2}.
$$
Thus $\log Z_L(H)\le 2b$. This is the upper affinity inequality of [the opposite-cut proof](WILSON_ANTIPODAL_INFORMATION.md#1-two-sided-estimates). It works with arbitrary positive overlap and uses no preexisting estimate on the trace. A marginal bound on the second field alone, without carrying $Y$, would not justify this step.

## 3. Induction on the number of enlarged spatial periods

For $k=0,1,2,3$ prove (2) and $\log Z_L(H)\le C_{r,\delta} V(L)^{1+\delta}$ for every $\delta>0$ when at most $k$ periods differ from $H$. The induction is finite. At each stage one may choose a smaller positive exponent for the preceding stage.

Use the spatial anchors and colors of [the rectangular construction §3](WILSON_RECTANGULAR_SLICE_REPAIR.md#3-a-fixed-number-of-stages), with the following changes. Periods equal to $H$ are left completely periodic in the reference cube, including time. On a spatial axis of exactly that length use all integer physical centers mod $r$, split by parity. They have mutual same-parity distances at least 2 because $r$ is even. On a longer axis use the six classes of anchors and blocks of length $H/2$, exactly as in that proof. Use all Cartesian products. In particular at $k=0$ a stage is simply the single reference cube, needs no likelihood estimate, and uses one of eight parities. The multiple-stage repair argument immediately proves (2) in this case. Then §2 gives the trace bound.

Suppose $k>0$. For one stage let $\rho$ denote the joint law of the blocks and $\sigma$ the corresponding restriction of independent $H^4$ cubes. Split one enlarged axis at a time by [the independent-interval estimate (1)](WILSON_INDEPENDENT_CUBE_COMPARISON.md#1-cutting-more-than-one-interval-at-once), acting simultaneously across all copies from preceding splits. Every occupied interval has length $H/2$ and every intervening gap is at least $H/2$. When reading this axis as time, the three transverse periods consist of the original time $H$, some already reset periods $H$ and the remaining unsplit spatial periods. **At most $k-1$ transverse periods now differ from $H$.** Thus the induction hypothesis, by clock monotonicity, bounds the log of every numerator trace by $C_{r,\delta} V_{\rm rem}^{1+\delta}$, where $V_{\rm rem}$ is the product of the remaining transverse ratios. The total number of copies after the split is at most $V(L)/V_{\rm rem}$ by the center separations. The denominators are at least one. For any joint $0\le F\le1$ this gives
$$
    \rho F\le \exp(C_{r,\delta} V(L)^{1+\delta})
                                  (\sigma F)^{2^{-k}} .            \tag{3}
$$
If fewer than $k$ axes need to be split, decrease the exponent to the stated one. The constant absorbs the at most three applications. Using the induction hypothesis with the current axis still among the spectators would be circular.

For clarity, lift the pair on each stage with the [collar construction](WILSON_COLLAR_DECORATION.md#2-lifting-and-returning) at a likelihood cutoff $b=C'(m'+V(L)^{1+\delta})$, where $m'$ is the current log bound. The upper tail follows from (3) on the event of likelihood above $e^b$ and the lower tail costs $e^{-b}$. Include the unchanged passive variable along with the exterior uniform, against their product reference. Under the upper measure the field has the true law and the passive variable is independent. The lifting, the two tail bounds and return therefore hold with this extra factor. One may give the other branch an independent unused variable of the same law. Apply [product repair](WILSON_SIMULTANEOUS_CUBE_REPAIR.md) on at most $V(L)$ cubes with
$$
       X=X_0+m'+b+j(1+r)^4 .
$$
Use the same collar margins and erosion accounting as in the cited covering proof. The new marginal log bound is at most
$C_{r,\eta,\delta}(m'+V(L)^{1+\delta})^{1+\eta}$, with total conditional discard below $1/2$ before normalization at each stage. Neither the passive variable nor any field outside the physical time band is changed. There are at most $N_0=32768$ stages. For any desired $\epsilon>0$ first choose $\delta,\eta>0$ so that
$$
                 (1+\delta)(1+\eta)^{N_0}\le1+\epsilon .
$$
This proves (2), then §2 gives the trace estimate at the new $k$. All constants are finite under the stated uniform product assumptions.

## 4. Removing the extra power of volume

Take $\delta=1/6$ in the resulting three-period trace bound. Double the side of an $H^4$ cube dyadically, changing the axes separately. At the $j$th doubling each axis being changed has old length $d=2^j H$. If the other three sides are $L$, the decrease in log partition **per site** on doubling that axis is
$$
     \frac{\log Z_L(d)-\tfrac12\log Z_L(2d)}{d\prod_i L_i}
                  \le C_r H^{-4}\,2^{-j/2}.
$$
The Perron contribution cancels exactly, the thermal trace decreases with clock, and $V(L)\le 2^{3(j+1)}$. The power $3(1+1/6)-4=-1/2$ gives a summable bound without exchanging cutoff and volume limits. Summing over the four axes and all $j$ proves $\log\mathcal Z(H^4)-H^4 f_\infty\le C_r$. Here existence of the infinite-volume density at fixed cutoff follows from monotonicity of the log partition per site in each period and bounded local action.

By that same monotonicity the density excess on all rectangles with sides at least $H$ is at most $C_r/H^4$. This proves the second assertion of (1). The log thermal trace at clock $H$ is at most the excess log partition at that clock, since the Perron log per transverse site is the limit of the log partition per site as the clock tends to infinity and is at least $f_\infty$. Shorten any longer clock to $H$ to prove the first assertion.

In particular the [tilted midpoint bound](WILSON_TILTED_MIDPOINT_GAP.md) can use only the fixed cube inputs for all spatial periods at least $H$. The constant in (1) need not be small. The argument supplies neither a pressure tending to zero with physical size nor a uniform positive gap over arbitrarily large spatial volumes.

