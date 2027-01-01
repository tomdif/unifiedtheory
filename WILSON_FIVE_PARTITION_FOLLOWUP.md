# Comparing Wilson wall data at three time lengths

31 December 2026, New York · Analytic proof for review · [Five partitions, §6](WILSON_THREE_TRANSFER_REVIEW.md#6-a-shorter-ring-test-requiring-only-polynomial-accuracy) · [Sparse reconstruction, §4](WILSON_ALIGNMENT_TRACE.md#4-using-just-the-wall-links-at-any-positive-coefficient)

## 1. Result

Keep the ordinary periodic four-dimensional defining $SU(2)$ Wilson law, the spatial side $P$, mesh $1/D$ and the actual coefficient of the $P$ cube. Take $0<t<P$ with $tD$ even, for instance $t$ an even physical integer. Compare the **joint records at two opposite cuts** in rings of time lengths
$$
                         t,\qquad t+2,\qquad 2P .
$$
The records can be all spatial links on each cut. They can also be the sparse wall records of §4, with the same geometry and coordinates relative to each cut at all three lengths. For the joint record laws $B_s$ define
$$
 \operatorname{Aff}(u,v)=\int\sqrt{dB_u\,dB_v},\qquad
 h=1-\operatorname{Aff}(t,t+2),\qquad f=\operatorname{Aff}(t,2P).
$$
The small quantity $h$ is the squared Hellinger distance in the convention with maximum one. The long comparison need only supply overlap.

**Sufficient test.** Use the transfer gluing, short slab Schatten bound and fixed reading limits in [the preceding note, §§2 and 6](WILSON_THREE_TRANSFER_REVIEW.md). On common cofinal witnesses with $t\to\infty$, $P-t\to\infty$, it suffices for the three-reading inequality at $q=e^{-m}$ that
$$
                         \boxed{h/f^2\le e^{-mt+o(t)}}.               \tag{1}
$$
For sparse records, require $f$ bounded below by some positive number depending only on $P$ on these witnesses, before taking the inner mesh limit. Equivalently one may use the finite error version in §4. No rate of decay in $P$ is prescribed for that lower bound. For instance $t\sim\alpha\log P$, $f\ge P^{-\kappa+o(1)}$, $h\le P^{-\gamma+o(1)}$ suffice for $m=(\gamma-2\kappa)/\alpha$ if $\gamma>2\kappa$.

Section 2 bounds the original normalized difference $J$. Section 3 avoids the cost of controlling its linear drift. This matters for many almost stationary states. **Neither record estimate in (1) is proved along the refining Wilson trajectory.** The wall argument controls the loss from withholding the interior links.

## 2. Upper bound on the original difference

First use full cuts. Write $\mathcal Z(s)$ for the ordinary partition with the indicated time length, with normalization per site, and $K_s$ for the corresponding unnormalized transfer over $sD$ ticks. For the complete cut Haar measure the opposite density is $K_{s/2}(x,y)^2/\mathcal Z(s)$. The kernels are nonnegative in field coordinates. Gluing their square roots gives exactly
$$
      \operatorname{Aff}(u,v)=
             \frac{\mathcal Z((u+v)/2)}
                  {\sqrt{\mathcal Z(u)\mathcal Z(v)}}.              \tag{2}
$$
These formulas need only integral tick counts for both half rings. They do not need $PD$ even.

Use
$$
 A=(\mathcal Z(2P)/\mathcal Z(P))^{1/P},\qquad
 Y(s)=\mathcal Z(s)A^{-s},\qquad R=Y(t)/Y(P).
$$
Thus $Y(2P)=Y(P)$. Log convexity of positive transfer traces makes $Y$ nonincreasing up to $P$. For $t\le P$ it gives
$$
                       1\le R\le f^{-2}.                             \tag{3}
$$
Indeed $u=(t+2P)/2$ lies in $[P,2P]$ and $Y(u)\le Y(P)$, so (2) gives $f^2\le 1/R$. The scalar $A$ need not equal the Perron eigenvalue. If $x_i$ are the positive one-unit eigenvalues divided by $A$, then $Y(s)=\sum_i x_i^s$ and **some $x_i$ may exceed one**.

Suppose $t+2\le P$. Let $\nu_i=x_i^t/Y(t)$, $p_i=x_i^P/Y(P)$, $a=\sqrt{Y(t+2)/Y(t)}\le1$. Then
$$
 \mathbb E_\nu(x/a-1)^2=2h,\qquad
 J=\frac{Y(t)-2Y(t+1)+Y(t+2)}{Y(P)}
       = R\big[(1-a)^2+2ah\big].                                    \tag{4}
$$
The second term alone would miss a possible change of scale. Set $u=\log(2R)/(P-t)$. The event $B=\{x\ge e^{-u}\}$ has $\nu(B)\ge 1/(4R)$. Indeed the contributions to $\mathbb E_\nu x^{P-t}=1/R$ outside and inside $B$ are at most $1/(2R)$ and
$$
 \left(\mathbb E_\nu x^{2P-t}\right)^{(P-t)/(2P-t)}
     \nu(B)^{P/(2P-t)}
     =R^{-(P-t)/(2P-t)}\nu(B)^{P/(2P-t)}
$$
respectively. Thus $(e^{-u}-a)_+^2\le 8Rh$ by (4). It follows that
$$
 \boxed{\displaystyle
 J\le 2R\left(\frac{\log(2R)}{P-t}\right)^2+18R^2 h .}               \tag{5}
$$
One can substitute $f^{-2}$ for $R$ throughout this upper bound.

## 3. Adjusting the short difference removes the drift cost

Use the five original partitions, but choose the scalar for the short difference from its own two outer values. This gives
$$
 J_*=\frac1{Y(P)}\sum_i x_i^t(1-x_i/a)^2
          =2Rh\le 2h/f^2 .                                          \tag{6}
$$
It is essential to prove that this altered test still bounds transitions. Direct substitution of the new scalar for $A$ in the earlier proof would lose the long normalization.

Set $y_i=x_i/a$. Ratios $y_i/y_j=x_i/x_j=e^{-\Delta_{ij}}$ still encode physical energy differences. Fix $0<b_0<b_1<m$ and $\delta,\eta>0$ with $\delta<b_0/2$ and $b_1+2\delta+\eta<m$. Discard sources with $|\log y_j|>\delta$. Their probability is at most
$$
 \left(\frac{J_*}{(1-e^{-\delta})^2}\right)^{P/(2P-t)} .
$$
Indeed the short weight $\sum_{\rm bad}x_j^t/Y(P)$ is bounded by the fraction inside parentheses. Interpolate this weight to time $P$ with the total weight one at $2P$ by Hölder. The exponent is at least $1/2$. Also discard sources with $x_j^{P-t}>e^{\eta t}$. Since $\mathbb E_p x_j^P=1$, their probability is at most $\exp[-\eta t P/(P-t)]\le e^{-\eta t}$. Both deletions have negligible mark weight under (1), by the preceding note's source estimate.

For the retained sources we now have
$$
                 p_j\le a^t e^{(\eta+\delta)t}/Y(P).
$$
Every transition in $b_0\le\Delta_{ij}\le b_1$ lands in
$I=\{i:b_0/2\le-\log y_i\le b_1+\delta\}$. By (6),
$$
 \frac{|I|}{Y(P)}\le
       \frac{a^{-t} e^{(b_1+\delta)t}J_*}{(1-e^{-b_0/2})^2}.
$$
The factors $a^t,a^{-t}$ cancel exactly, regardless of the size of $a$.

In detail, use the marked slab $F$ of fixed physical width $W$ in Perron units. Write $F'=z(P)^{-W/P}F$ with $z(P)$ the Perron-normalized trace, $\sigma=1-2W/P$, and $\|F'\|_{P/W}\le B_F$. The zero-delay weight of a transition is $p_j^\sigma |F'_{ij}|^2$, since the normalization of $p_j$ cancels any scalar choice for the transfer. Schatten Hölder bounds the discarded contribution on source set $S$ by $B_F^2p(S)^\sigma$, and the retained band by
$$
 B_F^2\left(|I|\sup_{\rm retained} p_j\right)^\sigma
 \le B_F^2
 \left(\frac{e^{(b_1+2\delta+\eta)t}J_*}{(1-e^{-b_0/2})^2}\right)^\sigma
       =o(1).
$$
The first inequality uses $\|P_I F'\|_2^2\le |I|^\sigma B_F^2$. The signed comparison outside this band costs at most $\max(b_0,m-b_1)B_F^2$ at each fixed nonnegative delay. Send $b_0\downarrow0$ and $b_1\uparrow m$ after the ordered limits. This proves (1). The same argument for (6) also works when $t<P<t+2$ because §3 does not require $a\le1$.

**Exact midpoint variant.** For (1) one can replace the $2P$ ring by $v=2P-t$. In this case define $A=(\mathcal Z(v)/\mathcal Z(P))^{1/(P-t)}$ so that $Y(v)=Y(P)$. Now $f^2=Y(P)/Y(t)=1/R$ exactly by (2). In §3 the interpolation exponent becomes $1/2$ and $\mathbb E_p x^{P-t}=1$ gives the second deletion cost $e^{-\eta t}$. The remaining proof is unchanged, as is the common channel below. In particular the sufficient test $2Rh\le e^{-mt+o(t)}$ can now be expressed without fractional powers of raw partitions other than a square root,
$$
  2\frac{\mathcal Z(t)\mathcal Z(2P-t)}{\mathcal Z(P)^2}
    \left(1-\frac{\mathcal Z(t+1)}{\sqrt{\mathcal Z(t)\mathcal Z(t+2)}}\right)
       \le e^{-mt+o(t)} .
$$
Section 2's bound on the *original* $J$ uses $2P$ throughout.

## 4. A single Wilson reconstruction across the three rings

Use the [sparse strip comparison, §4](WILSON_ALIGNMENT_TRACE.md#4-using-just-the-wall-links-at-any-positive-coefficient), with spatial tick side $L=PD$, $r=\log\log L$, box width of order $\lfloor r^{1/10}\rfloor$ and strip depth $\lceil\log L\exp(r^{9/10})\rceil$. Place one strip on either side of each cut, with a blank tick before the strip. Keep the tangential spatial wall links and the temporal links on wall vertices. Use identical deterministic grids in the three experiments. At fixed $P,t$ all strips fit at late meshes. We use the joint local action tail bound and uniform product minorant on cheap crossings from the cited comparison.

Recovering each cut with a conditional kernel fitted separately to its ring would **not** justify the Hellinger comparison. Instead first mix the three experiments equally and retain the clock label as part of the exterior. For each one of the two centers take the conditional law of the central cut given only that center's record **in this mixture**, without the label.

To justify the common channel, draw two independent copies from the mixture conditional on the same single-center record. They may have different circumferences. The cost tail for a strip in either copy averaged over the record is still bounded by the worst of the three ordinary tails. Indeed each replica separately has the mixed marginal. At the integrated crossings use the independent product-minorant flags of the sparse strip comparison. With box width $R_0$ and depth $H$, the probability that some box in either strip lacks a simultaneous flag is at most
$$
 CL^3\left[e^{-cHR_0^3}
           +\exp\{-cH\exp(-C R_0^8)\}\right].
$$
This bound uses the cost restriction only to count simultaneously cheap feasible crossings. The expression is smaller than every power of $L^{-1}$. On success swap the interiors as far as the first simultaneous flag in each box on both sides. Interior factors agree because the coefficient, local coordinates, strips and wall variables agree, and the flagged crossings split into products. Exterior factors, the two normalization constants, mixture probabilities and both clock labels stay in place. Thus the involution and its variation bound apply to the conditional copies on different circumferences as well. The success event does not impose a cost cutoff. This exchanges the central cuts while leaving the entire relevant exterior, including the other record and central cut, fixed.

Use the two single-center kernels successively. Contraction of variation and then conditioning on each of the three labels give a **common** product channel $K$ satisfying
$$
              \operatorname{TV}(B_s^{\rm wall}K,B_s^{\rm full})
                     \le \varepsilon_L=O_N(L^{-N})
$$
for every $N$, with $s=t,t+2,2P$. Conditioning costs at most a factor of three. Contraction of Hellinger distance and Cauchy–Schwarz on the square roots now imply
$$
 f_{\rm full}\ge f_{\rm wall}-2\sqrt{2\varepsilon_L},\qquad
 h_{\rm full}\le h_{\rm wall}+2\sqrt{2\varepsilon_L}.
$$
These are the finite error substitutions in (5) and (6), requiring a positive lower bound after subtraction. The superpolynomial mesh error disappears in the specified order at each fixed $P$ when the wall overlap has a mesh-independent positive lower bound there. This comparison does not assert that the wall law itself changes little with the clock.

## 5. Two controls on the improvement and its limit

**The adjusted difference can succeed when $J$ diverges.** Let $\Pi$ be uniform averaging on $N=\lceil e^{\sqrt P/2}\rceil$ states and take the strictly positive symmetric stochastic matrix
$$
                   Q=\Pi+e^{-1/\sqrt P}(I-\Pi).
$$
Use $t\sim\alpha\log P$. Then $z(P)=1+O(e^{-\sqrt P/2})$, and the fitted $\log A=O(e^{-\sqrt P/2}/P)$ in Perron units. Thus $R\sim N$ and $J\sim N/P$. For the short law the two eigenvalues have weights proportional to $1,(N-1)e^{-t/\sqrt P}$. The identity
$$
 h=1-\frac{\mathbb E_\nu x}{\sqrt{\mathbb E_\nu x^2}}
   =\frac{\operatorname{Var}_\nu x}
      {\sqrt{\mathbb E_\nu x^2}(\sqrt{\mathbb E_\nu x^2}+\mathbb E_\nu x)}
$$
gives $h\sim1/(2NP)$, while $f^2\sim1/N$ by (2). Hence $J_*\sim 1/P$ and (1) holds at $m=1/\alpha$. All energy differences here vanish in the limit.

**Small short-clock change by itself fails.** Instead take fixed $0<b<B$ and even $N\sim e^{BP/2}$. Let $U$ average within each of two equal blocks, and take
$$
          Q=\Pi+e^{-b}(U-\Pi)+e^{-B}(I-U).
$$
All entries are positive by expanding the three terms in $I,U,\Pi$. The spectrum gives $z(s)=1+e^{-bs}+(N-2)e^{-Bs}$. At $t\sim\alpha\log P$ the short law is dominated by the last group. The variance formula now gives $h\sim(e^B-1)^2/(2N e^{-Bt})$, exponentially small in $P$. But $f^2\sim1/(N e^{-Bt})$, so the ratio does not vanish. The instantaneous diagonal word taking opposite signs on the two blocks interchanges the uniform and block-sign states and preserves the other subspace. Its fixed readings tend to $e^{-bn}$ because the latter subspace has negligible thermal mass at $P$. Thus no conclusion at $m>b$ can follow from the small $h$ alone, even with bounded insertions. Both examples are transfer controls without a Wilson spatial action.
