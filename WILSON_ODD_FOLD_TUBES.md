# An odd number of copies of a reflected Wilson tube

28 December 2026 · Conditional proof for review · [Midpoint recovery](WILSON_FOLDED_CONVOLUTION.md) · [Spread tests](WILSON_TRANSVERSE_SPREAD.md) · [Zero-momentum comparison](WILSON_FOLDED_MOMENTA.md) · [Invariant grid](WILSON_INVARIANT_TUBES.md)

## 1. One translation distribution and zero-momentum gaps

Use the real rectangular Wilson extraction at **all** fixed positive ratios with the compatible meshes, positive transfers, bulk and momentum comparisons of [the invariant test](WILSON_INVARIANT_TUBES.md#1-statement). Use units of a fixed physical width $r$ for lengths, and multiply physical energies by $r$. For spatial sizes $(1,1,s)$, write $G_0(s)$ for the lower limit of the gap in the electric neutral space with all three momenta zero, removing the ordinary Perron level once. Write $G_E(s)$ for the same test restricted to states even under the three site reflections. Write $G_I(s)$ when exchange of the two equal short axes is also imposed. Fix $m\ge0$ and $C\ge1$ independent of $Q$. Set
$$
 \begin{split}
 &P=1+Y(1/8;1,1,1),\qquad Q\ge Q_*,\qquad
 P\le c_*Q^4/(1+\log Q)^5,\\
 &1\le k\le C Q^m,\qquad n=2k+1,\qquad
 B=2^{\lceil(m+3)\log_2 Q\rceil}.
 \end{split}                                                       \tag{1}
$$
Here $k$ is an integer and $Y$ is the log ordinary thermal trace in Perron units. Use sufficiently large $Q_*$ and sufficiently small $c_*$, allowing dependence on $m,C$.

Take the **neutral** time trace closed by reflection of the long spatial coordinate $y$ and translation $\alpha\in\mathbb T^2$ along the two short axes. Write $K(t,s;\alpha)$ after the common bulk and planar subtractions of §2, and write $K_0(t,s)$ for its Haar average. Use the hypotheses

* $G_0(3B/4)\ge Q,\ G_E(2nB)\ge Q$.
* $G_I(s)\ge Q$ on the [invariant grid](WILSON_INVARIANT_TUBES.md#4-choosing-the-samples) with terminal parameter $B$ through $11B$, with the small constant $\beta$ chosen in §4.
* For the probability density $f(\alpha)=K(B,B/2;\alpha)/K_0(B,B/2)$, require
$$
                    \inf_\alpha f^{*k}(\alpha)\ \ge\ e^{-QB/10^5}.
                                                                      \tag{2}
$$
Use every common limit of this one distribution, or the corresponding lower limit on the mesh translation groups. This is an additional dynamical condition at **one** geometry. A polynomial measure test suffices by [the spread estimate](WILSON_TRANSVERSE_SPREAD.md).

**Consequence.** The scaled vacuum pressure above bulk satisfies $p_3(1,1,1/2)\le e^{-cQ}$ and $G_0(1)\ge Q/(3B)$. This suffices for a uniform positive physical gap on all sufficiently large even spatial cubes of sufficiently fine meshes in the extraction, in the electric neutral sector. All directly tested energies have zero momentum. The largest tested aspect is $O(Q^{2m+3})$. The spectral and spread estimates for an actual refining family, the common continuum control and the physical field construction remain open.

## 2. What the odd power preserves

Use
$$
 h(s)=s[p_3(1,1,s)-p_2(1,1)],\qquad
 D(s,t)=F(1,1,s,t)-stp_2(1,1)=t h(s)+Y(t;1,1,s).
$$
Here $F$ is the ordinary log partition with infinite-volume bulk removed. The [square bounds](WILSON_SQUARE_GAP.md#2-the-logarithmic-cost-on-a-long-rectangle) give
$$
 0\le s h(s)\le P/4\quad(s\ge1/8),\qquad
 s h(s)\text{ nonincreasing},\qquad D(s,s)\le2P+(P/2)\log s\quad(s\ge1).
$$
Put $s_-=B/4,\ s_0=B/2,\ s_+=3B/4,\ s_*=B/8$. Uniformly over these four lengths and $B/2\le t\le nB$,
$$
       D(s,t)\le O(nP+P(1+\log B))=o(QB).                          \tag{3}
$$
Indeed $Y(t)$ decreases for fixed spatial shape. For $t\ge s$ use the square at $s$ and for $t<s$ interchange by $D(s,t)=D(t,s)$. By [ordered comparison](WILSON_INVARIANT_TUBES.md#4-choosing-the-samples) with left reference $s_*$ and right test $s_+$,
$$
 G_0(s)\ge Q/5-h(s_*)\ge Q/6
                      \qquad(s=s_-,s_0,s_+).
$$
The comparison uses a common sufficiently large finite translation modulus at the right test, by the integer lift. The projected list at either shorter length contains all actual zero momenta. The same argument is used at the unit cube below.

Use [both readings of the reflected trace](WILSON_FOLDED_MOMENTA.md#2-a-positive-integral-bounding-every-fourier-coefficient). At each $s$ in the last triple, on a common extraction,
$$
 \widehat K_p(t,s)=
     \sum_{i:\,p_\perp=p,\ p_y=0,\ \mathrm{neutral}}
                        \sigma_i e^{t(h(s)-E_i)},\qquad
 \sigma_i\in\{-1,1\},\quad p\in\mathbb Z^2.                         \tag{4}
$$
The site reflection removes all longitudinal momenta other than zero and a possible half-period residue. The latter disappears at bounded energy by the integer lift. Compact trace bounds at an earlier clock give a uniform tail in the absolute sum, and bounded energies have bounded integer lifts at each fixed geometry. Thus (4) gives continuous functions with absolutely summable Fourier coefficients. Equivalently the mesh functions on the translation grids converge uniformly there after extraction, by keeping a bounded energy list then letting the cutoff increase. The same applies to fixed convolution powers since $Q,k$ are fixed before refinement. No bound uniform in $Q$ on the integer labels is needed.

There is at most one state of energy below $Q/60$ in each indicated momentum space by [the absolute-value argument](WILSON_FOLDED_MOMENTA.md#3-low-states-cannot-cancel-at-a-fixed-momentum). Indeed the modulus of a combination in that space is neutral and translation invariant. Two orthogonal low states would force every unit combination to have mean modulus greater than $\sqrt8/3$ under the ground-state Markov transform, impossible by averaging coefficients over the unit sphere in $\mathbb C^2$. At $p=0$ the single term is the vacuum. At clocks $t=B,nB$ the total absolute error from discarding the other states is bounded by
$$
        \exp\{t h(s)/2+D(s,t/2)-tQ/120\}\le e^{-QB/130}
$$
by (3). In particular $|K_0(B,s)-e^{Bh(s)}|\le e^{-QB/130}$.

On this truncated list the $n$-th power of each coefficient at $B$ is exactly the corresponding coefficient at $nB$, since **$n$ is odd**. Restoring the omitted terms gives
$$
 \left|K(B,s;\cdot)^{*n}(0)-K(nB,s;0)\right|\le e^{-QB/150}.         \tag{5}
$$
Indeed at $B$ each retained coefficient has absolute value at most $e^P$, so the total error in the powers is at most $n(e^P+1)^{n-1}e^{-QB/130}$, and $nP+\log n=o(QB)$. This works also with any closing translation in (5). There is no assertion of positivity of the signs in (4).

## 3. One value controls the pressure curvature

The folded reading in $y$ gives a nonnegative sum of exponentials in $s$ for each fixed $\alpha$. The two end measures agree, the two transverse seam choices are repeated and the $y$ bit averages a commuting involution. The doubled spatial geometry can have a translation $2\alpha$ at its seam. Cauchy–Schwarz applies on every grid. Thus for
$$
      a=K(B,s_-;\cdot),\quad b=K(B,s_0;\cdot),\quad c=K(B,s_+;\cdot)
$$
one has $b^2\le ac$ everywhere in the limit. We use **no gap** on that skew geometry.

At $\alpha=0$ and time $nB$ the [untwisted folded reading](WILSON_TWO_LENGTH_FOLD.md#2-two-readings-with-different-restrictions) uses spatial shape $(1,1,2nB)$. After the seam change and the center projection each endpoint is neutral, translation invariant and even under the three reflections. Hence for the three lengths
$$
 K(nB,s;0)=D_* e^{sH}+R_s,\qquad
 H=h(2nB)/2,\quad D_*\ge0,\qquad
 0\le R_s\le e^{D(s_*,nB)-(s-s_*)Q/4}\le e^{-QB/40}.
$$
Indeed $h(2nB)\le P/(8nB)=o(Q)$, so the exponent $(h(2nB)-E)/2$ on the excited part is at most $-Q/4$. The earlier folded sum at $s_*$ is bounded by the time trace without the unitary or projection. This proof allows liminf gaps and further extraction of the bounded endpoint coefficient. There is no lower estimate of $D_*$ here.

Use (5). The three convolution values lie within $e^{-QB/160}$ of a geometric triple with central term $D_* e^{s_0 H}$ and log ratio $v=BH/4=o(QB)$. Also $\bar b\ge1-e^{-QB/130}$ and (2) gives $b^{*k}\ge e^{-QB/50000}$ for large $Q$. Apply [midpoint recovery, (3)](WILSON_FOLDED_CONVOLUTION.md#2-two-different-groups-of-factors). It gives
$$
             0\le\sqrt{\bar a\,\bar c}-\bar b\le e^{-QB/180}.
$$
Use $\bar b\ge1/2$ and $\log(1+x)\le x$ to take logs. Replacing the three log averages by $Bh$ costs at most $2e^{-QB/130}$ each. Consequently
$$
 B h(s_+)\ \le\ B[h(s_-)+h(s_+)-2h(s_0)]\ \le\ e^{-QB/200}.         \tag{6}
$$
The first inequality uses $s h(s)$ nonincreasing and $s_0=2s_-$. In particular $B h(s)\le e^{-QB/200}$ for $s\ge B$.

## 4. Returning to finite aspect

Use [the invariant grid and pressure argument](WILSON_INVARIANT_TUBES.md#4-choosing-the-samples) with $g=\beta Q$, $0<\beta\le1/400$, and its root potential parameters $M=1+16P/g^2,\ \epsilon=\epsilon(M)$. The long bound (6) supplies $H_{\rm sc}(x)=h(s_c+x/g)/g\le e^{-gB/4}$ for $gB\le x\le2gB$ at any candidate crossing $h(s_c)=\epsilon g$, $1/4\le s_c\le B$. The tested grid gives the isolation gap at least $g$ on $[s_c,s_c+10B]$. The [root potential bound](WILSON_ROOT_POTENTIAL.md) would force
$$
   g/8\le C_1\sqrt M(1+\log M)^{5/2}
       \le C_2[(1+\log Q)^{5/2}+\sqrt{c_*}Q/\beta].
$$
For small $c_*$ and large $Q$ this excludes the case $h(1/4)>\epsilon g$. With $s_c=1/4$ the [vacuum tail](WILSON_VACUUM_TAIL.md) and [ordinary comparison](WILSON_SQUARE_GAP.md#3-from-large-aspect-to-a-fixed-aspect) give
$$
       p_3(1,1,1/2)\le(32/9)h(1/2)\le e^{-cQ}.
$$
Here the exponentially small upper bound on $h(1/2)$ itself is used in the next comparison. Return from $s_+$ with left reference $1/2$ to obtain $G_0(1)\ge Q/(2s_+-1)-h(1/2)\ge Q/(3B)$. Now [dyadic momentum, §8](WILSON_DYADIC_MOMENTUM.md#8-removing-the-short-length-growth-assumption-for-the-gap-criterion) applies with $H_{\rm dy}=cQ$, $W=2+P+Q$. As $B$ is polynomial in $Q$, the weak gap exceeds $e^{-H_{\rm dy}/20}$ with slack and $\log W=o(H_{\rm dy})$. This gives the neutral conclusion and the [conditional consequence for local fields](WILSON_NEUTRAL_TUBES.md#5-neutral-trace-large-cubes-and-local-observables).

