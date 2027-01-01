# Testing one translated cut chosen by a positive trace

29 December 2026 · Conditional Wilson theorem for review · [Doubled sector](WILSON_SHIFTED_FOLD_SECTOR.md) · [Moment estimate](WILSON_ANCHORED_MOMENTS.md) · [Earlier single value](WILSON_SINGLE_KLEIN_CLOSING.md) · [Dense family of shifts](WILSON_SCREW_SPECTRAL_TEST.md)

## 1. One choice, with room for additional levels

Use the common isotropic rectangular Wilson extraction at every fixed positive ratio as in [the invariant tests](WILSON_INVARIANT_TUBES.md#1-statement), including compatible refinements, ordinary pressure comparisons and actual integer momentum labels. All energies and lengths are scaled by one chosen physical width as there. Write $Y$ for the ordinary log thermal trace in Perron units. On spatial periods $(1,1,s)$ let $G_0$ denote the neutral zero-momentum gap, vacuum removed once, and $G_I$ its restriction to the three site-reflection and transverse-exchange invariants.

Take fixed $d,m\ge0$, $Q$ sufficiently large, $1\le k\le Q^m$ integral, $n=2k+3$, and put
$$
 \begin{gathered}
   P=1+Y(1/8;1,1,1)\le c_*Q^4/(1+\log Q)^5,\quad \delta=Q^{-d},\\
   L=2^{\lceil\log_2(Q^{d+5}k^5)\rceil},\quad
   B=(2k+1)L,\quad M=QB,\quad T=\lceil k^3 M/\delta\rceil .
 \end{gathered}
$$
Use sufficiently small absolute $c_*$. Require the ordinary tests
$$
    G_0(B)\ge100\delta,\qquad
    G_I(s)\ge Q\quad\text{on the invariant grid through }11B.      \tag{1}
$$
The grid parameter can be a sufficiently small fixed constant, for example $\beta\le10^{-8}$.

Use the reflected trace $K(t,s;a)$ of [the doubled sector calculation](WILSON_SHIFTED_FOLD_SECTOR.md). It is closed by site reflection of the long spatial direction and a transverse translation $a$ with electric neutrality projected. The common bulk and planar subtractions are those of §2, without normalization by the Perron state. On a fine mesh choose a shift with
$$
                            K(3T,L;a)\ge1/2.                      \tag{2}
$$
**Such a shift always exists under the ordinary assumptions.** In particular a maximizer works. No lower bound at the identity is needed.

On the doubled spatial cut of length $2nT$ and transverse seam displacement $2a$, use the **ordinary** Wilson transfer and absolute log exponents per scaled time after the same volume subtractions. In the neutral, zero-momentum, simultaneous-inversion-even space require
$$
         \#\{\eta>-k^3 Q\}\le k\quad\text{counting multiplicity}.   \tag{3}
$$
It suffices that one choice meeting (2) also meet (3) at each sufficiently fine regulator. It may depend on the mesh. The theorem also works subsequentially if every subsequence admits such a further subsequence. An upper mesh limit strictly below $-k^3 Q$ for the $(k+1)$-st absolute exponent suffices. The top state, if above threshold, uses one of the $k$ places. For $k=1$ a gap above $2Q$ in the stated sector measured from the shifted vacuum suffices by the ordinary upper estimate below.

Then the neutral spectrum has a uniform positive physical gap on all sufficiently large even spatial cubes of sufficiently fine meshes of this extraction. The additional local and reconstruction hypotheses for the continuum problem remain as in [the neutral conclusion](WILSON_NEUTRAL_TUBES.md#5-neutral-trace-large-cubes-and-local-observables). The ordinary tests (1) and the selected spectral count (3) are **unproved** for a physical Wilson trajectory. Selecting a maximizing translation may involve evaluating many scalar traces. Only one shifted spectrum needs testing. Allowing $k$ to grow increases both the lengths and the required energy window.

## 2. Bounds from the ordinary reading

Use the [square comparison](WILSON_SQUARE_GAP.md#2-the-logarithmic-cost-on-a-long-rectangle)
$$
 h(s)=s[p_3(1,1,s)-p_2(1,1)],\qquad
 D(s,t)=t h(s)+Y(t;1,1,s)=F(1,1,s,t)-st p_2(1,1).
$$
Here $F$ is the log with the ordinary infinite-volume bulk removed. We have $0\le s h(s)\le P/4$ nonincreasing for $s\ge1/8$, and $D(s,s)\le2P+(P/2)\log s$ for $s\ge1$. Use the actual mesh subtractions before taking limits. Work with
$$
              s_i=(i+1)L\quad(0\le i\le2k),\qquad
              H=10P(1+\log(nT))/B,\qquad
              A=1+nT P/L+4P(1+\log B)+BH .
$$
Here $A=o(M/k)$ as $Q$ grows, uniformly in the stated range. Indeed $nT P/L$ divided by $M/k$ is $O(P/Q^5)$, and the logarithmic terms are smaller. For $L/2\le s\le B$ and $T/2\le t\le nT$, we have $t\ge s$ for large $Q$. Thus $D(s,t)\le tP/(4s)+D(s,s)< A$ with slack. Estimates on meshes need only the finite set of clocks and lengths used below. The mesh limit precedes growth of $Q$.

By [ordered comparison](WILSON_INVARIANT_TUBES.md#4-choosing-the-samples) using left reference $L/2$ and right length $B$, the gap $G_0(s_i)$ is at least
$$
          \frac{100\delta}{4k+1}-h(L/2)\ge19\delta/k .
$$
The [modulus bound](WILSON_FOLDED_MOMENTA.md#3-low-states-cannot-cancel-at-a-fixed-momentum) leaves at most one level per neutral momentum below $\delta/k$. In the time reading of $K$ only zero longitudinal momentum survives below that threshold, by the integer lift which excludes the order-two alias. Each transverse Fourier coefficient of the low part is therefore zero or a single signed exponential. The zero coefficient retains exactly the ordinary vacuum.

At the times $jT$, $j=1,3,n$, the absolute omitted weight is at most
$$
 \exp\{D(s_i,jT/2)+jT h(s_i)/2-jT\delta/(2k)+o_{\rm mesh}(1)\}
                  \le \exp\{2A-j k^2 M/2\} .                     \tag{4}
$$
Use strict cutoffs and sufficiently fine meshes, or subsequences with limiting labels. At $s_0$ the mean of $K(3T,L;\cdot)$ is consequently at least $1-o(1)$, proving availability of (2).

## 3. Normalization and the shifted rank estimate

Set $q=\exp(-M/10^6)$ and
$$
                   f_i(\alpha)=e^{-A-s_iH}K(T,s_i;\alpha).
$$
For every $\alpha$ the folded reading gives $f_i(\alpha)=\int z^i\,d\mu_\alpha(z)$, with $z=\exp[L(\xi-H)]$ for the contributing slope $\xi$ per unit of $s$. All contributing slopes at time $t=T$ or $nT$ are at most $D_{\rm mesh}(t,t)/t<H$. Indeed the ordinary transfer on the doubled spatial cut at clock $2t$ is itself bounded by the rectangular partition with lengths $2t,2t$, by dropping the seam translation in the exchanged reading. This bounds its top absolute exponent by $D_{\rm mesh}(2t,2t)/(2t)$, and hence the folded slope by half of that. Alternatively for the contributing slopes compare $K(t,s;\alpha)$ to the ordinary trace for arbitrarily long even $s$ at that fixed mesh, bounding the ordinary top by $D_{\rm mesh}(t,t)/t$. No lower bound on a shifted vacuum is involved.

Using the folded sum at spatial length $L/2$ gives
$$
      \int z^{-1/2}d\mu_\alpha=e^{-A-LH/2}K(T,L/2;\alpha)\le1 .
$$
Zero transfer eigenvalues have no weight here. This proves the lower-tail condition in [the moment estimate](WILSON_ANCHORED_MOMENTS.md). Symmetrize the measures at $\alpha,-\alpha$ if necessary, since the trace itself is even by transverse inversion.

At odd powers $j=3,n$, (4) and the sign of the unique retained Fourier term give
$$
 \left|f_i^{*j}(a)-e^{-jA-js_i H}K(jT,s_i;a)\right|
                             \le e^{-k^2M/3}.                      \tag{5}
$$
For example telescope the powers in Fourier space, using the absolute sum of one discarded tail and bounding the $j-1$ other factors by $e^A$ before normalization. The restoration at time $jT$ uses (4) again. All errors are uniform in the finite translation group. In particular $f_0^{*3}(a)\ge q$ by (2), and $\bar f_i\ge q$ by the ordinary vacuum estimate at all the $s_i$.

In (5) at $j=n$, take the [second reading](WILSON_SHIFTED_FOLD_SECTOR.md) on the chosen cut. The $k$ allowed exponents give at most $k$ terms $c_\ell x_\ell^i$ with $c_\ell\ge0$ and $0\le x_\ell=\exp[L(\eta_\ell/2-nH)]\le1$. The remaining nonnegative terms have folded slopes at most $-k^3 Q/2$ before normalization. Propagate from $L/2$ to $s_i\ge L$ to bound their normalized sum by
$$
      \exp(A-k^3 QL/4)\le \exp(-k^2M/16).
$$
Indeed $k/(4(2k+1))\ge1/12$. Together with (5) this is smaller than $q^{1200k^2}$. There is no projection on approximate momenta on the skew geometry. The endpoint lies in the exact symmetry space at each finite mesh.

## 4. Removing the unknown slopes

The [finite lemma](WILSON_ANCHORED_MOMENTS.md#1-statement) gives $\bar f_0\bar f_2-\bar f_1^2\le q^6$. Since $\bar f_1\ge q$, the second difference of the logs of the three means is at most $q^4$ using $\log(1+x)\le x$. By (4) the log means converge, up to errors smaller than $q^5$, to $-A-s_i H+T h(s_i)$. The affine normalization cancels, so
$$
            T h(3L)\le T[h(L)+h(3L)-2h(2L)]\le 2 q^4 .
$$
The first inequality uses $L h(L)\ge2L h(2L)$. Since $B\ge3L$, $T\ge B$, this implies
$$
                     B h(B)\le e^{-10^{-6}QB}.                     \tag{6}
$$
This choice of lengths allows the folded exponents to have either sign even at the top.

Apply the [root-potential and vacuum return](WILSON_ODD_FOLD_TUBES.md#4-returning-to-finite-aspect) with the indicated small grid parameter. The bound (6) supplies the long tail needed there, giving $p_3(1,1,1/2)\le e^{-cQ}$. Return $G_0(B)$ to the unit cube with left reference $1/2$ to obtain $G_0(1)\ge\delta/B$ for large $Q$. All lengths grow at most polynomially in $Q$, so [dyadic momentum return](WILSON_DYADIC_MOMENTUM.md#8-removing-the-short-length-growth-assumption-for-the-gap-criterion) gives the stated neutral conclusion.

The contrapositive is useful. If the ordinary inputs hold but (6) fails on a limiting table, then along that table on sufficiently fine meshes **each** shift meeting (2) has at least $k+1$ exponents above $-k^3Q$ in the specified sector. Otherwise take a subsequence of successful shifts and repeat the proof. The simultaneous trace lower value is automatic, the rank bound is the outstanding test. Neither statement concerns the coefficient of an observable in a reconstructed continuum theory.

[Finite diagnostics](scripts/wilson_selected_screw_checks.py) · [Data](data/wilson_selected_screw_checks.json) · [Scalar checks](UnifiedTheory/Audit/WilsonSelectedScrewBounds.lean)

