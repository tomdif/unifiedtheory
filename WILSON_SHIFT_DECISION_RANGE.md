# The time range of the translation test on a refining Wilson ring

28 December 2026 · Conditional proof for review · [Binary comparison](WILSON_THERMAL_SHIFT_OVERLAP.md) · [Bridge calculation with correction](WILSON_BRIDGE_GRADIENT.md) · [Physical application](WILSON_FOUR_SHIFT_BARRIER.md)

## 1. Two cuts near opposite times

With the positive kernel notation of the first link, let $16\mid s$, $m=s/2$, $M\ge1$, $B\ge M$ and assume
$$
 \log\operatorname{Tr}Q^{s/4}\le M,\qquad
 \log\operatorname{Tr}Q^{s/64}\le B .
$$
Only the trace uses fractional powers. At sufficiently fine mesh for the fixed bounds,
$$
       \|\mu_{m-g}-\mu_m\|_{\rm TV}
                        \le64 g\sqrt M/s \qquad(0\le g\le s/4) .     \tag{1}
$$
Indeed the one-step estimate [in the bridge argument (1)](WILSON_BRIDGE_GRADIENT.md#1-a-square-root-in-the-speed-of-a-pair-law) holds throughout $s/4\le l\le m$. Here are the checks for enlarging its interval. Keep the averaging integers $i,j\in[5s/32,3s/16]$. The lengths $a=l-i-1$ and $b=s-l-j$ are now at least $s/16-1$ and $5s/16$, respectively. The lengths $i,j,T=s-i-j-1$ in the **longer-ring** divergence are unchanged. Thus both divergence bounds and the root-distance correction apply without modification. Both observation sites $l,l-1$ stay between the two exposures, which stop at $i+1$ and $s-j-1$. For either exposure the target stays fixed while its martingale increments are summed. The varying lengths $a$ and $b$ and their $s/100$ neighborhoods meet the Hilbert–Schmidt bounds of [§4](WILSON_BRIDGE_GRADIENT.md#4-error-from-the-one-step-change-of-a-conditional-mean). These are all the uses of the original range in the proof. Sum the one-step estimate using TV equal to half the supremum over tests of modulus at most one and increase the mesh threshold to absorb the term depending on $B$.

In particular at $l=m-g$ with
$$
                    0\le g\le s/(2048\sqrt M)                      \tag{2}
$$
we have TV at most $1/32$. If $s/D\to t$ this choice allows a gap of order $t/\sqrt M$ in physical time between the two measured arcs. At $g=0$ the covariance would be a variance, so a positive gap is preferable.

## 2. Entering the translation group

At each fixed physical shape on the Wilson extraction, let $S$ be a translation by **one lattice tick** in any one of the three spatial directions. Under the rectangular and Wilson diagonal transfer hypotheses of [the momentum proof](WILSON_TIGHT_LATTICE_MOMENTA.md#3-a-test-at-any-divisor-of-half-the-width), on the compatible even widths
$$
                            \chi(S)\longrightarrow1.               \tag{3}
$$
For completeness use $X_i=-s\log\lambda_i$ under the thermal probabilities of the Perron-normalized transfer. The mass with $X_i>K$ is at most $e^{M-3K/4}$. On the remaining list the physical energies are bounded at fixed geometry. It suffices that each principal momentum index divided by the corresponding width tends uniformly to zero. This follows from (4) of the cited proof with stride one, or the full [bounded-index theorem](WILSON_TIGHT_LATTICE_MOMENTA.md#1-statement) under its assumptions. Take the mesh limit first and then $K\to\infty$. This argument does not require convergence of a shift of fixed positive physical length.

For a prescribed translation $T_*$ choose a path from identity to $T_*$ using single steps. Only the translations on this path are needed. Write $D_T(l)$ for the covariance of the explicit comparison sign in [§1 of the binary proof](WILSON_THERMAL_SHIFT_OVERLAP.md#1-one-ordered-test-per-translation). Suppose for $g$ as in (2) that
$$
            \max_{T\ {\rm on\ path}} D_T(m-g)\le1/256.              \tag{4}
$$
Then $\chi(T_*)>19/20$ at sufficiently fine mesh by [the crossing argument](WILSON_THERMAL_SHIFT_OVERLAP.md#3-crossing-a-fixed-interval). A lower mesh limit of at most $1/512$ in (4) suffices for $\liminf(-\log\chi(T_*))\le\log(20/19)$, keeping the maximum inside the limit. One can restrict the maximum to $\chi(T)\in[9/10,19/20]$ if these characters are already available. The tests themselves need no character as input.

## 3. Which time scale is justified?

For physical spatial side $P$ and $t\le P$ with $t/64$ beyond the reference, [the wide-box bound](WILSON_BULK_TRACE.md) permits $M=C P^3/t$ on the extraction, with slack, and a finite $B$ at fixed shape. Thus (2) gives physical gaps of order $(t/P)^{3/2}$. At fixed aspect these can be fixed positive constants. As $t/P$ goes to zero this estimate by itself allows only shrinking physical gaps. A bound on the covariance of a sign for large physical separations need not apply at those gaps.

For a sharper version write $X(t/4)$ for the log partition with bulk removed on the ordinary cube of side $t/4$. Monotonicity of the pressure in the three spatial lengths gives
$$
    Y_P(t/4)\le F(t/4,P,P,P)\le(4P/t)^3 X(t/4) .                   \tag{5}
$$
In (5) use mesh limits before choosing $M$ with slack. An improved bound on the smaller cube can thus allow growing gaps in the same binary test. The [four-shift argument](WILSON_FOUR_SHIFT_BARRIER.md) uses exactly this improvement. Neither (1) nor (3) entails (4).
