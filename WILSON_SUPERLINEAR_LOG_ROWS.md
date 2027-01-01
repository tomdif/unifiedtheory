# Signed link rows and individual primitives through side $b^{51/100}$

29 December 2026 · Proof for review · [Curvature](WILSON_LARGE_FRAME_TRANSFER.md) · [Cross products](WILSON_LONG_QUADRATIC_TESTS.md)

## 1. Link tests

Under [the large-frame assumptions (1)](WILSON_INNER_FORCE_IN_LARGE_CHART.md#1-scales), $g=B^{-1}$, $s=\lfloor B^{99/100}\rfloor$, $13s\le L\le C B^{51/50}$ and $m=B^{1/20}$. For any deterministic test $|w_l|\le C r^{-4}$ on links in a box of radius $C r$ in the large open chart, including its walls, we claim
$$
            \boxed{\displaystyle
              \left\|\sum_l w_l a_l\right\|_p\le C_p/r,
                                       \qquad 1\le r\le C L.}       \tag{1}
$$
Indeed in this section $a=T da$ and
$$
              da=F+g Q_{\rm loc}+g^2 C_{\rm loc}+O_p(g^3),
$$
where the quadratic is a local sum of cross products at bounded offsets and the cubic has bounded local coefficients. These are Taylor coefficients of fixed face words in the scaled logs. The absolute kernel of $wT$ is at most $C(r+|i-z|)^{-3}$ about the test center $z$. Thus each of the inner box and the dyadic annuli at scale $t\ge r$ can be tested as $C t$ times a test at $t$.

For $F$ the resulting contribution is bounded by $C_p/r$ by [the uniform curvature bound (3)](WILSON_LARGE_FRAME_TRANSFER.md#2-the-full-test). For the quadratic, after multiplication by $r$ the cost per annulus is at most $C_p g t^2$ times its test bound, since $r\le C t$. For $t<B^{4/5}$ use [the rough estimate (2)](WILSON_INNER_FORCE_IN_LARGE_CHART.md#1-scales) with bound $C_p m/t$, hence cost $O(B^{-3/20})$. For larger $t$ use [the improved cross-product estimate (1)](WILSON_LONG_QUADRATIC_TESTS.md#1-result). Its cost is at most
$$
                    C_p g L^2 B^{-107/100}=O(B^{-3/100}).
$$
For the cubic at the earlier radii even the absolute bound gives cost $C_p g^2 t^2=O(B^{-2/5})$ after including $r$. At the larger radii [the cubic test (5)](WILSON_LONG_LOG_VELOCITY.md#3-cubics-with-deterministic-offsets) gives bound $O_{p,\ell}(B^{-91/100}+m/\min(t,s))=O_{p,\ell}(B^{-3/4})$ by partitioning at $s$ when needed. Thus the cost is $O_{p,\ell}(B^{1/25-3/4})$. The last error costs $O_p(g^3 L^2)$. All these power savings absorb the fixed logarithmic factors and the number of annuli. This proves (1).

## 2. Reusing the improved scale in the chart

The canonical primitive $T^*a$ has individual entries $O_{p,\ell}(1)$ by (1) applied on dyadic shells of $K_3$. In particular **both** scaled sup norms $\|a\|_\infty,\|T^*a\|_\infty$ are at most $B^\eta$ outside negligible events for any fixed $\eta>0$, by polynomial cardinality and the individual moments of arbitrarily high fixed order. The earlier larger slack in the sup bounds is no longer required on this size range. This consequence also supplies smaller chart cutoffs in (5) of the large-frame calculation.

One can now repeat the [deterministic joining](WILSON_COARSE_FRAMES.md#4-consequence) with
$$
        s'=\lfloor B^{51/50}\rfloor,\qquad 13s'\le L'\le C B^{38/25-\xi},
              \qquad 0<\xi<1/4 .
$$
Take the same period margins with $L'$ in place of $L$. Each local cube of $12s'+1$ vertices per side admits the just-derived bound by the fixed multiplicative slack in the original $L$. Choose $\eta=\xi/10$. Outside negligible events simultaneously on this cover we may take $t=g B^\eta$ in the joining lemma. Then $M'=1+\lceil(L'-1)/s'\rceil\le C B^{1/2-\xi}$ gives
$$
         (M')^2\log^3(2B)t=o(B^{-\xi}),\qquad
                  B^\eta\log^2(2B) M'/s'=o(1).
$$
Consequently the joined section, its uniqueness upon rooting and the bounds of [the chart assembly theorem](WILSON_CHART_ASSEMBLY.md#1-size-and-assertion) hold on this new range with the corresponding changes of $s,M,\delta,\epsilon$ to $s',M',\xi,\eta$. In particular the individual scaled logs still have bounded moments and [the inverse derivative estimates](WILSON_LARGE_FRAME_DERIVATIVE.md#2-inverse-kernels) still hold. Thus charts reach every fixed power below $b^{19/25}$. This reuse of the local estimates supplies **charts only** at the larger size. We have not used a new estimate for curvature on boxes of size $L'$ in making this deduction.

The bounds on averaged curvature and averaged potential established through $b^{51/100}$ do not evaluate conditional moments of the Wilson energy at that same distance. A corrected force with a sufficiently small nonterminal residual still requires a separate calculation.

