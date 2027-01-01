# Curvature tests through $b^{51/100}$ in joined sections

29 December 2026 · Proof for review · [Localized adjoint](WILSON_INNER_FORCE_IN_LARGE_CHART.md) · [Longer-scale question](WILSON_SUPERLINEAR_CURVATURE.md)

## 1. One box of weights

Adopt [the scales (1)](WILSON_INNER_FORCE_IN_LARGE_CHART.md#1-scales). Thus $g=1/B$, $s=\lfloor B^{99/100}\rfloor$, $13s\le L\le C B^{51/50}$, $\theta=B^{-2/5}$, $m=B^{1/20}$ and $\ell=\log(2B)$. In a large working cube $P$ let $P_i$ be either [rotation from the partner proof](WILSON_LONG_PARTNER_DERIVATIVE.md#1-the-two-comparisons). For a test $w$ of radius $s$ around a box with fixed room for the interior stencils in $P$, put $H_i=I-P_i$. Then
$$
            \boxed{\displaystyle
             \sum_i w_i H_i F_i=O_{p,\ell}(B^{-1/10}s^{-2}).}        \tag{1}
$$
A test is a deterministic real row of entries at most $C s^{-4}$ on the indicated box, with one orientation at a time. Larger fixed multiples in the spatial supports of the vertices and cubes do not alter the bound.

Indeed use one output component $Y$ as in the partner proof and insert [the corrected local velocity (3)](WILSON_INNER_FORCE_IN_LARGE_CHART.md#2-local-versions-of-the-adjoints) in the first factor of $\mathbb E Y^{2n}$. The residual costs $C_n\ell^C\theta m s^{-2}$ against $\|Y\|_{2n}^{2n-1}$ by the bound on $H_i$. When the derivative hits $H_i$ use [the tested-face estimate (1)](WILSON_SHORT_SUFFIX_EXPANSION.md#1-estimate-and-a-locality-rule) separately on the three input colors. This costs $C_n\ell^C B^{-1/10}s^{-2}$ against the same power. Finally [the partner estimate (2)](WILSON_LONG_PARTNER_DERIVATIVE.md#1-the-two-comparisons) costs $C_n\ell^C\theta s^{-4}$ against $\|Y\|_{2n}^{2n-2}$, including the factor $2n-1$ in the constant. Apply the moment inequality, noting $\theta m=B^{-7/20}$, $\sqrt\theta=B^{-1/5}$. This proves (1).

For $s\le r\le C L$ and entries at most $C r^{-4}$ supported in a box of radius $C r$, partition into $O((r/s)^4)$ boxes of side $O(s)$. On each use (1) with weight reduction $(s/r)^4$. After addition the absolute error stays $O_{p,\ell}(B^{-1/10}s^{-2})$. In particular
$$
 \boxed{\displaystyle
            r^2\sum_i w_i H_i F_i=O_p(B^{-3/100})}                  \tag{2}
$$
since $(L/s)^2=O(B^{3/50})$ and the remaining logarithms are absorbed by $B^{1/100}$. Brackets and rotations here act on vectors. The result compares vectors with the prescribed common roots, and norms after arbitrary rerooting.

## 2. The full test

Consider the open section in [the chart theorem](WILSON_CHART_ASSEMBLY.md#1-size-and-assertion) on a cube of side $L$ as here. Use a whole-lattice periodic Gibbs state, or even periods at least $C_* L\log(2b)$ with the constant allowing fixed enlargements. For every $1\le r\le C L$ and deterministic test weights $|w_i|\le C r^{-4}$ in a box of radius $C r$, the result is
$$
                      \boxed{\displaystyle
           \left\|\sum_i w_i F_i\right\|_p\le C_p r^{-2}.}           \tag{3}
$$
There is no margin condition on the tested faces. Use [the earlier local test](WILSON_LONG_PATCH_MOMENTS.md#1-statement) at $r\le s$.

For larger radii choose a fixed larger working cube so the test has all the short interior margins. Use the orientation's first coordinate as time. Divide the transverse tested links in the second direction according to the parity in one spectator coordinate. For each parity use the other parity and the other two transverse directions as untested. In each slice go from the common spatial root on the reserved parity to each tested tail by first walking in the second direction and then the two spectator coordinates. Use monotone coordinate segments. A time prefix along the root line from the first tested time aligns all the roots. The working cube can be chosen large enough, and the suffix condition in the partner proof is satisfied including the bounded detours of a midpoint.

By [the many-step transport inequality (2)](WILSON_TIME_TRANSPORTED_CURVATURE.md#2-paths-of-untested-links) the transported root vector for each parity with **noisy normalized midpoints** has size $O_p(r^{-2})$. Before applying that inequality multiply each test by the deterministic factor $c_g^{-n_i}$ of [the attenuation calculation](WILSON_QUIET_PATHS.md#3-correcting-the-auxiliary-attenuation), where $n_i$ counts the transverse path slots. These factors are bounded since $g^2 L=o(1)$, so the squared weight sum is $O(r^{-4})$ and the one spatial root cost stays bounded by the time requirement. On the whole lattice use [the bulk form](WILSON_BULK_MIDPOINT.md#4-inputs-for-the-local-estimates). Average out the auxiliary noise conditionally. The transverse slots used on each path are distinct, so the conditional mean differs from transport by noiseless normalized arithmetic midpoints by $O_p(g^4 L)$ at the original weights. This is $O_p(r^{-2})$ since $g^4 L^3=o(1)$. Individual input chords and scaled face moments needed in this calculation hold in the joined gauge. The noise comparison uses no uniform path supremum.

Change to the working frame rooted at the start. Use (2) for the paths to remove the rotations, then add the parities, using invariance of the magnitudes under a common change of root. This proves (3) in the enlarged frame. Next use (2) for the relative rotations between it and the original section, with one fixed common root in the intersection. This gives (3) through the original walls. All short force insertions were made in the enlarged frame. Thus support reaching a boundary in the original section has not truncated a curl stencil.

In particular terminal curvature rows with radius comparable to $L$ have the expected upper norm even here. This does not yet supply a corrected force to precision $L^{-2}$ at that radius. The estimate (3) bounds the average itself in the original law.

