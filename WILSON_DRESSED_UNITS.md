# Comparing the dressed trace with the eigenvalue on the six-cube

25 December 2026 (New York) · Correction for review · [Arb replay](scripts/wilson_dressed_units.py) · [Scalar checks](UnifiedTheory/Audit/WilsonDressedUnits.lean)

This applies to [MH1F §2.3, eq. on the 864 chairs, and §3](mass_gap_swarm_20261221/route_a_pressure/MECHANISM_HUNT1F_B_LEFT_OMEGA_STAR.md) and the corresponding [Wave 121 audit §§2.3–2.4](mass_gap_swarm_20261221/route_e_redteam/AUDIT_WAVE121_OPENAI_219_AND_MH1F.md). It concerns the conversion **after** using a local conditional estimate. The change of units is independent of the choice of local estimate. Keep the previous corrections for shortcut contacts and neutral wind pairs.

## 1. What the subset sum costs

At $b=1.020$ use the [square-product notation](WILSON_SQUARE_PRODUCTS.md#2-an-enlarged-positive-matrix). Write $A=H^2/Z_2$, $\lambda=\|A\|$, $B$ for a raw diagonal trace in $A$, and $D,T$ for the rotated empty entry and the trace of the enlarged square matrix. Let $I$ consist of the faces avoiding a polygon, $T_I=\mathbb E_P\prod_{p\in I}(1+wX_pY_p)$ and $\pi_I$ the law after this tilt and **division by $T_I$**. The exact [sum over all subsets](WILSON_DRESSED_RECTANGLES.md#3-the-product-of-a-rectangle-with-squares) with a real extra feature $f$ of electric weight $d_f$ is
$$
 d_f\sum_{S\subset I} w^{|S|}\|X_S f\|_P^2
    = d_f T_I\,\mathbb E_{\pi_I} f(X)f(Y).
$$
Each summand is nonnegative. For the physical coordinates use only compatible products and one representative per selected direction. Denote their contribution by $B_f$. For a local upper bound $M$ on the tilted expectation, the [six-cube record](data/wilson_square_products.json) gives
$$
 B_f\le d_f T_I M,\qquad
 \frac{B_f}{D}\le 1.080704\,d_f M,\qquad
 \boxed{\frac{B_f}{\lambda}\le
     \frac{1.080704}{.967086}\,d_f M.}                           \tag{1}
$$
Here $T_I\le T$, $T/D\le1.080704$, $\lambda/D\ge.967086$. The last lower bound uses the stored unrounded entry $.9670866897$. A second division by $1.67219$ after using $T/D$ would require $\lambda/D\ge1.67219$. What we have from the vacuum lower bound is $\lambda\ge1.67219$.

There is a direct check of the problem with treating $1.080704$ as an upper bound on $T_I$. Pointwise each omitted factor is at most $1+4u^4\le1.0144$. Since $T\ge D\ge1.729105$,
$$
 T_I\ge \frac{1.729105}{1.0144^{648-|I|}} .
$$
Even deleting 24 factors leaves $T_I>1.2268$, and deleting 32 leaves $T_I>1.0942$. A six-link polygon excludes at most 24 faces. Each of the 864 cube skew hexagons excludes 18, hence **$T_I>1.3367$**. Indeed the hexagon uses six of the cube edges in three alternating directions, two edges on each cube face. Every other incident face uses one of the edges, giving $4\cdot6-6=18$.

## 2. Size of the correction

Using the supplied two local moment bounds $.420126,.063492$ gives the outward third-moment bound $.163324$ by Cauchy–Schwarz. Thus $864u^6\cdot1.080704\cdot .163324<.032674$ is a bound in **$D$ units**. In the Route A script the variable named *chair_sqk_raw_ub* contains this type of quantity. The same issue applies wherever *TD_ub* is used this way, including the all-subset sums on eight-link polygons and pairs. Isolated bare terms with no tilt retain their raw units.

The last column below is the amount charged against a test of the form $B_{\rm raw}/1.67219$ if we enter the indicated normalized upper bound directly in the proof. It uses $1.67219\,x/.967086$ for a $D$-unit input $x$. It is **not** an upper bound for the raw trace itself.

| Input family | Assumed upper bound in $D$ units | Bound in $\lambda$ units | Equivalent charge |
|---|---:|---:|---:|
| 864 skew hexagons | .032674 | .033787 | .056497 |
| Eight-link, zero deletion | .038932 | .040258 | .067318 |
| Eight-link, taking the Wave 121 replacement as input | .035252 | .036452 | .060955 |
| Skew plus replacement | .067926 | .070238 | .117451 |

The replacement and total rows are unit conversions conditional on the quoted inputs. In particular use outward unrounded inputs in a final replay. The asserted comparison of $.067926$ with raw allowances $.069325$ and $.094164$ does not follow. This diagnoses a failure of the estimate, leaving the actual trace free to be smaller. The independent [magnetic hexagon argument](WILSON_MAGNETIC_HEXAGONS.md) already uses $\lambda$ units for the selected columns and raw units for its unestimated complement. Its tests are unchanged. Do not add a charge for a column already selected there.

~~~sh
python3 -B scripts/wilson_dressed_units.py
~~~

