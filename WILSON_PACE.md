# A larger starting threshold for the Wilson rectangle

1 January 2027, New York · [Lean endpoint](external/yang_mills/ThreeReadings/WilsonPaceCylinder.lean) · [Common slab](WILSON_MARKED_CUT.md) · [Audit](data/wilson_phase_transfer_lean_432.txt) · [Finite evaluation](WILSON_ROW_CUTOFF.md)

**Conditional result.** Lean now accepts $0.052=13/250$ in the flexible rectangle test when the short clock has at least 12,800 ticks. The previous verified $16/700$ still works at every positive even clock. The [larger analytic threshold](WILSON_COUPLED_CORNERS.md) uses additional arguments outside this replay. The missing step is proving a crossing at bounded physical time along the actual refining Wilson family.

## 1. The hypothesis and the exact rate

Fix the actual family $C$, retained extraction $f$ and supplied record $F$ of type `YM.Spec.Final C f S`. Fix a positive integer $R$ and a nonnegative integer $k$. At a measurement pair let $D$ count ticks per physical unit. Use probability Haar and exactly the coefficient of that pair throughout. Write
$$
 Z_s=Z(4m,4m,4m,2m),\qquad Z_l=Z(4m,4m,4m,4m),\qquad
 \ell(m)=2\log Z_s-\log Z_l .
$$
At arbitrarily late retained periods, and at each of those at arbitrarily late retained meshes, require **some** integer $m$ with
$$
             6400\le m,\qquad m2^k\le RD,\qquad \ell(m)<0.052.       \tag{1}
$$
There is no divisibility condition. The physical short time is at most $2R/2^k$. A sufficient test for the last inequality is
$$
                       Z_l\ge 0.9494\,Z_s^2 .                       \tag{2}
$$
Indeed $0.9494(1+0.052+0.052^2/2)>1$. Even bounds $u\ge0.9999 Z_s$, $v\le Z_l$ suffice if $v\ge0.9496\,u^2$, since $0.9496(0.9999)^2>0.9494$. A common positive scale per tick cancels. These comparisons are [proved in Lean](external/yang_mills/ThreeReadings/WilsonPaceCylinder.lean) as `pace_log`, `pace_test` and `pace_ratio`.

For a simple group, [pace_gap](external/yang_mills/ThreeReadings/WilsonPaceGap.lean) and [pace_ratio_gap](external/yang_mills/ThreeReadings/WilsonPaceCylinder.lean) give a positive mass threshold, the gap and excitation for the action of $F$. In the conventions of the reconstruction,
$$
                  M=\frac{2^k[-\log(0.0002184)]}{208R}
                    \simeq 0.040524915\,\frac{2^k}{R}.             \tag{3}
$$
The phase theorem also gives this threshold for each actor of a supplied phase decomposition. Conversely, absence of any positive gap forces $\ell(m)\ge0.052$ for **all** clocks in (1) eventually in the ordered limits, for every fixed $R,k$. A single nonzero momentum in the support of a diagonal momentum measure with Minkowski square below $M^2$ implies that same eventual bound for the chosen $R,k$. These converses do not require a uniform limit in $m$.

There is also a finite-volume conclusion without $F$. Take any even physical period $P=2p$ with $PD\ge416m$ and any integer $d\ge0$. On the common spatial cube of side $PD$ ticks let $Z(t)$ now denote the partition with $t$ time ticks. By [pace_cylinder](external/yang_mills/ThreeReadings/WilsonPaceCylinder.lean), just $m\ge6400$ and $\ell(m)<0.052$ at this coefficient give
$$
  1-\frac{Z((P+2d)D)^2}{Z(PD)Z((P+4d)D)}
       \le \exp\!\left(-\frac{-\log(0.0002184)}{208m}PD\right).     \tag{4}
$$

## 2. Moving the three spatial sides

At a finite quadrature write the normalized squared transfer eigenvalues as $u_i\in[0,1]$, separating out one top term. For each spatial triple use half-tick counts and put
$$
 z(n)=1+V(n)=1+\sum_{i\ne0}u_i^n,\qquad
 F(n)=n\,s+\log z(n),\qquad C(n)=2F(n)-F(2n).
$$
Here $s$ is the linear normalization of that triple. The formulas allow signed Hermitian transfers. At the cubic triple $(2n,2n,2n)$ the cost $C(n)$ is the quadrature version of $\ell(n)$. The [purity bound](external/yang_mills/ThreeReadings/WilsonBoxScale.lean) gives $V(n)\le U$ from
$$
           C(n)\le H,\quad 0\le U<1,\quad H\le1/2,\quad
                       H(1+U+U^2)\le2U.                           \tag{5}
$$

Put $j=\lceil n/9\rceil$ and $d_0=(n+j)/n$. For $n\ge6400$ we have $8j\le n\le9j$ and $800j\le89n$. Thus $d_0\le889/800$. Move the triple $(2n,y,z)$ to $(y,z,2(n+j))$ at the old clock $n$. The [comparison and exact rotation](external/yang_mills/ThreeReadings/WilsonPaceFace.lean) on the two readings give
$$
 C_{\rm new}(n)\le d_0 C_{\rm old}(n)+(d_0-1)\log z_{\rm old}(2n)
         +\log z_{\rm old}(2n)-\log z_{\rm old}(2(n+j)).
$$
The last difference retains the normalization of the old box. For $a=u_i^n$, $b=u_i^j$ we have $a\le U$ and $a\le b^8$. Choose $0<c\le1/2$ with $c^4\le U$. Raising to the fourth power gives $ca\le U b^2$. Since $(U-a)(U-c(U+a))\ge0$, this gives
$$
                       a(1-b^2)\le(1-c)U.
$$
Multiply by $a$ and sum. The log difference is at most the ordinary difference on $[1,\infty)$, and $\log z(2n)\le U^2$. The new cost is therefore bounded by
$$
              H'=(889/800)H+(889/800-c)U^2 .                       \tag{6}
$$
Apply this three times, updating (5) after each move.

## 3. Advancing the clock

With the last cap $U>0$ choose $r>0$ with $U\le r^9$ and $10Ur\le2$. Now $b^9\le a$, so $b\le r$ and Bernoulli gives $r(U-a)\le9U(r-b)$. Write $W=\sum ab\le rU$. Then $W-ab\le10U(r-b)$, which yields
$$
                2ab+abW-(ab)^2\le2ra.
$$
[Summation](external/yang_mills/ThreeReadings/WilsonPaceSum.lean) gives $2W+W^2-V(2(n+j))\le2rU$. Thus any $J\ge0$ with $2rU\le J+J^2/2$ gives $C(n+j)\le J$ by the quadratic lower bound on the exponential. The [pointwise proof](external/yang_mills/ThreeReadings/WilsonPacePoint.lean) explicitly keeps the negative square term.

The [integer iteration](external/yang_mills/ThreeReadings/WilsonPaceStep.lean) chooses its clocks independently of the quadrature. The strict initial inequality passes to all sufficiently accurate quadratures. The final weak inequality passes to [Haar at that fixed clock](external/yang_mills/ThreeReadings/WilsonPaceHaar.lean).

| Completed steps | Upper bound on the new half-clock | Cost at most |
|---:|---:|---:|
| 0 | $m$ | $0.052$ |
| 25 | $14m$ | $0.0213286$ |
| 30 | $24m$ | $0.0091567$ |
| 44 | $104m$ | $0.0000059$ |

The final bound is strictly below $(16/1500)0.00056$. Scaling the earlier fast row gives $q=0.39(0.00056)=0.0002184$. The [flexible clock implication](external/yang_mills/ThreeReadings/WilsonFlexibleGap.lean) now applies with ceiling $104R$.

## 4. Reproduction and limits

Run `python3 -B scripts/check_wilson_pace.py` to regenerate and compare every entry of the [table](external/yang_mills/ThreeReadings/WilsonPaceTable.lean) using rational arithmetic. Lean checks the witnesses independently. The [full replay](WILSON_PHASE_TRANSFER.md#reproduction) checks 630 named theorems in 92 modules, including 42 in this extension. The [joint axiom report](data/wilson_phase_transfer_axioms_432.txt) records only the three standard axioms allowed by the checker.

The [root holonomy estimate](WILSON_ROW_HOLONOMY.md) rules out bounded clocks in the defining $SU(2)$ law at unbounded coefficient. The [eight-sector calculation](WILSON_TWISTED_CLOCK.md) gives a proposed stronger exclusion on a growing range and a necessary test using any one temporal twist. Both are written arguments for review. No witness for (1) on a cofinal part of the retained family was used or obtained. An isolated successful finite calculation would prove (4) for that coefficient. A physical gap needs the quantifiers in (1) and the supplied reconstruction.
