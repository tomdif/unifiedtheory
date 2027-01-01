# A one-period implication from weak variance on the fine torus

28 December 2026 · Conditional proof for review · [Small arc](WILSON_SMALL_ARC_INFORMATION.md) · [Swaps](WILSON_CUT_UPDATE_SWAPS.md) · [Information](WILSON_INFORMATION_BY_VARIANCE.md) · [First refresh](WILSON_FIRST_CUT_REFRESH.md)

## 1. A sufficient estimate at a fixed update radius

Take the original Wilson cube of period $s=P D_N$ in ticks, $16\mid s$, in the calendar and analytic setting of [the regional variance comparison](WILSON_REGIONAL_AREA_BOUND.md) and [the first refresh](WILSON_FIRST_CUT_REFRESH.md). Assume $Y(s/4)\le B_0 P^2$, $Y(s/64)\le B_1P^2$ with fixed $B_1\ge B_0\ge1$, as available with slack under [the rough trace hypotheses](WILSON_BULK_TRACE.md) for sufficiently large $P$, then sufficiently deep refinements. In particular take the common-coefficient auxiliary cubes and ordered uniformities of [the one-cube test](WILSON_ONE_CUBE_SEED.md#5-scope-of-a-physical-conclusion) for the physical consequence.

Fix $L$ a positive integer physical length, $P$ a sufficiently large multiple of $16L$, and use the original Wilson conditional updates of the cubes $\mathcal B_i$ of radius $.77L$ at $Li$ on the periodic grid $(\mathbb Z/(P/L)\mathbb Z)^4$. Write $D_i$ for their residuals after conditioning on all exterior links. Assume for each real $|f|\le1$ on the whole fine field
$$
     \operatorname{Var} f\le
                  C_0\sum_i\|D_i f\|^2+e^{-\kappa P},              \tag{1}
$$
with $C_0,\kappa>0$ fixed before choosing $P$. Then on this **one physical period**,
$$
              \boxed{\displaystyle Y(s)\le C P^{-20}.}           \tag{2}
$$
The conclusion is for all sufficiently deep meshes on which (1) holds. Additional powers can be obtained by increasing the powers chosen in §3. In particular under the one-cube physical hypotheses, if (1) holds at that same $P$ uniformly for the required reference and cutoff family, the selected gap is at least $1/(60P)$.

## 2. A covariance bound followed by a conditional bound

Put $K=\sum_iD_i$ and $f_t=e^{-tK}f$. The semigroup is Markov and preserves the mean. Therefore (1) gives
$$
           \operatorname{Var} f_t
                    \le e^{-2t/C_0}\operatorname{Var} f+e^{-\kappa P}.
$$
Indeed differentiate and use $\|f_t\|_\infty\le1$. For $f$ on the two cuts at times $0,s/4$ and $g$ on the opposite pair, both bounded by one, we have
$$
          \operatorname{Cov}(f,g)=\operatorname{Cov}(f_t,g)
                +\int_0^t\sum_i\langle D_i f_v,D_i g\rangle\,dv .
$$
For $t=cP$ with sufficiently small fixed $c>0$ the integral is exponentially small. More explicitly a residual at a center touching the opposite cuts requires at least $m_0=\lfloor P/(8L)\rfloor$ successive updates along a path, allowing the endpoint cubes and the plaquette collar. Each predecessor lies within one index step, since two nonneighbors have separation exceeding a plaquette diameter. As in [the Poisson calculation](WILSON_SLAB_PATCH_CRITERION.md#3-testing-a-remote-conditional-predictor), the probability is bounded by $(81et/m_0)^{m_0}$. Take $c=1/(5000L)$, use contraction on each path, and sum the polynomial factors. Together with the variance bound this proves (1) of [the small-arc argument](WILSON_SMALL_ARC_INFORMATION.md) with some $c_0>0$.

We can now choose a physical number $0<a<a_*$ and $u=\lfloor a D_N\rfloor$. For $W=(A,B,C,D)$ as there, **each conditional mutual information between one of $A,B$ and one of $C,D$, given the remaining two, is at most $e^{-c'P}$**. The subdivision is chosen after the covariance constant. It can be much smaller than $L$.

## 3. Moving to the smaller updates with a weaker accuracy

Write $V_j(f)$ for the energy on the four-cut law from redrawing just coordinate $j$ given the other three. For any bounded $|f(W)|\le1$, use it on the full configuration in (1). To every term on its right apply [the regional variance bound](WILSON_REGIONAL_AREA_BOUND.md#1-the-estimate), with enclosing radius $.77L$, small radius $a/10$, outer allowance $1$ and tolerance parameter $100\log P$. This is a fixed positive physical radius with a fixed enclosing size, so for large $P$ the theorem applies at each center with a common constant. Each regional sum has a bounded number of terms. Each small cube touches at most one of the four cuts. Thus its energy is either zero or at most the $V_j(f)$ for the touched cut, since the conditioning includes the other three cuts. Summing and absorbing constants gives
$$
       \operatorname{Var} f(W)
          \le e^{C_1(\log P)^2}\sum_{j=1}^4 V_j(f)
                                     +P^{-90}.                     \tag{3}
$$
In particular this application incurs only a regional cost at the small radius. A whole-torus comparison at this point would be too expensive.

Start stationary, retain $Z=C$, perform the prescribed refresh of $C$ then take
$T=\lceil e^{\sqrt P}\rceil$ independent uniform single-coordinate updates. Use [the initial law estimate](WILSON_FIRST_CUT_REFRESH.md) at $b=60$, and then [the information inequality (2)](WILSON_INFORMATION_BY_VARIANCE.md) with (3) on the exactly stationary state in that comparison. The TV distance of $(Z,W_{\rm end})$ from independence is bounded by
$$
          4P^{-60}
        +\left(\frac{16e^{C_1(\log P)^2} P^{10}}T
                                     +8P^{-90}\right)^{1/2}
                                                   \le P^{-40}
$$
eventually. In this use of the variance inequality the small absolute error does not accumulate over the $T$ steps.

By [reordering the updates](WILSON_CUT_UPDATE_SWAPS.md), the simultaneous opposite-cut distance from independence is at most
$$
                      P^{-40}+3(T+1)^2 e^{-c'P/2}\le P^{-30}.
$$
This proves (2) by $Y(s)\le-2\log(1-\mathrm{TV})$ from [the affinity bound](WILSON_ANTIPODAL_INFORMATION.md). In particular $Y(s/2)\le B_0P^2$ and $Y(s)\le .0049/(B_0P^2)^3$ for large $P$, proving the claimed implication by [the single-cube theorem](WILSON_ONE_CUBE_SEED.md).

The weak variance hypothesis (1) remains open. The argument uses it twice at different accuracies. Its exponential accuracy at the **original** radius produces a positive physical separation for the mixed information estimate. At this new separation only (3) is needed. Neither the bounded covariance estimate by itself on an arbitrary discrete ring nor the known regional variance estimate alone proves (2).
