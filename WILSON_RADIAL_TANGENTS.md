# Vanishing of a backward tail for the linearized radial step

26 December 2026 · Research proof for review · [Regular recursion](WILSON_RADIAL_RECURSION.md) · [Smooth response](WILSON_SYM27_RESPONSE.md) · [Scale function](WILSON_DYADIC_SCALE.md)

## 1. The comparison

Use **remaining** depth $k$ increasing towards the fine end. Put $b=t_k=s^{-1}(u+k)$ from the scale proof, with $k$ sufficiently large. Thus
$$
          \sigma\le t_k-t_{k-1}\le2\kappa,\qquad \sigma=\kappa/2.
$$
Write $\varepsilon=b^{-1/2}$ for the fluctuation scale. Use the stationary and formal limiting data, the limiting regular interpolation and the compact potential of [the regular calculation (4)](WILSON_RADIAL_RECURSION.md#22-the-actual-compact-potential), and its derivative norms $N,J$ with $s_{\rm w}=S/1000$. These norms use slot sums through four derivatives and in $J$ the additional supremum with the stronger diameter weight on orders one and two. For a translated regular density $v$ let
$$
   A_g v(V)=\sum_{\xi\in\{0,1\}^4}\langle v_\xi(U(\varepsilon y))\rangle_g,
     \qquad \mathcal C v=v-v(I).
$$
Here the law includes the extra tilt $\sum_y g_y$ in its negative log, in addition to the formal corrections. $\mathcal P$ is the deterministic sum at zero displacement. We allow a probability average $L_k v$ of $A_g v$ over any fixed list or integral of tilts $g$ (the parameter measure is independent of $V$). All functions are gauge invariant. The identity field is denoted by $I$.

**Vanishing criterion.** Use the sufficiently high fixed order of [the regular proof §4](WILSON_RADIAL_RECURSION.md#4-the-cumulative-flux-direction), enlarged if necessary. Suppose centered densities $h_k$ satisfy on the regular sets described below
$$
 h_{k-1}=\mathcal C L_k h_k,\qquad
   J(h_k)\le B t_k^{1-P},\qquad
          \sup_{g\text{ used at }k}J(g)\le B t_k^{1-P}                \tag{1}
$$
for some finite $B$ and all sufficiently large $k$. Then $h_k$ is zero for large $k$ on a common regular neighborhood. There is no condition on the dependence of the list of tilts on the sequence itself once (1) holds. This result controls an entire backward history, not the norm of the one-step operator at an arbitrary input.

The proof uses the analytic estimates in the links. We first extend the response estimate to a distinguished observable different from the tilt. This distinction is needed to obtain an estimate **homogeneous** in the difference. A bound by the sum of the two errors being compared would leave a small but unknown contribution.

## 2. Two different densities in the response argument

The assertions in this section also hold uniformly with the finite-depth regular data. If $J(g)\le1$ then
$$
 \begin{aligned}
 N\big((A_g-A_0)v\big)&\le C_P b\,J(v)J(g)^{1/4},\\
 J(A_g v)&\le C_P J(v)^{9/10}N(v)^{1/10}
                            +C_P b\,J(v)J(g)^{1/4}.                  \tag{2}
 \end{aligned}
$$
The same estimates hold for convex averages by taking the worst tilt. We detail the mixed estimates because differentiating the tilt as a function of a local observable would give a different argument.

Take $J(v)>0$, the other case being immediate. By linearity one can normalize it to one. Work on finite active sets first. At fixed external slots through order four, normalized differentiation gives
$$
 |D^j A_{\rho g}v|\le C_P N(v),\qquad
 \operatorname{Lip}_{e}D^4 A_{\rho g}v\le C_P\varepsilon^{-1}N(v),
                   \qquad 0\le\rho\le1 .                             \tag{3}
$$
For the second estimate, exactly two types of term can require an unavailable derivative. Four slots may have gone to the distinguished $v_\xi$, or to a single $g_y$ in a differentiated score with the undifferentiated $v_\xi$ in the same moment formula. In the latter case the given slots locate the sum over $y$. In both cases move the argument variation on free links to the integration density as in [the response proof (9)–(11)](WILSON_SYM27_RESPONSE.md#4-a-one-derivative-smoothing-estimate). The generating vector field and its divergence cost $C\varepsilon^{-1}$ times an exponential row at the new external slot. The compact barrier derivative has bounded moments by [the compact calculation](WILSON_RADIAL_RECURSION.md#22-the-actual-compact-potential). The other factors and their once differentiated moments cost $C_P$ with exactly one factor $N(v)$ in the product, whether it occurs inside the moved term or elsewhere. In moments where the varied $g$ has already been averaged separately one uses the same estimate in that moment. Tree links are fixed. The hybrid argument with inactive links frozen during this variation, followed by exhaustion at fixed arc length, proves the same Lipschitz bound for the cover limit. No fifth derivative of either density is used.

For $q=1.8S$ the one-slot and two-slot bounds are
$$
 \begin{aligned}
 |D_e A_{\rho g}v|&\le C_P J(v)e^{-q|e|},\\
 |D_eD_l A_{\rho g}v|&\le C_P J(v)
                         e^{-(2q/3)\operatorname{diam}(0,e,l)} .
 \end{aligned}                                                        \tag{4}
$$
Indeed the weighted covariance estimate uses the Hessian row of the tilt $g$ and the anchored first gradient of $v_\xi$ separately. This gives the first line. For the distance between $e,l$ use a further **local** perturbation $z v_\xi$ with $|z|\le1/J(v)$. The proof of [the two-slot estimate (13)](WILSON_SYM27_RESPONSE.md#5-recovering-the-stronger-spatial-bound) allows this independent tilt. Its vector Hessian has the same small $\varepsilon^2$ factor as a normalized tilt, and its first two slot arrays have the required strong tails. The logarithm of the integral has external Hessian bounded by $C_P e^{-q\,d(e,l)}$, with third $z$ derivative of this Hessian bounded by $C_P J(v)^3$ without decay. Difference centrally at zero with increment $e^{-q\,d(e,l)/3}/J(v)$. For the distances to the origin difference the first line in the other slot using (3). Commutators at a common slot cost a first derivative. This proves (4). In particular for $g=0$, interpolation with (3) gives the second line of (2) without its last term since $0.9(2q/3)>S$ and $N(A_0 v)\le C_P N(v)$. Also (3)–(4), by interpolating in at most three slots starting with one farthest slot as in (14) of that proof, give
$$
        |D^j A_{\rho g}v|\le C_P\varepsilon^{-1}J(v)
                                e^{-(q/4)\max |e_l|},\quad 1\le j\le4.
                                                                         \tag{5}
$$

For $j\le3$ the tilt difference at fixed slots satisfies
$$
                 |D^j (A_g-A_0)v|\le C_P N(v)N(g).                   \tag{6}
$$
Differentiate in $\rho$ first. A derivative slot hitting the new summed insertion $g_y$ locates its anchor, so the sum costs $C N(g)$. With no slots on that insertion, expand the joint cumulant and separate the insertion from the other factors by the covariance estimate. Each gradient of a remaining factor has a moment tail about the origin or one of at most three specified slots since one further derivative is available. For the scores from $\sum g_y$ with a specified slot, sum over their bases at a fixed smaller exponent using that slot. At zero covariance the separated cumulant vanishes. Thus the cost at base $y$ of the undifferentiated insertion is bounded by
$C_P N(v)N(g)e^{-c\,d(\pi y,E)}$
where $E$ consists of those slots and the origin. This gives (6) after summing, uniformly in their separations. Subtractions independent of the vectors drop out of the mixed cumulant.

If $N(g)>0$, difference a third derivative in (6) at distance $c\sqrt{\varepsilon N(g)}$ using (3) to bound the error. For order four this yields $C_P\varepsilon^{-1/2}N(v)N(g)^{1/2}$. With (5), a geometric mean for each order one to four gives
$$
   |D^j(A_g-A_0)v|
       \le C_P\varepsilon^{-3/4}J(v)J(g)^{1/4}
                                   e^{-(q/8)\max |e_l|}.
$$
At $N(g)=0$ the assertion follows directly. Summing with the weak exponent and using (6) for the value proves the first line of (2). For the strong part, interpolate (4) at $\rho=1$ with (3) through two derivatives. Together with the weak bound just proved this establishes (2).

## 3. Common regular sets and the flux component

We specify the domains on which (1) suffices. As in [smooth transport](WILSON_SYM27_SMOOTH_TRANSPORT.md), let $\mathcal R(d)$ denote maximum face chord at most $d$. Use all sufficiently small $d$ with the fixed margins of the following construction. One nested choice of such domains suffices. Choose a fixed large group length $a$ after the exponents, and write $L=2^a$. Use the autonomous classical maps. At the ends of a group use $\mathcal R(d)$. For the intermediate sets successively take the inverse-direction stationary images (fine fields given coarse fields) allowing every compact displacement, starting with a fixed enlarged $\mathcal R(C_{\rm out}d)$ needed in smooth transport. At each intermediate image include a small closed uniform chord neighborhood, all gauges and all translates. Only finitely many extra translations are needed at a time, since unit translations before the pullback become double translations afterwards. Intermediate translations can thus be carried to the fine end and do not change the full-group curvature bound. These are product-compact sets by continuity, compactness of the product of local displacements and gauges, and closedness of the distance constraints on pairs. Use one further margin for variations in the represented domains. At the final fine step require the image to lie inside $\mathcal R(d/C_0)$, where $C_0$ is the clamping constant of [the smooth proof §2](WILSON_SYM27_SMOOTH_TRANSPORT.md#2-local-comparison-with-the-flat-field). This is possible by first choosing $L$ with $C C_{\rm out} L^{-2}<1/(4C_0)$ in the stationary curvature bound, then $d$ small and the compact displacement radius and intermediate margins small compared with $d$ at this fixed $L$. All intermediate sets fit inside $\mathcal R(C_a d)$ for a fixed constant. The elementary one-step estimates use these margins. In particular the output estimates on $\mathcal R(d)$ permit the variations used for interpolation. It suffices to start with functions on a larger common regular domain with (1) there whenever those pullbacks are evaluated. Use the same group construction translated to each of the $a$ possible alignments of $k$.

Fix one alignment and let $N_k,J_k$ be the norms of $h_k$ on the corresponding sets, with the end norm on $\mathcal R(d)$. Write $m$ for the six-plane matrix of the flat Hessian and $p_k=|m(h_k)|$. The inequality $p_k\le C N_k$ follows by differentiating along the infinitesimal fluxes with at most linear growth of the potentials and using the exponential slot sums. Use $P\ge24$ and $k$ large. By (2)
$$
              N((L_k-A_0)h_k)\le C_{P,B} t_k^{-3} J_k.               \tag{7}
$$
The exponent follows from $1+(1-P)/4\le-3$. Centering at $I$ costs a bounded factor.

We explain the comparison with the deterministic flux without requiring convergence of a chosen test frame at the infinite past. Start at a finite aligned index $A$ (a group end) far in the fine direction. There take a test right inverse $\mathcal T_A$ of $m$ given by the density $\frac12\sum_{p,q}M_{pq}\langle F_p,F_q\rangle$ of the six based imaginary faces, for real symmetric $M$. Propagate to smaller indices by $\mathcal T_{j-1}=\mathcal P\mathcal T_j$. Constants stay zero and $m\mathcal T_j M=M$ by the constant-flux rule. The order-independent five derivative bound for these tests in [the regular proof §4](WILSON_RADIAL_RECURSION.md#4-the-cumulative-flux-direction) holds uniformly in $A,j$. The deterministic group bounds apply also to the limiting maps because their uniform one-step derivatives and the fixed group curvature estimates pass to the limit. One may equivalently take the limit for every finite segment starting with the same explicit right inverse at an arbitrarily late classical depth. The uniform test bound for such segments uses only their length-independent classical estimates. Its small exponential rate is fixed before $P$ and we use $S$ below this rate. Consequently
$$
 \begin{aligned}
 N((A_0-\mathcal P)\mathcal T_j M)&\le C_P t_j^{-1/2}|M|,\\
 |m((A_0-\mathcal P)\mathcal T_j M)|
                 &\le (C_1/t_j+C_P t_j^{-3/2})|M|.                   \tag{8}
 \end{aligned}
$$
Here $A_0$ is evaluated at $b=t_j$. The coefficient $C_1$ is independent of $P$ by the explicit first correction in (10) of that proof, including the radial normalizer.

Decompose $h_j=\mathcal T_j m(h_j)+z_j$ with $m(z_j)=0$, and let $Z_j$ be the equivalent weak norm of $z_j$ in the triangular contraction of smooth transport. Then
$$
 \begin{aligned}
 p_{j-1}&\le(1+C_2/t_j)p_j+C_P t_j^{-1} Z_j
                                      +C_{P,B}t_j^{-3}J_j,\\
 Z_{j-a}&\le\tfrac12 Z_j+C_{P,B}\sum_{l=j-a+1}^{j}
                        (t_l^{-1/2}p_l+t_l^{-3}J_l).                 \tag{9}
 \end{aligned}
$$
The first inequality holds at each step, with $C_2=2(C_1+1)$ after increasing the threshold. The second holds for an aligned group, with a finite constant in place of $1/2$ for any prefix from that group end. For detail, apply (8) to the test and use $N_{\le2}((A_0-\mathcal P)z_j)\le C_P t_j^{-1}N(z_j)$ from the reference estimate. Projecting off the test at the output of the zero-flux term thus costs $O_P(t_j^{-1})N(z_j)$ beyond the ordinary centered average. In a group the direct derivatives of these averages have precisely the deterministic pullback bounds for the displaced maps averaged against probability laws. The derivatives of the laws cost $C_P t_l^{-1/2}N$ in each step. The flat Hessian comparison costs $C_P t_l^{-1}N$ by the two-derivative estimate telescoped with deterministic inputs. Thus the zero-flux group has the [homogeneous contraction of the regular proof](WILSON_RADIAL_RECURSION.md#4-the-cumulative-flux-direction) after increasing $t_j$. The other two terms in the group inequality come from (8) after subtracting the transported test, and the projected and centered (7). Propagating either for a bounded number of steps costs a fixed factor. This is the same triangular calculation as for the regular remainder, but all forcing in (9) is proportional to the difference itself.

## 4. Eliminating the initial condition at infinity

Fix $k_0$ large and set
$$
                    H_*=\sup_{j\ge k_0}t_j^{P-1}J_j<\infty .
$$
The norms here do not involve $A$. Since $p_l\le C J_l$ and $t_l\ge t_j$ for $l\ge j$, applying the second line of (9) in complete groups followed by a possible partial group gives for $k_0\le j\le A$
$$
       Z_j\le C_{P,B}H_*\left(
           2^{-\lfloor(A-j)/a\rfloor}t_A^{1-P}+t_j^{1/2-P}\right).
$$
For a fixed $j$, use this in the first line of (9) and $N_j\le C_P(p_j+Z_j)$, then let aligned $A\to\infty$. Although the lifts may vary with $A$, the two resulting estimates have no lift:
$$
 \begin{aligned}
      N_j&\le C_P p_j+C_{P,B}H_* t_j^{1/2-P},\\
      p_{j-1}&\le(1+C_2/t_j)p_j+C_{P,B}H_* t_j^{-P-1/2}
                    \qquad (j>k_0).                                \tag{10}
 \end{aligned}
$$

Take $P$ with $(P-1)\sigma>C_2+2$. Then for $l>j$,
$$
 \prod_{r=j+1}^l(1+C_2/t_r)
         \le(t_l/t_j)^{C_2/\sigma}
$$
by integrating $1/x$ on the disjoint intervals $[t_{r-1},t_r]$. Iterating (10), the initial contribution from $l$ vanishes since $p_l\le C H_* t_l^{1-P}$. The remaining sum is bounded by
$$
 C_{P,B}H_* t_j^{-C_2/\sigma}
       \sum_{r>j} t_r^{C_2/\sigma-P-1/2}
                    \le C'_{P,B} H_* t_j^{1/2-P}.
$$
Hence $p_j+N_j\le C_{P,B}H_*t_j^{1/2-P}$. The strong part of (2) at the very next step now gives
$$
        t_{j-1}^{P-1}J_{j-1}
               \le C_{P,B}H_* (t_j^{-1/20}+t_j^{-3}).
$$
Taking the supremum over $j>k_0$ forces $H_*=0$ once $k_0$ is sufficiently large. Repeating the argument in all alignments proves the assertion on $\mathcal R(d)$ at every sufficiently high index. The fixed thresholds may depend on $B$ and $P$, and do not depend on a chosen length of past history.

**Use and limitation.** On a fixed anchor the nonlinear map $K f=\int_0^1 A_{\rho f}f\,d\rho$ does not in general satisfy $K f-K F=\int_0^1 A_{F+\rho(f-F)}(f-F)\,d\rho$. The identity holds after summing over all anchors in the finite integral. For (1) to apply **as stated**, a local assignment has to be arranged so that the difference really is the displayed linear average at each anchor. This is a separate step.

