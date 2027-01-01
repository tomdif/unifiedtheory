# Integrating a marked step with the regular normalization

23 December 2026 · Research proof for review · [Stationary action with marks](WILSON_SYM27_BLENDED.md) · [Real Laplace expansion](WILSON_SYM27_REAL_LAPLACE.md) · [Deterministic dissipation](WILSON_SYM27_DISSIPATION.md)

## 1. The comparison

We give a way to replace the unknown constant per coarse site in [the earlier integral bound (14)](WILSON_SYM27_BLENDED.md#6-history-and-integral-consequences) by the regular fluctuation integral through **any prescribed finite order**. This uses the one-step stationary comparison (1) there, with the threshold choices in §2 below. It applies to arbitrary real prescribed outputs, including a positive density of rough sites. The result is an upper estimate in the marked case, and has a matching lower estimate on a regular tube.

Use one doubling, $M$ coarse sites, $m$ the shortest coarse period, $n=147M$ real free coordinates, $P\ge1$ fixed, and $b$ sufficiently large. Take an input correction $D(U)$, invariant under the site gauges, a sum of uniformly bounded local terms with exponential tails and bounded derivatives through order $2P+4$ as in [(1) of the real expansion](WILSON_SYM27_REAL_LAPLACE.md#1-a-local-laplace-estimate). We require locality also with respect to exterior data. More precisely each differentiated density has the same bounds in the differentiated slots with the density base included, and replacing the field outside a ball about the base changes the density and those arrays on the inner half by $O(e^{-c L})$ in absolute sums for a ball of radius $L$. We allow a family of such $D$ uniform in $i,b$. The clipped word extensions of [the stationary proof](WILSON_SYM27_CLASSICAL.md#22-link-derivatives) have this property at every fixed order. Constants independent of the field are kept separately.

Write $w(t)=\int e^{-t(1-\operatorname{Re}Z)}\,dZ$ and
$$
 \mathcal N_b=w(\alpha b)^{-4M}(2\pi^2)^{-49M}(2\pi/b)^{n/2}.
$$
For fixed input marks $\Gamma$ integrate the weight
$$
             \exp[-b\mathcal B_i(U,\Gamma)-D(U)]
$$
with probability Haar and the normalized pin transition at coefficient $\alpha b$, imposing the input admissibility test and the prescribed output $V,\Gamma'$. Denote the resulting density relative to output Haar by $I(V,\Gamma';\Gamma)$. One can impose additional restrictions on the integral for the upper estimate. Let $J(V)$ be the order-$P$ output correction defined in §3, whose regular value is
$$
      D(\widehat U_i(V))+\tfrac12\log\det H_i(V)
                   +\sum_{l=1}^{P-1} b^{-l} Q_l(V).                  \tag{1}
$$
Here $H_i$ is the stationary Hessian on free links and the $Q_l$ use the incoming correction and Haar Jacobian as specified below.

There exist $c,C_P>0$ such that, uniformly in $i$, the periods and the marks,
$$
 \boxed{\displaystyle
  I(V,\Gamma';\Gamma)
      \le \mathcal N_b
         \exp\{-b\mathcal B_{i+1}(V,\Gamma')-J(V)
                   -c b(|\Gamma|+|\Gamma'|)+C_P M b^{-P}\}.}          \tag{2}
$$
Using the prescription on the cover for $J$ in place of its finite version adds at most $C_P M e^{-c_P m}$ in the exponent. All periods must be larger than a sufficiently large fixed number. If $\Gamma=\Gamma'=\varnothing$ and the entire fixed small tube about $\widehat U_i(V)$ is allowed, its contribution is at least
$$
            \mathcal N_b\exp\{-b A_{i+1}(V)-J(V)-C_P M b^{-P}\}.       \tag{3}
$$
The last assertion requires the input and output and all pin tests on that tube to be in the regular branch. It holds, in particular, for sufficiently small maximum output curvature with a fixed sufficiently small tube, without further restrictions on the input apart from the marking rule. In a multi-step lower estimate one must check the successive tube restrictions together.

## 2. Room between the thresholds

Use the marks of [the weighted comparison, §3](WILSON_SYM27_BLENDED.md#3-the-action-and-the-change-of-clearing-test) with the following explicit choice. Reserve a fixed small $\tau_*$ for applying [the unmarked inequality (2)](WILSON_SYM27_DISSIPATION.md#2-a-cubic-correction-for-the-unmodified-map). Test new type $P$ marks at $w_l>\tau_*$ and new type $F$ marks at $v_p>\tau$, with $0<\tau\ll\tau_*$. Initialize at $\tau$. At actual level boundaries require $e_p\le\tau$ at unmasked bases. In the **one-step deterministic comparison only**, allow the input at unmasked bases to have $e_p\le\tau_*$. The output is still tested at $\tau$. This follows by the same proof. In the weighted inequality (10) there, the small-amplitude test concerns the *input* and tested pin errors at $\tau_*$, the lower price for a type $F$ event is $\tau^2/2$, the charge for a large pin uses $\tau_*^2$, and the output outside the marked boxes has amplitude at most $\tau$. Choose $\eta$ according to the smaller threshold. The weight estimates use $0\le\Phi_y\le E_y$ on the tested input, which still holds. Choose the clearing price as small as required there. Thus the comparison
$$
  \Delta(X)=\mathcal B_i(U(X),\Gamma)+\alpha W-\mathcal B_{i+1}(V,\Gamma')
      \ge\epsilon\left(|\Gamma|+|\Gamma'|+\sum_h |X_h|^2\right)         \tag{4}
$$
also holds with this relaxed input condition. Here $U_h(X)=\exp(X_h)\widehat U_i(V)_h$ in the fixed cell tree gauge. All auxiliary decisions have finite range, however large, by the finite coloring and the fixed repair radius. A change in the input that leaves the indicator tests for the given masks unchanged uses the same mark transition.

We will repeatedly use the following local bounds. Away from output marks, the interpolated fine amplitudes and ordinary pin errors at $X=0$ are bounded by
$$
                        C\tau + C e^{-c L}                           \tag{5}
$$
at distance $L$ from the output marks, with a constant for the fixed box radius. This follows by the regular interpolation on the folded completion of a cube in the unmarked region, or by retaining the first curvature factor in the clipped shifts. The changes in the two errors at small nearby $X$ are at most $C\max_{\rm near}|X_h|$ since the polar denominator stays separated from zero. Take $\tau$ so small that the first term in (5) is less than $\tau_*/8$, then a small fixed tube radius $r$ with $3Cr<\tau_*/8$. Additional decreases of $r$ are allowed. Beyond a sufficiently large fixed collar all these input amplitudes and pin errors are below $\tau_*$ even after arbitrary changes in that tube. There is no requirement that $\widehat U_i(V)$ map the entire $\tau$ domain into itself at each single step.

## 3. The regular coefficients on a perforated region

Give each free input link its coarse cell as location. Let $O$ be a union of cells at distance at least a sufficiently large fixed number from $\Gamma'$. In quiet regions the ordinary stationarity equations, Hessian, and their local data are those of the full regular action. More precisely, write $A_i^{\rm ext}=\sum_y a_i(y;\cdot)$ from [the comparison, (4)](WILSON_SYM27_BLENDED.md#2-the-form-of-the-regular-comparison-used-here) and put
$$
                S(X)=A_i^{\rm ext}(U(X))+\alpha W_{\rm ord}(U(X),V)
$$
using ordinary pins. Define $F_O$ by varying only $X_O$ from zero, subtracting the constant and linear terms of that variation. Terms independent of the varied coordinates cancel, including any singular pin inside a remote box. The other pins have small regular stencils by (5). Define $G_O$ as
$$
 D(U(X_O,0))-D(\widehat U_i(V))
          -\sum_{h\in O}\log\left[\left(\frac{\sin|X_h|}{|X_h|}\right)^2\right].
$$
The constant Haar factors are not included. These functions have the derivative bounds of the real Laplace proof. The discarded linear coefficients obey
$$
       |\partial_h S(0)|\le C\sum_{z\in\Gamma'} e^{-c\,\mathrm{dist}(\pi h,z)}
                          \qquad (h\in O).                           \tag{6}
$$
For this and for Hessian comparisons use local completion by folding in each coordinate as in [the weighted classical argument](WILSON_SYM27_CLASSICAL_LOCAL.md#31-local-completion-and-stationary-fields). On a globally regular completion the gradient vanishes. The local errors and the differentiated tails are exponential by the stationary word formulas, including the fixed clipping outside their working neighborhoods. One can fold a cube on the periodic cover, independently of its relation to the periods. The gradient is a local periodized sum, so it has no separate winding contribution in (6). When $\Gamma'$ is empty the identity is exact.

There is a uniform $h_0>0$ with $F_O''(0)\succeq h_0 I$. Here are details of the localization. For globally regular completed data this follows from the pinned comparison in the fixed tree gauge, or (5) of the weighted comparison at weight one and an infinitesimal variation. Cover the torus by all translates of a fixed large cube of side $L$, using normalized indicator multipliers $\chi_j$ with $\sum_j\chi_j^2=1$. For two cells $x,y$,
$$
               \sum_j|\chi_j(x)-\chi_j(y)|^2
                          \le C \min(1,\mathrm{dist}(x,y)/L).
$$
Use periods larger than $10L$. The difference of the Hessian form and the sum on the localized vectors is bounded by $C/L$ times squared norm, by the row bound with distance weight. This follows by substituting $1-\sum_j\chi_j(x)\chi_j(y)$ equal to half the displayed sum. For a cube meeting $O$, complete an enlarged regular cube about a point of $O$ in it, with distance to its boundary at least $L$ throughout the test cube. Increase the minimum distance of $O$ from $\Gamma'$ accordingly. The completed form on that cube differs by at most $Ce^{-cL}$ in operator norm, using the differentiated tails and summing over the sites, with reduced exponent. Thus each localized form has the required positive bound. Take $L$ large first and the fixed excluded radius larger still. The indicator argument treats arbitrary holes in $O$ by extending the tested vectors by zero.

For definiteness define $J(V)$ on a marked state by taking a reference $O_0$ deleting the fixed collar of every box where $V$ actually violates the unmarked threshold, with sufficient extra width for the preceding argument. Use $D(\widehat U_i(V))$ on all sites and compute the determinant and $Q_l$ on $O_0$ with $F_{O_0},G_{O_0}$. Use the full set for regular $V$. The same argument applies with the violating bases themselves as the exceptional set in (5)–(6), so this definition only uses $V$. Enlarge collars later so all $O$ used below are subsets of $O_0$. By [(7) of the real Laplace estimate](WILSON_SYM27_REAL_LAPLACE.md#5-locality-and-changes-in-the-input-data), the difference of the coefficient sums on $O_0$ and $O$ is at most $C_P|O_0\setminus O|$, in cells. A quadratic subtraction $\sum_{h\in O} z_h|X_h|^2$ from $F_O$ at sufficiently small nonnegative supremum increases the possible discrepancy by at most $C_P\sum_h z_h$.

For a cover prescription use the anchored graph sums and diagonal log integral on regular completions, extended by local expressions agreeing with those densities up to exponential tails in the distance to a violation. Uniform boundedness near such violations suffices. The comparison costs $C_P|\Gamma'|+C_P M e^{-c_P m}$ by §5 of the real Laplace estimate. Reassigning a density to a different anchor is allowed if the signed transfers have bounded exponential tails and the **sum** is preserved, or if their net error outside the deleted neighborhood is bounded by the same cost. Mere agreement of flat Hessians is insufficient.


## 4. Comparing across an artificial cut

Split the integral according to the exact set $T$ of free links with $|X_h|\ge r$. Define the exceptional cells
$$
              D_*=\pi\Gamma\ \cup\ \Gamma'\ \cup\ \pi T ,
     \qquad m_* = |\Gamma|+|\Gamma'|+|T| .
$$
If $D_*$ is empty take the entire domain as exterior, with no errors from the cut. Otherwise, for a fixed sufficiently large $j$, let $I_j$ consist of the cells at distance at most $j$ from $D_*$, $O_j$ its complement. Write $X^I$ for $X$ on $I_j$ and zero elsewhere, and similarly $X^O$. We suppress $j$ in these two assignments. The number of cells of $I_j$ is at most $C(j+1)^4 m_*$. The exterior may be empty.

**The cut preserves the hypotheses of (4).** Suppose the original transition is admissible. Keep $V$ fixed while changing from $X$ to $X^I$. In the fixed-size neighborhoods of the old centers all decisions about holding, clearing and merging are identical, as are the needed links and gauge transports. The potentially changed input sites and pins are beyond the fixed decision and repair collars. Throughout their enlarged stencils, $|X_h|\le r$ before the change, all changed components remain below $r$, and (5) puts the amplitudes and pins below $\tau_*$ afterwards. In particular no large pin is created or removed there. The test on the output amplitudes uses the unchanged $V$. Thus the output marks are unchanged, and the relaxed input test suffices for (4) on $X^I$. This does not assert that a cut history would itself be generated with those input marks by the preceding transition.

**Energy difference.** For $O=O_j$, $I=I_j$, on this admissible set,
$$
 \begin{aligned}
 \Delta(X)-\Delta(X^I)\ \ge\ 
  F_O(X_O)&-C\!\!\sum_{\substack{h\in I,\ l\in O}}
                  e^{-a\,\mathrm{dist}(\pi h,\pi l)} |X_h||X_l|\\
            &-C e^{-a j} (|\Gamma|+|\Gamma'|) . 
 \end{aligned}                                                       \tag{7}
$$
Here $a>0$ can depend on the fixed profiles in the marked comparison. We detail why no bulk subtraction is present.

* The incoming mark cost is constant for this difference. Replacing the remaining incoming density by $A_i^{\rm ext}$ costs at most $C e^{-a j}|\Gamma|$ in the difference. In fact the masked price deficiency is multiplied by the taper of (8) in the weighted comparison, or supported in the fixed boxes. The omitted change of the extended density due to the exterior is bounded by the exponential derivative tail summed over the changed sites. Convolving the two tails and summing over the exterior gives the claim. For the pin difference every varying stencil uses the original rule, since all repairs are far inside.
* For the ordinary action take the difference of the change in the $O$ coordinates with $X_I$ fixed at its actual value and the change with $X_I=0$. The mixed difference involves one slot in each set. For the clipped input the second derivative sums are exponentially bounded globally, including along real radial paths through arbitrary interior links. For any pin meeting both sets all links in the stencil are in the small region at the cut, since the cut is well separated from $T,\Gamma,\Gamma'$. It is smooth with bounded derivatives along both changes. All other pins have zero mixed difference, even if singular. Integrating the two derivatives gives precisely the first error in (7). Finally (6) controls the linear term when using $F_O$ in place of the uncentered change at zero.
* No interpolation of mark indicators or of the clearing rule during this double difference is required. They were fixed before passing to the ordinary expression for the difference.

For the correction $D$ use the simpler estimate
$$
                  |D(U(X))-D(U(X^O))|\le C |I_j|
                                                                         \tag{8}
$$
in cells, by the absolute derivative sums on the real compact group. No factor $b$ multiplies this term.

## 5. Averaging the cuts before exponentiating

Fix $j_0$ larger than all the necessary collars, and average (7) over $j_0,\ldots,j_0+K-1$. The two cells of a pair are separated by at most $\mathrm{dist}(\pi h,\pi l)$ of these cuts. With $2|X_h||X_l|\le |X_h|^2+|X_l|^2$, the averaged pair error is at most
$$
     \sum_h z_h|X_h|^2,\qquad
              0\le z_h\le C/K,\qquad
              \sum_h z_h\le C_{j_0,K} m_* .                           \tag{9}
$$
For the supremum sum the exponential times the distance over the second slot. For the total sum use the bound on $|I_j|$ for each cut and the exponential row sum. The numbers $z_h$ can be chosen from the sets alone, with no dependence on the values of $X$ within this part of the integral.

Use (4) on each $X^I$ and choose $j_0$ so that the last error of (7) uses at most $\epsilon/4$ per mark. Choose $K$ sufficiently large that $z_h\le\epsilon/4$ and the small Hessian perturbation in §3 is allowed. Averaging gives
$$
 \begin{aligned}
 \Delta(X)\ge &\ c_2 m_*\\
    &+\frac1K\sum_j\left\{
       c_2\sum_{h\in I_j}|X_h|^2 + F_{O_j}(X_{O_j})
                   -\sum_{h\in O_j} z_h|X_h|^2\right\}.               \tag{10}
 \end{aligned}
$$
Indeed every large coordinate in $T$ is always in $I_j$ and costs at least $r^2$, so one can take $c_2>0$ smaller than a fixed multiple of $\epsilon\min(1,r^2)$. The interior shares of the common penalty (9) have been absorbed by the interior coercivity. All constants from now on can depend on the fixed $j_0,K$.

For the Boltzmann factor use convexity of the exponential to bound the exponential of the average by the average of exponentials. This order matters. A large quadratic allowance on the boundary of a *single* cut need not leave the exterior Hessian positive.

## 6. Integrating and summing

Factor out $\exp[-b\mathcal B_{i+1}(V,\Gamma')-c_2 b m_*]$. In each term from (10), replace the order-one correction using (8), at cost $\exp(C_P m_*)$. For the upper bound one can now drop all indicators, retaining $|X_h|<r$ on the exterior. Only at this stage are the domains enlarged. The interior integrations over the actual tree coordinates are at most $(C b^{-3/2})^{49 |I_j|}$ by the radial bound on probability Haar. The exterior integral includes the constant $\exp[-D(\widehat U_i(V))]$ once, and the remaining log integral is (2) of [the real expansion](WILSON_SYM27_REAL_LAPLACE.md), with the allowed perturbation $z_h$ of the quadratic form. Combine the interior and exterior powers at each free link. Use (9) and §3 to compare all determinant and higher terms with $J(V)$. The discrepancy, including the logarithm of the interior constants relative to the Gaussian ones, is at most $C_P m_*+C_P M b^{-P}$. This also works with empty exterior.

The pin normalization is exact and independent of the field, since the discrete marks are deterministic given both fields. After combining all powers the contribution with a fixed $T$ is at most
$$
        \mathcal N_b\exp[-b\mathcal B_{i+1}(V,\Gamma')-J(V)
                         -c_2 b m_*+C_P m_*+C_P M b^{-P}] .
$$
Take $b$ large enough to absorb the linear charge in $m_*$. The sum over all $T$ costs at most $(1+e^{-c b})^{49M}$, absorbed into the last error in (2). The optional cover change in §3 is paid from the same mark reserve and the stated winding error. This proves (2). Summing over unknown input marks at a subsequent use costs at most $(1+e^{-c b})^{16M}$. In the empty-mask regular tube all fields use the ordinary action, its constant part is exactly stationary, and no artificial cut or Hessian change is needed. The two-sided real Laplace estimate on that tube gives (3).

The comparison admits signed input errors by applying (2) to an absolute upper envelope. No assumption of smallness of the *total* number of defects in (2) is used. The errors are still proportional to volume at fixed Taylor order. For iteration one must additionally control the evolution of (1), including the marginal coefficient, the size of the other interactions and the difference between their extensions and the specified $J$ on rough states.

