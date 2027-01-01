# Integrating a connected insertion against the compact reference

23 December 2026 · Proof for review · [Compact reference](WILSON_SYM27_COMPACT_REFERENCE.md) · [Action in one region](WILSON_SYM27_COMPONENT_ENERGY.md) · [Relative comparison](WILSON_SYM27_LOCAL_SAMPLING.md) · [Quiet test](WILSON_SYM27_QUIET_TEST.md)

## 1. Scope

One aim of the marked construction is to retain the effects of excursions with probabilities of order $e^{-cb}$, where $c$ may be very small, while making the **separation error** of order $e^{-D b}$ per site, with $D$ prescribed. This note gives the integral estimate for a single connected term. It assumes the analytic results in the linked notes. The combinatorics of iterating it are separate.

Use the one-step parameters, actual masks and compact splitting of those notes. Take $D>0$ fixed, $N=\lceil C_D b\rceil$ with the coefficient sufficiently large. Assume all relevant periods exceed a sufficiently large fixed multiple of $N$. Write $U$ for the physical input, $V$ for the fixed output and $T$ for the choice of large-angle pieces in the split. On $h\notin T$ use $U_h=\exp(tY_h)\bar U_h$, $t=b^{-1/2}$, with the approximate center $\bar U$. On $h\in T$ keep the physical link as a separate variable and use the dummy vector as in §1 of the compact proof. The tree links always have their fixed values. Tree gauges have unit integral on gauge-invariant expressions. Use the cutoff $r$ small enough that (3) of the quiet test holds for every compact coordinate including the center approximation. Set
$$
 L_i=b_i\mathcal B_i+D_i^{\rm ext}+\sum f_i^\#,\qquad
 A=\pi\Gamma\cup\Gamma'\cup\pi T,\qquad
 n=|\Gamma|+|\Gamma'|+|T|.
$$
The actual $I_i(U,\Gamma)$ is imposed separately. Other insertions in this note are bounded nonnegative functions of the physical input and the discrete choices. They can be discontinuous.

## 2. Taking out the same reference on every summand

Use (6) of [the compact calculation](WILSON_SYM27_COMPACT_REFERENCE.md#4-a-reference-with-a-specified-output-mask), writing $\mu_O$ for the normalized vector law. Use $D^N$, $A^N$, $\mathcal B^N$ and $F^{\#,N}=\sum f^{\#,N}_{i,y}$ for the finite-range versions. In this paragraph write $\Delta^N$ for
$$
                \mathcal B_i^N(U,\Gamma)+\alpha W(U,\Gamma,V)
                                      -\mathcal B_{i+1}^N(V,\Gamma').
$$
$W$ uses the actual repaired pin rule. With the compact $F_O$, $U^O$ and $F_f^O$ put
$$
 \begin{split}
 H_T={}&\Delta^N-F_O(tY_O),\\
 \Xi={}& bH_T+D^N(U)-D^N(U^O)+F^{\#,N}(U)-F_f^O(Y)\\
      &+\sum_{h\in O}\log J(tY_h)-\sum_{h\notin T}\log J(tY_h)
          +\tfrac12\sum_{h\in T}|Y_h|^2-\tfrac12\sum_{h\notin O}|Y_h|^2.
                                                                    \tag{1}
 \end{split}
$$
Let $p_{\Gamma,\Gamma'}$ denote the remaining transition decisions, with the exterior factor $I_{i+1}$ stripped off as in §3 of the quiet test. This factor includes the probability of the needed bits. The contribution of the fixed choices to the pushforward of $I_i e^{-L_i}$ is
$$
 \begin{split}
  &\mathcal N_b e^{-M(c_i+d_i^{\rm rem})-L_{i+1}}
      I_{i+1}(V,\Gamma') e^{-E_{\rm norm}}\\
  &\quad\cdot
    \int\mu_O(dY)
        \prod_{h\in T}\left\{h_b^{-1}(1-\chi(X_h))\,d\Lambda_b(U_h)\right\}
                     e^{-\Xi} I_i(U,\Gamma)p_{\Gamma,\Gamma'} .       \tag{2}
 \end{split}
$$
Equality here and below allows an overall factor between $\exp(\pm M e^{-Db})$ with the endpoints ordered. Choosing greater precision at the finitely many intermediate replacements pays for their sum. For (2) the only errors are the finite-range replacements in the actions. The formula follows by adding (1) to $\Psi_O$. The terms with dummy vectors then have exactly the independent Gaussian factors, the Haar logarithms are those on $h\notin T$, and $D^N(\bar U)$ restores the missing constant. In particular (7) of the compact calculation enters with **minus** sign. Any additional physical factors simply multiply the integrand.

## 3. Making the readings local

A concrete truncation of (1) is needed since an error in the whole action need not be small at a given base. Let $j_x^N$ be finite signed stationary transfers as in (1) of [the action comparison](WILSON_SYM27_COMPONENT_ENERGY.md#1-the-quantity-to-localize), keeping both incidences of each term. Put
$$
 \begin{split}
 q_x^N&=\sum_{\pi y=x}a_i^N(y;\bar U)+\alpha W_x^{\rm ord}(\bar U,V)
                          -a_{i+1}^N(x;V)+j_x^N,\\
 l_h^N&=\partial_{X_h}\big(A^N+\alpha W^{\rm ord}\big)\big|_{\bar U}
                                                       \quad(h\in O).
 \end{split}
$$
For $H_T$ use the exact algebraic expression
$$
 \begin{split}
   &\sum_x q_x^N+\sum_{h\in O} l_h^N\cdot tY_h\\
   &\quad+ A^N(U)-A^N(U^O)+\alpha(W(U,\Gamma,V)-W^{\rm ord}(U^O,V))\\
   &\quad+(\mathcal B_i^N-A^N)(U,\Gamma)
                          -(\mathcal B_{i+1}^N-A_{i+1}^N)(V,\Gamma').   \tag{3}
 \end{split}
$$
Here the difference $\mathcal B_i^N-A^N$ means subtraction of the ordinary extended action on the same field. At a pin stencil where the center may be singular the two ordinary pin terms cancel exactly, since this stencil misses $O$. Evaluate the remaining actual pin directly. Never replace that pin by an approximation to a polar derivative.

Delete $q_x^N,l_h^N$ at distance greater than $N$ from $\Gamma'$. Indeed each of these is bounded away from the fixed excluded collar by
$$
           C(e^{-c\,d(x,\Gamma')}+e^{-cN})
$$
in its cell, by local completion, the transfer identity and stationarity. This costs at most $C b M e^{-cN}$ in the exponent. The same conclusion holds with no output marks, in which case delete both sums. All other differences in (3) have range $C N$ around $A$. This follows since $U$ and $U^O$ agree except at $T$ and in the excluded cells, the repairs have fixed range, and the truncated tapers vanish beyond their collars. The same argument applies to the $D^N$ and elementary terms in (1). For $F^{\#,N}-F_f^O$, at every more distant base the two fields agree on the full clamping cube of radius $N$ and all faces there are within the regular threshold for this extension. The two evaluations coincide. The extension radius in the auxiliary integral is capped at the same $N$.

Replace $E_{\rm norm}$ by the local functions of (8) of the compact calculation. Their total absolute value near isolated groups is at most $C|\Gamma'|$ counting only those marks in the group. The input invariant and $p_{\Gamma,\Gamma'}$ are identically one off fixed enlargements of $A$ on the given output domain. For the first assertion use (3) of the quiet test and the consequence of $I_{i+1}$ for nearby $Q$. For the second, all changes in repairs and selection are near $\Gamma$, all output birth tests still required after factoring $I_{i+1}$ are near $\Gamma'$, and the pin success probability vanishes elsewhere outside a fixed enlargement of $T$. Decisions involving common random bits are grouped before splitting. Thus all remaining factors in (2) can be taken to read only the specified neighborhoods. The construction still works for $A$ empty, leaving just any additional input factors in the normalized expectation.

Assign each elementary exceptional choice a reading set containing these neighborhoods, with radius a sufficiently large constant times $N$. Any further physical insertion has its own reading set, including all sites used to check discrete compatibility or dependence on the presence of another label. Connect two choices when their sets are at distance at most $R=C'_D b$. The sets include the vector readings. For every component use its union $S$ of reading sets, enlarge by $R$ to $D_S$, and take the law of (6) with only vectors in $D_S$ varying, all others frozen at zero. Include in the data used by this law its full finite-range collar. The geometry is chosen so that a mark outside the component cannot affect this restricted law. For example make the initial exceptional reading radius larger than the range needed by (6) plus the fixed decision collars and increase it again for the margins of the local test. An exterior mark then has distance greater than $R$ **plus this radius** from $S$, even when $D_S$ is used in full. Data $V$ in different enlarged patches may overlap.

The relative comparison (3) of [the marginal argument](WILSON_SYM27_LOCAL_SAMPLING.md) replaces the expectation by the product of the resulting component integrals at cost at most $M e^{-Db}$ in log, increasing $C'_D$ to cover the 49 coordinates per cell. Apply it at fixed values of all additional physical links, then integrate them. Only positivity of the factors and disjointness of the original readings between components are needed. This operation does not factor a signed series. The same argument applies to a sum of all permitted choices.

## 4. An integral bound independent of the size of the reading set

Use $A,\Gamma,\Gamma',T,n$ now **within one component**. Suppose the extra factors are bounded by $u_1,\ldots,u_s$. A component without exceptional choices has bound $\prod u_j$ under its probability integral. For one with $n>0$, its nonnegative integrated weight $z$ obeys
$$
                       z\le e^{-c b n}\prod_j u_j .                   \tag{4}
$$
The constants can be chosen independently of $\lvert D_S\rvert$ and of the size of the original torus. We give the proof because using a constant per cell of $D_S$ would prevent (4) when the collar width grows like $b$.

All subsequent energies can be defined by differences on the finite active set. Constants from freezing exterior vectors in $\Psi_O$ cancel. Use the part $H_A$ of (3) retained in this component after truncation, and let
$$
                       \mathcal F=F_O(tY_O)+H_A .
$$
In the restricted potential $F_O$ uses only the varying vectors with all others zero. Take the fixed successive cut radii $j_0,\ldots,j_0+K-1$ of [the averaged cut argument](WILSON_SYM27_EXCISIONS.md#5-averaging-the-cuts-before-exponentiating) and let $I=I_j=B_j(A)$ in cells. Take $j_0$ beyond the excluded and decision collars. $I$ is inside the active set. All dummy vectors lie in $I$. A superscript $I$ or $E$ on $Y$ means setting respectively all exterior or all interior entries to zero. In $\mathcal F(Y^I)$ keep the separate physical links of $T$ at their given values.

On the allowed event, the localized action inequality gives
$$
        \mathcal F(Y^I)
         \ \ge\ c_0\left(n+\sum_{\pi h\in I}|X_h|^2\right)
                                             -C_{j_0,K}n e^{-cN}.    \tag{5}
$$
Here $X_h$ is the physical displacement, including the actual link at $h\in T$. In detail, with all exterior variations zero, the first two lines of (3) plus $F_O$ give the local $q^N$ sum and the ordinary change in prices from the center to the actual field with repaired pins. All its varying linear terms have been restored, up to $O(n e^{-cN})$. The $q^N$ sum can be extended from $B_N(\Gamma')$ to $B_N(A)$ at the same cost after decreasing the exponent, since there are at most $C(1+N)^4n$ such sites and those added are far from output marks. The last line of (3) gives the tapers for the input and output with the correct signs. Combining the terms gives (2) of the regional proof with $L=N$, up to its §5 errors, absorbing polynomial factors in a smaller exponent. Its hypotheses hold on the required enlargement by the exceptional reading convention and the quiet test. In particular changing the exterior links of the cut to stationary values does not change the tests near the core, and beyond those tests the relaxed bounds suffice. The result holds with $r_1$ smaller than $r/2$. No remote part of a background free energy has been approximated in (5).

The cut difference satisfies
$$
 \begin{split}
  \mathcal F(Y)-\mathcal F(Y^I)\ \ge\ 
       F_O(tY^E_O)
       -C\sum_{\pi h\in I,\ \pi l\notin I}
                  e^{-a d(\pi h,\pi l)}|X_h|\,|tY_l|
       -C n e^{-a j}.                                                 \tag{6}
 \end{split}
$$
To verify it, restore (3) only in the differences involving the exterior variables. All varying pins use the ordinary rule. A pin doubly varied across the cut has all stencil links in the small regular region even along the comparison paths, and pins in the core have no exterior variation. The mixed difference from the ordinary $A^N$ is obtained by integrating one derivative on each side of the cut, using its global second derivative rows. In forming this difference the interior endpoint is the physical input, including the links of $T$ and the excluded cells. In particular no dummy coordinate occurs in the mixed term. The restored exterior linear coefficients cost $C n e^{-a j}$ by their bound in §3 and the cutoff at $N$. The input taper costs the same by convolving its exponential tail with the derivative rows of $a_i^N$ to reach the exterior. On the fixed boxes and the output there is no changing mark term. These are exactly the terms of (6). The constants in this estimate are independent of $j,K,N$ once $j$ exceeds the fixed collars and $N$ is sufficiently large for the chosen cuts.

Average over the cuts, using $2uv\le u^2+v^2$. The coefficient $z_h^*$ of the common quadratic loss is at most $C/K$ and $\sum_h z_h^*\le C_{j_0,K} n$. For the first bound at most $d(\pi h,\pi l)$ cuts separate a pair. For the second use the exponential rows and the number of cells in the interior. First choose $j_0$ so the last error of (6) consumes less than a quarter of the reserve in (5). Choose $K$ large enough to absorb the interior share of $z_h^*$ and keep the exterior Hessian positive. For sufficiently large $N$ this proves
$$
       b\mathcal F\ge c_2 b n+
         \frac1K\sum_j\left[
           c_2\sum_{\pi h\in I_j,\ h\notin T}|Y_h|^2
             +b F_O(tY^{E_j}_O)
             -\sum_{\pi h\notin I_j}z_h^*|Y_h|^2\right].              \tag{7}
$$
Constants in (5) before its small error can be chosen before $j_0,K$ as in the regional comparison.

For the other terms in $\Psi_O+\Xi_A$, compare to their values in $\Psi_O(Y^{E_j})$ for each cut. The $D^N$ correction costs $C_{j_0,K}n$ by changing the physical links in $I_j$ to their centers, using the derivative rows. For the tilt, the change from $F_f^O(Y)$ to $F_f^O(Y^{E_j})$ alone costs this amount by the same summed rows on the fixed clamped cubes. The actual minus auxiliary tilt in this component costs at most $C n$. Indeed at distance $u$ from $A$, beyond the fixed collars, both clamped fields have an identical quiet cube of radius at least $c\min(u,N)$ up to fixed rounding. Hence their values differ by $C e^{-c'\min(u,N)}$ by the consecutive clamp estimate. Within a fixed collar use the bounded values. Sum only over the retained bases within $C N$ of $A$. This argument never differentiates the chosen maximal cube. The same reasoning with omitted exterior constants applies when $D_S$ is not the complete lattice. Haar costs $-\log J$ on non-$T$ interior links are nonnegative. The dummy factors contribute $|Y_h|^2/2$ on $T$. Combining with (7) gives
$$
 \Psi_O(Y)+\Xi_A\ge c_2 b n-C_{j_0,K} n+
  \frac1K\sum_j\left[\Psi_O(Y^{E_j})
        +c_3\sum_{\pi h\in I_j}|Y_h|^2
             -\sum_{\pi h\notin I_j}z_h^*|Y_h|^2\right]              \tag{8}
$$
for fixed $c_3>0$, with any common frozen constants retained on both sides. This inequality holds on the allowed events. The local normalization errors in (8) of the compact calculation add at most $C|\Gamma'|$ to its price loss.

For each individual bracket of (8) the integral with the product compact factors divided by the reference integral is at most $\exp(C_{j_0,K} n)$. Interpolate the regular potentials on the full product with these same factors. The restricted exterior Hessian is a principal submatrix at the interior origin. The other endpoint has independent interior Gaussians and the uniformly small exterior allowance. Both endpoints and their segment obey the hypotheses of §2 of the compact calculation. The potential difference in expectation along the segment costs $C$ per interior coordinate, by changing them to zero, integrating gradients along the coordinate segment, and using the absolute Hessian rows, gradient at zero and uniform second moments. The allowance costs $C\sum z_h^*$. Integrating the derivative of the log integral proves the ratio estimate. It is essential that the comparison here changes only the interior and the small allowance.

By convexity use the average of the exponentials on the right of (8) as an upper bound. At this point discard the event restrictions, and integrate each additional physical link at cost at most $C b^{3/2}/h_b$. The products of the $u_j$ remain. The logarithmic losses $C_{j_0,K}n+O(n\log b)$ are absorbed into the reserve for large $b$, proving (4). In particular the bound holds for a large component even if its reading set wraps around a period.

## 5. A free component as a function of the prescribed links

A **free** component is one with no prescribed output center. We state the smoothness estimate for sets with at most $C b^p$ sites in $D_S$ for fixed $C,p$, and a bounded number of exceptional choices and additional factors. Write $\overline z$ for the following extension of its weight to all prescribed fields in a local patch.

Use the restricted reference with no excluded cells, keeping all outside vectors zero. Compute the no-output-center decisions, with the output invariant already removed, and omit checks of the exterior output curvature test. Require that all retained centers be absent and that all the necessary random bits fail. For a free component there are no inherited boxes at the output. With the extra factors removed this is a function of $U$ alone times a product of smooth failure probabilities at fixed $U$. Use the genuinely local expressions in §3, with the $q,l$ sums deleted and with no normalization charge. Multiply by the product of smooth test cutoffs of §4 of [the quiet test](WILSON_SYM27_QUIET_TEST.md#4-the-energy-and-the-smooth-extension-of-a-free-event) on the needed patch of $V$, including the full finite-range and pivot collars about $D_S$. Use zero outside its support. More precisely choose the outer cutoff at a slightly smaller relaxed radius than the margin used to define the reference, so the integrals are defined on an open neighborhood of the support. The same conditional compact law is defined there by the regular pivot comparison on every cube, with outside vectors fixed. One can omit all terms involving only frozen variables from the normalized integrals. The cutoff is one wherever the original calculation needs the free component separated from the output marks. This requires the exceptional readings at each output center to extend beyond the reference data radius by the fixed test collar, as in §3. Near output marks the component will either be joined to their term or excluded from this free sum.

Suppose the extra factors and any discrete tests supplied by them are bounded measurable functions of physical $U$ and their input labels with **no explicit $V$ dependence**. Their readings must be included in $S$. On this extension, for any ordered external tuple of length at most three,
$$
     \sup_V |D^j_{\boldsymbol l}\overline z(V)|
              \le C' b^{p'} e^{-c b n}\prod_j u_j ,
               \qquad 0\le j\le3 .                                  \tag{9}
$$
Here $c$ can be reduced from (4). In the absence of exceptional choices use $n=0$. The exponent $p'$ can depend on the fixed size and derivative specifications. The extension is $C^3$ and gauge invariant if the input factors are. In (9) choices with no output centers but some input marks can have highly nonsmooth input weights.

For the proof, in the numerator pass on **all non-dummy active coordinates** to the physical links $U$. At fixed $U$ never differentiate the old tests, the choice of repairs, the ordering of marks, or any of the extra factors. Every such reading is strictly inside the active set. The rough $F^{\#,N}$ terms that occur in the insertion are also fixed on their entire reading sets. The smooth parts of the reference use only prescribed clamping radii and smooth link formulas in their domains. On the compact piece the inverse chart $Y=t^{-1}\log(U\bar U^{-1})$ and the Jacobian have derivatives of each required order bounded by powers of $b$. The moving boundary has a smooth zero extension because $\chi$ is flat there. At $T$ the physical Haar variable is already used and its large-piece cutoff is smooth on the group, identically one near the cut locus. The actual pin center is fixed as a function of the input, even on the singular set. All its dependence on $V$ in the pin price and success probabilities is smooth. Every other differentiated regular factor of the potential, including the terms with the frozen exterior, costs at most a polynomial in $b$ and the patch size by the finite-range rows and the first four bounds on the high regular tilt. In the denominator use the original $Y$ coordinates. Its log derivatives through order three are bounded by the same type of polynomial by the normalized derivative formulas. Additive constants on the frozen complement are omitted in both integrals.

For clarity, derivatives that hit zero or tiny factors require absolute estimates. Derivatives of the outer test cutoff vanish off its relaxed set. A differentiated failure probability vanishes when the incident pin exceeds the upper threshold, while on its support the small-pin condition needed in (5) remains true. The differentiated large-piece factor is bounded and supported on $|X_h|\ge r/2$. Drop those differentiated factors **after** imposing their support conditions for (8). For a differentiated compact factor on the small piece divide by $\chi$ on the interior. The multiplier is a fixed polynomial in derivatives of $\theta$ and in chart derivatives. Its moments under each comparison law in (8) are bounded by a polynomial in $b$ by (2) of the compact proof and Hölder. When applying (8) after differentiation, change the measure back to $Y$ for just this estimate. Only finitely many specified compact factors have been differentiated in any term. These observations also justify passing derivatives under the original physical integral. At fixed finite patch and $b$, before any division by a cutoff, all transformed smooth factors and derivatives admit finite bounds, the old physical functions are bounded, and compact supports can be enlarged slightly within the charts. The boundary terms vanish. This proves (9) by the same integration as (4). If there is no exceptional choice the argument uses the compact law directly without any cuts.

All transformations and cutoffs respect site gauges by the rooted covariance of the center, the radial compact factors, and the use of physical Haar measures. Setting a vector to zero respects the induced adjoint rotations. The finite readings and all enlarged sets can be chosen by translation-covariant rules. If the patch embeds in a torus, a lift of it computes exactly the same extended component function by using the same local rules. Thus (9) supplies local smooth functions on the cover for the small free components. No assertion is made that the surviving marked weights are themselves differentiable.

## 6. What has to be iterated

The relative error in separating the positive integrals can be made arbitrarily small at exponential order by increasing the collar coefficient. The actual insertion size in (4) has a fixed exponent determined by the energy estimates. Discarding the free components by this latter estimate alone leaves an extensive error with that small exponent. Their pressure must instead enter the smooth calculation, while their exclusions against the surviving components must enter the next marked state.
