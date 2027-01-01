# A finite-spatial-volume gap estimate by joining two long time circles

23 December 2026 · Research proof for review · [Spatial winding calculation](WILSON_SYM27_CYLINDER.md) · [Marked flow](WILSON_SYM27_MARKED_FLOW.md) · [Weak-box comparison in the companion project](../yang_mills_mass_gap/circle/plaquette_gap_20261211/physical/bare/README.md)

## 1. Result and scope

Write $\gamma_B(n)$ for the log gap per time step of the original gauge-invariant $SU(2)$ Wilson transfer on a periodic spatial cube of side $n$, with coefficient $B$ multiplying $\sum_p(1-\operatorname{Re}U_p)$. Include every electric sector. Let $k$ be a number of dyadic steps satisfying the large-parameter conditions of [the cylinder reduction](WILSON_SYM27_CYLINDER.md#1-why-the-remaining-error-matters), with terminal parameter $b=b_k$. Take
$$
    (\log b)^2\le m\le3(\log b)^2,\qquad n=2^k m,\qquad
      0<\eta<1/2,\qquad T=\lceil e^{b^{1/2+\eta}}\rceil,\quad s=2^k T.
$$
The following proposed conclusion is **conditional on (2) of that reduction** and the local bounds specified in §2. It includes arbitrary running depths, assuming those estimates uniformly.
$$
 \boxed{\displaystyle
 \log\frac{Z_B(n,n,n,s)^2}{Z_B(n,n,n,2s)}=o(1),\qquad
              \gamma_B(n)\ \ge\ \frac{1}{2^k T}
                       \quad\text{for sufficiently large } b .}       \tag{1}
$$
The limit is $b\to\infty$ at fixed $\eta$, uniform in earlier $B,k$. One can instead take $b$ in a fixed bounded interval above a sufficiently large threshold. This gives a uniform positive lower bound in units of $2^k$ ticks on these spatial boxes. For a run down to a fixed threshold, $\log n=(3\pi^2/11)B+O_P(1+\log B)$ under the running estimates. This touches the leading exponential order of the expected refinement.

The spatial restriction is substantial. At a fixed bare coefficient this calculation does not propagate to all larger spatial cubes. Also the units $2^k$ have not been matched to the scale of separately constructed continuum fields. There is no infinite-volume mass-gap theorem in (1).

The argument uses a switch in the original partition ratio. We do not assume reflection positivity or a finite-memory transfer matrix for the terminal action.

## 2. Estimates on the terminal action

Use times $l$ modulo $t$, with $t=T$ or $2T$, and let $w_t$ denote the nonnegative weight
$$
 I_k(V,\Gamma)\exp\left[-\sum_l(b B_l+R_l)\right],
       \qquad F_l=\sum_{p:\,\mathrm{base\ time}=l} e_p(V)^2+|\Gamma_l|.
$$
Here $B_l$ sums the site densities of $\mathcal B_k$, including its mark prices, and $R_l$ the extensions of $D_k,f_k,h_k$ on this slice as in (2) of the cylinder calculation. The symbol $B_l$ in this section is a slice energy. The measure is product probability Haar and counting measure. Use the same lifted prescriptions on either circle. With constants uniform in $b,m,t,k$, on admissible configurations we have
$$
 \begin{gathered}
   0\le B_l\le C\sum_u e^{-a d(l,u)} F_u,\qquad |R_l|\le C m^3,\\
   \sum_{l\in J} F_l\le C\sum_{l\in J^{+r_0}} B_l                      \tag{2}
 \end{gathered}
$$
for any set of times $J$ and a fixed $r_0$. The superscript indicates a collar. The upper estimate follows by summing the site price bound (4) and taper formula (8) of [the blended comparison](WILSON_SYM27_BLENDED.md#3-the-action-and-the-change-of-clearing-test). The curvature price outside the boxes controls every such face at its own site. Inside, each face has bounded price and the mark supplying its box pays for at most a fixed number of faces. This proves the other estimate, including $|\Gamma_l|$.

If the links and marks in two lifted time intervals of radius $d$ about corresponding times agree, then, even between the two periods,
$$
               |\Delta B_l|+|\Delta R_l|\le C m^3 e^{-a d}.           \tag{3}
$$
For the leading action use the charged path tails, the distance taper and the fixed neighbor cutoff. For $D_k$ use its absolute path norm. For $f_k^\#$ the two maximal-cube tests either stop inside the common region with the same result, or agree up to the spatial tail by the consecutive-clamp comparison. For $h_k^\#$ use (9) of the cylinder calculation. The exponent can be decreased a fixed number of times. The discrete invariant $I_k$ has fixed reading radius on all these systems. For some fixed $\epsilon_0>0$ it holds without marks locally whenever all the nearby amplitudes are below $2\epsilon_0$, by (2)–(5) of [the quiet test](WILSON_SYM27_QUIET_TEST.md#2-a-test-using-finitely-many-virtual-refinements). Choose $\epsilon_0$ also small enough for all common regular margins. In particular
$$
       Z_t^{\rm r}=\int_{\max e\le\epsilon_0} w_t(V,\varnothing)\,dV
$$
is the regular integral with the full stationary action and the three corrections including $h_k$. It is invariant under time translations.

We use $\ell=\lceil A\log b\rceil$ with $A$ sufficiently large for all intervals below. Whenever data change only in one time interval, the sum of the absolute action changes at distance at least $\ell$ from it is at most $C b m^3 e^{-a\ell}$ by (3) and a geometric sum from the endpoints. We will also use this estimate with $\ell/3$ in place of $\ell$. Take $A$ large enough that both bounds tend to zero. There is no multiplier $t$ here.

## 3. Constructing bridges of small action

A fixed spatial slice with maximum spatial face amplitude at most $u$ can be approximated by a flat slice within link chord $C\,\mathrm{poly}(m)\sqrt u$, for the small $u$ used below. The following elementary proof is related to [the commuting-holonomy chart, §2](../yang_mills_mass_gap/circle/plaquette_gap_20261211/physical/flat.md). Gauge along ordered coordinate paths from a root in an unwrapped fundamental cube. A nonwrapping edge now differs from identity by at most $C m^2 u$, and a wrapping edge from the corresponding based straight winding by at most this much. Sort each path with one extra edge into the chosen order, using the full winding first on a wrap. Each elementary swap is bounded by a face chord, and at most $C m^2$ swaps suffice. The commutator of any two of the three based windings differs from one by at most $C m^2 u$ by the rectangular filling on the cover.

For unit quaternions the chord between the two product orders is twice the cross-product length of their imaginary vectors. If the largest imaginary length is $\le C m\sqrt u$, round to central elements. Otherwise project all imaginary vectors onto the line of the largest. The perpendicular errors are $O(m\sqrt u)$ by the cross-product bounds. Normalize the resulting quaternions in that complex plane. This gives three commuting windings close to the old ones. Identity on nonwrapping edges and these windings on wrapping edges is flat. The estimate in the original frame follows by undoing the gauge. The frame and approximations can be chosen measurably by fixed tie-breaking and by a fixed axis for central triples.

Take a time interval with two prescribed spatial endpoint slices and at least $L=\lceil\sqrt b\rceil$ steps. All intermediate spatial links and the time links between endpoints can be replaced. The following construction applies if the endpoints have spatial amplitudes at most $u$ with $\mathrm{poly}(m)\sqrt u=o(1)$.

* In the first step move to the approximating flat field. Use temporal links realizing the change to its chosen frame. Each temporal face has chord at most $C\,\mathrm{poly}(m)\sqrt u$, by comparing the transported spatial links. Keep the prescribed exterior spatial slice unchanged.
* In at most $\lfloor L/5\rfloor$ additional steps interpolate the three commuting angles linearly to zero along their common axis, using angles in $[-\pi,\pi]$. In this frame use identity temporal links. Every spatial face stays flat and every temporal chord is at most $C/L$. Do the reverse construction at the other endpoint. Between these parts all fields can equal identity.
* Around each chosen replacement link allow a full Haar cap of chord radius $b^{-10}$. This changes any face chord by at most $4b^{-10}$. Use no marks at replaced sites.

Write $q$ for the number of steps. The product of cap probabilities is at least $\exp(-C m^3 q\log b)$, since each small cap has probability at least a constant times the cube of its radius. The squared amplitudes in the interval including the endpoint spatial faces sum to at most
$$
                     C\,\mathrm{poly}(m)(u+L^{-1}+q b^{-20}).         \tag{4}
$$
Here and below a polynomial in $m$ can change from line to line. All powers are fixed and $m=O((\log b)^2)$. One can see (4) directly by summing the two squared jumps, the $O(L)$ steps of squared changes $O(L^{-2})$, and the perturbation of all the faces. The maximum amplitude on the bridge tends to zero, independently of $q$. The two frames at the ends need not agree since the intervening slice can have identity links. The construction uses no interpolation of the gauge transformation itself through a costly spatial curvature.

## 4. Removing marks and fixed-size violations on a long cylinder

Let $Z_t^+=\sum_\Gamma\int w_t$. We claim
$$
                         Z_t^+\le(1+o(1))Z_t^{\rm r}.                 \tag{5}
$$
The elementary comparison with a lower bound on the entire integral by caps is too expensive when $t$ is exponential. Instead compare intervals with their given exterior fixed.

Partition the time circle into consecutive slabs of lengths between $L$ and $2L$, merging a final remainder with the previous slab. Call a slab good if its total $F_l$ is at most $b^{-1/3}$. A mark or a face larger than $\epsilon_0$ must be in a bad slab for large $b$. Consider a maximal run of $d\ge1$ consecutive bad slabs containing at least one such violation. If there is a good slab outside the run choose endpoints inside the adjacent good slabs at distance $\lfloor L/3\rfloor$ from the run, up to one time of rounding. If there is only one good slab choose the two ends in that same slab, leaving at least $L/3-O(1)$ times on the untouched side. The changed interval of length $q\le C(d+1)L$ contains the full run with room for the fixed collars in (2). It has untouched exterior guards of width $3\ell$ inside the good slabs.

Hold the exterior, including the endpoint spatial links and endpoint marks, fixed. For any exterior extendible to the event, the guards and endpoints have no marks and each of their exterior faces is at most $b^{-1/6}$ in amplitude. The conditions used on the guards involve only faces wholly in the exterior, including the spatial endpoint faces. All old possible violations of the invariant at a distance greater than its reading radius are unchanged. Replacing the entire open interval as in §3, including all crossing time links, gives admissible configurations. Every changed neighborhood in which a test could be affected is now quiet by (4) and the guards. New mark decisions are not imposed at the terminal level, only its invariant.

Compare any old member of the event to any such replacement at the same exterior. The original leading price on the interval enlarged by $\ell$ is at least
$$
                        c b(\epsilon_0^2+d b^{-1/3})
$$
by (2), taking half the available price for the bad count and half for the violation. The new leading price there costs at most
$$
          C\,\mathrm{poly}(m)b\big(b^{-1/6}+L^{-1}
                      +q b^{-20}+b^{-1/3}+e^{-a'\ell}\big)
$$
by (2), (4) and the good exterior guards. In summing the exponential convolution, sites beyond the extra guard give only a geometric tail from the endpoints, with $F_l\le C m^3$. The correction change inside the enlarged interval is at most $C m^3(q+\ell)$ by the value bound. Outside the enlarged interval use (3). Count possible original marks inside by $2^{C m^3 q}$ and use probability Haar for all original variables. Including the price of the new caps, all losses are
$$
            o(b)+O\big(d\,\mathrm{poly}(m)L\log b\big)
                         =o(b)+o(d b^{2/3}).                          \tag{6}
$$
The first term can absorb a jump of order $b^{5/6}$ times a polynomial in $m$. The term proportional to the length is paid from every bad slab. The resulting conditional integral of the event is bounded by $e^{-c'b-c'd b^{2/3}}$ times the unrestricted conditional integral, for some $c'>0$. This is just a comparison of two integrals at fixed exterior. The replacement need not be injective. If every slab is bad replace the whole ring by identity caps and no marks. The same estimate follows by (2) and the circle-wide cap cost with no endpoints.

There are at most $C t^2$ choices of the run and endpoints with the fixed convention. Integrating and taking the union proves (5) since $\log t=o(b)$. These estimates apply to the same weight on the right and left of the conditional comparison, including its $h_k^\#$ extension. In particular they do not require knowing the exact probability of a specific nonempty terminal mask under $\nu_k$.

## 5. Many opportunities to join the two circles

Use the normalized regular weight at $t=T$ independently twice. On a single copy, (2) and a lower bound on $Z_T^{\rm r}$ from a cap of chord $c/\sqrt b$ on every link give
$$
      \mathbb P\{\textstyle\sum_l F_l\ge u\}
          \le \min(1,\exp[C m^3T(1+\log b)-c b u]).
$$
The cap lower bound costs $C m^3T(1+\log b)$ by (2) and lies inside the regular domain. Integrating the tail and using time-translation invariance yields
$$
                  \mathbb E F_l\le C m^3 (1+\log b)/b .               \tag{7}
$$
This is an average estimate on a **specified** slice.

Choose a deterministic list of $J_0\ge cT/L$ disjoint intervals of length $L$ in the two copies at matching times, separated by at least $L$ untouched times and away from time zero. Give each a central strip consisting of all link variables with base time at distance at most $2\ell$ from its midpoint, chosen an integer. A success requires every link in this strip to be within chord $b^{-9}$ of identity in **both** copies. This condition depends only on the strips. Choose exterior guards of width $3\ell$ at the two endpoints in both copies, testing the faces wholly outside the open interval with its connecting time links removed. In particular the spatial endpoint faces are tested. The interval is qualified if the total on these four guards is at most
$$
                           u_*^2=m^3(1+\log b)^3/b.
$$
Equation (7) and Markov's inequality show that the expected fraction of unqualified intervals is $O(1/\log b)$. With probability tending to one at least half are qualified. Qualification is measurable using the common exterior of all intervals.

At a qualified interval fix the complete exterior, possibly including all other interiors. The conditional probability of success is at least
$$
                  p_b=\exp[-C\sqrt b\,(1+\log b)^C]                 \tag{8}
$$
for a suitable fixed $C$. Indeed use the construction (4) at $u=u_*$ with $q=L$ in each copy. For large $b$ there is room for the required central strip strictly in the identity part. The caps are contained in the success event. All faces on the new interval and near its endpoints satisfy the regular cutoff, since the prescribed endpoint faces are included in the guards. In the comparison of actions simply drop the nonnegative **old** leading price inside each enlarged interval. The new one is at most
$$
      C\,\mathrm{poly}(m)b\big(u_*+L^{-1}+L b^{-20}
                                       +u_*^2+e^{-a'\ell}\big).
$$
Use (3) outside the enlargement, the bounded correction inside and the cap cost $C m^3 L\log b$. This proves (8) uniformly over exteriors in the conditional support. The bound is valid at fixed gauges by choosing the temporal links of the bridge in the required frames. The probability that fields directly in the given frame are close to identity is indeed charged in the cap estimate.

Condition first on the common exterior. For any qualified interval the upper bound $1-p_b$ for failure holds given **all** the other interiors. Multiply this bound by the failure indicators of the remaining intervals, take expectations and repeat. Independence of these interiors is unnecessary. Thus the probability of no success on both rings together is bounded by
$$
                O(1/\log b)+(1-p_b)^{\lfloor J_0/2\rfloor}=o(1),      \tag{9}
$$
since $\log T=b^{1/2+\eta}+o(1)$ dominates $\sqrt b$ times every fixed power of $\log b$. We use all strips in the definition of success, including any whose guards were not qualified.

## 6. The switch and its inverse

Regard the $2T$ ring as two consecutive lists of $T$ slices, with the last time link of each list going to the first slice of the other. In the domain of the map the two lists close separately. On the event in (9) of at least one success, take its first successful midpoint $l_*$ in the original deterministic order. Exchange the two lists of variables at **all base times $l_*,\ldots,T-1$**, including the time links based there. Use this new pair of lists for the $2T$ ring. No swap decision is based on the exterior guards.

The two old time adjacencies at the wrap are preserved because the final pieces have been exchanged and the longer circle crosses lists there. Only the adjacencies from $l_*-1$ to $l_*$ are changed. Both ends are in the successful strips. The $\epsilon_0$ cutoff is preserved since every new face there is within $4b^{-9}$ of identity in chord. The success of any tested strip is unchanged under the permutation: the test uses both lists at the same base times. Consequently the first such midpoint can be read from the target with its fixed two lists. Exchange the suffixes again to invert on the image. On each part this is a permutation of the Haar variables. Thus it is injective and volume preserving, with no loss by the number of possible switch times.

For anchors at distance greater than $\ell$ from the two changed adjacencies, match corresponding anchored terms before and after the operation. The lifted fields agree to the distance to a switch, up to a fixed endpoint convention. This statement also holds across the unchanged wraps. By (3) the total cost is at most $C b m^3 e^{-a'\ell}$. For anchors within $\ell$, both old and new fields are close to identity on an interval of radius at least $\ell-O(1)$. By (2) the leading terms at these times cost in total at most
$$
                    C b m^3\ell(b^{-18}+e^{-a'\ell}).
$$
For the corrections, $D_k$ has bounded derivative rows and exponential path tails. The $f_k$ values can be compared to identity by first clamping the quiet neighborhood and then integrating their summed first derivatives along the short arcs from identity. Equivalently lift to the cover and clamp the cube of radius $\ell/2$ about each base, since all spatial links in the strip satisfy the success test. This costs $C m^3\ell(b^{-9}+e^{-a'\ell})$, with identical identity values counted on both sides. For $h_k$ use $C m^3\ell e^{-c m}$ from (2) of the cylinder reduction. These costs tend to zero for (1) of that calculation and sufficiently large $A$. In particular the comparison does not use a bound proportional to $T e^{-c m}$.

We have proved an $o(1)$ change in combined action, uniform on the successful pairs. Integrating the injective map and using (9) gives
$$
                     (1-o(1))(Z_T^{\rm r})^2
                                  \le e^{o(1)} Z_{2T}^{\rm r}.        \tag{10}
$$
This is a one-sided estimate. No converse map on a typical $2T$ ring is needed.

## 7. Transfer back to the actual Wilson law

By the upper and lower envelopes (2) of the cylinder calculation and (5) here, the original Wilson integral at each of $T,2T$ equals $K_k Z_t^{\rm r}\exp(o(1))$, with the corresponding time size in $K_k$. In fact $m^3 t(e^{-c b}+e^{-c t})=o(1)$ at both times. The two $K_k$ factors for $T$ equal the one for $2T$ by linearity of their logarithms, and all the retained spatial-size dependence is inside $Z_t^{\rm r}$. Apply (10).

For the reverse inequality use the original Wilson transfer. With its largest eigenvalue divided out write $z(s)=1+\sum_{j\ge1}\lambda_j^s$, $0\le\lambda_j<1$ in descending order with multiplicity. The ordinary transfer is compact, positivity improving on gauge classes, and positive semidefinite by the positive character expansion of a single temporal kernel followed by gauge projection and multiplication by the spatial weights on both sides. Integer traces at the indicated times are finite. The scalar normalization is proportional in log to the time length. Hence
$$
  1+e^{-s\gamma_B(n)}
       \le z(s)\le z(s)^2/z(2s)
       = Z_B(n,n,n,s)^2/Z_B(n,n,n,2s)\le e^{o(1)}.                    \tag{11}
$$
For large enough $b$ the excess on the right is smaller than $e^{-1}$. This proves (1). The small probability estimates and the exchange used neither a local transfer for $A_k$ nor any spectral identification through the blocking map.

This result tests a long clock on spatial side $m$ in terminal cells. In particular $T/m$ is very large. The [single-cube propagation test](WILSON_ASPECT_SEED.md#1-a-sufficient-condition-at-any-bare-coefficient) requires a clock at most half the spatial side. The proof supplies no such estimate. Treating (11) as its hypothesis would give an unjustified infinite-volume conclusion.
