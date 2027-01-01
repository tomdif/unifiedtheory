# An exact marked representation and a cut estimate for radial pins

26 December 2026 · Conditional proof for review · [Positive radial iteration](WILSON_RADIAL_EXTENSION.md) · [Local corrections for the earlier kernel](WILSON_SYM27_LOCAL_ERRORS.md) · [Rectangles](WILSON_SYM27_RECTANGLES.md) · [Exact iteration for the earlier kernel](WILSON_SYM27_EXACT_FLOW.md)

## 1. Why a further step is needed

The relative error in the main radial comparison is small at a fixed stop on bounded tori. At spatial volume $V$ and time period $t$ that argument charges $C V t e^{-D b}$ on the entire cylinder. For a long-time transfer argument we need an error for joining two such systems that is **independent of $t$**. We give the adaptation of the local-error argument to the normalized radial observation. This version can use the original compact assignment of [the regular proof](WILSON_RADIAL_RECURSION.md). The two-segment version of [the regular limit](WILSON_REGULAR_LIMIT.md) works as well when it has the stated margins. No convergence of the new extended variables under refinement is asserted or needed.

Use the period and weak-parameter conditions of [the positive representation](WILSON_RADIAL_EXTENSION.md), with sufficiently large thresholds. Fix $D$ large enough that
$$
       e^{D\sigma}>128 C_0,\qquad C_0=4^4\,256^8,\qquad
                        \sigma=\kappa/2 .
$$
Make the positive construction with accuracy $10D+20$. Keep the component records of §2 below in its positive measure (3), denoting this measure by $\widehat{\mathcal W}_i$. Denote the compensated parameter by $x_i=b_i+h_i$. Assuming the analytic inputs of that construction and the compact and combinatorial estimates specified below, the actual Wilson marginal on links and marks is the projection of
$$
    \boxed{\displaystyle
          d\widehat\nu_i=K_i e^{U_i}\,d\widehat{\mathcal W}_i,\qquad
           U_i=\sum_B u_{i,B},\quad
           \mathcal E_{b_i}(U_i)\le e^{-D x_i}.}                     \tag{1}
$$
Here $K_i$ is the same scalar as in that construction with its chosen accuracy. Each $B$ is a rectangle of circular intervals with each axis either short (at most a quarter of its period) or full. Let $d_*$ be maximum distance with each coordinate distance capped at the floor of a quarter of its period. Write $d_B=\operatorname{diam}_*B$ and
$$
     \mathcal E_b(U)=\sup_z\sum_{B\ni z}\frac{m_B}{|B|}
                   \exp(\lambda(d_B-Hb)_+),\quad
                  |u_B|\le m_B,\quad H\lambda=D .                    \tag{2}
$$
Use numerical envelopes $m_B$ uniform in the extended variables and allow repeated supports. A term reads the links based there and the descriptions and records available there. This is a bound on an extended space. Eliminating the records before taking this norm would require a separate proof.

The two facts used in addition to (1) will be a reverse sampling law with a uniform conditional estimate for free components, and the following consequence of (2). At the same level compare two rings of time length $t$ and a joined ring of length $2t$ with the same spatial volume $V$ and corresponding earlier periods. Transport complete records across matched arcs. Assume wide bands free of retained footprints at the cuts, with the resulting data satisfying the exterior tests. For the switch of suffixes at one common cut as in [the switch construction](WILSON_SYM27_SWITCH.md#6-the-switch-and-its-inverse),
$$
        |\Delta_{\rm join} U_i|
             \le C V (1+H b_i+\lambda^{-1}) e^{-D x_i}.              \tag{3}
$$
All widths required in this comparison are fixed multiples of $b_i$. The ordinary action change must still be estimated on the chosen link configurations.

## 2. Records and the exact quotient

A retained label contains a copy of its description and a **single** record, readable at each occupied cell of its footprint. Initially there is no added data. For a new component keep the compact vectors on its full footprint $S_C$, the physical exceptional links of $T$ there and every old record in it. Its kernel before numerical multipliers is the restricted compact marginal on that footprint multiplied by the factors in [the regional integral (8)–(9)](WILSON_REGIONAL_INSERTIONS.md#4-a-reference-and-the-exact-local-correction), old kernels in place of old masses, any selected smooth or contact factors, the local tests and assigned $\exp(-e_x)$. Include the physical integration factors on $T$ and dummy vectors as prescribed there. Its mass is the component weight since integrating the previous records gives the old weights. The decreasing one-label multiplier changes its mass but leaves the conditional law of its record unchanged. For free components use the whole mass and conditional record before the free-log manipulations. There is no record for an absent component.

Fix an admissible extended output, including a compatible retained family. Choose the remaining compatible free components with probabilities proportional to the product of their weights and draw their records. With $S$ the union of the retained and free footprints, use the **global** compact law $\mu$ conditioned on the recorded vectors on $S$ for the other vectors. Include the Gaussian dummy rows in $\mu$ as in [the regular normalization (13)](WILSON_RADIAL_RECURSION.md#5-localization-near-prescribed-output-marks). Reconstruct the input from the centers, vectors and separate physical links, with its old labels and records. Call this conditional prescription $\mathbb P$ before the next weighting. All actions and tests are gauge invariant, and records have the induced adjoint or endpoint transformations. The internal cell gauges removed by the tree substitution are independent probability Haar and can be restored at the end, acting on the records as well. There are no extra polar-degeneracy bits. At zero mean the physical law is still well defined.

Use the fixed cutoff $N$ of the positive step. Let $L_i^N$ be the finite version of $L_i=b_i\mathcal B_i+D_i^{\rm ext}+\sum_y f_{i,y}^\#$, including its common clamp cap. Let $p_{\mu,S}$ denote marginal density relative to the common compact single-site factors, and $\mu_{D_C}$ the restriction freezing the exterior of $D_C=B_{R'}(S_C)$ to zero, $R'$ the component separation. With $b=b_i$ and $\epsilon=b^{-1/2}$, the exact extra logarithm before summing the free components is
$$
 \begin{aligned}
 \Delta={}&U_i-(L_i-L_i^N)+b(\mathcal B_{i+1}-\mathcal B_{i+1}^N)\\
   &-b\left(\sum_{\rm deleted} q_x+\sum_{\rm deleted}l_f\cdot\epsilon y_f\right)
                         -E_{\rm norm}+\sum_x e_x\\
   &+\log\frac{p_{\mu,S}(y_S)}
                   {\prod_C p_{\mu_{D_C},S_C}(y_{S_C})}.             \tag{4}
 \end{aligned}
$$
Use exactly the deletions in the regional proof and the exact $E_{\rm norm}$ of the regular proof (13). For a sign check, the leading center factor extracted was $-b\mathcal B_{i+1}$ while the inserted difference used $+b\mathcal B_{i+1}^N$. The missing exponent is therefore $+b(\mathcal B_{i+1}-\mathcal B_{i+1}^N)$. The input needs $-(L_i-L_i^N)$. The action identity after (9) of the regional proof requires restoring the deleted terms in the negative exponent. Its actual radial normalizers occur there once, including their regular part in $C_A$. The normalized reference contributes $-E_{\rm norm}$ in place of the inserted $-\sum_x e_x$. Finally the conditional law outside $S$ was kept, so only the marginal quotient remains. All singular single-site factors cancel from this quotient and the resulting conditional expressions have bounded continuous versions up to the compact boundary. No ratio of old label masses occurs. Thus, at the retained output, the factor beyond the original free sum is precisely $\mathbb E_{\mathbb P}e^\Delta$. All comparisons respect the common zeros of the physical restrictions.

## 3. Local terms in the quotient

We use three previously proved estimates with their hypotheses. The [compact sensitivity estimate](WILSON_SYM27_TILTED_MIXING.md#1-the-two-sensitivities) treats a strictly convex compact law with a small measurable tilt under arbitrary pins. The [free component estimate](WILSON_SYM27_DECORATED_GAS.md#1-a-finite-system) bounds mixed differences of its log average in the released region, with records and exclusions. The [rectangle estimate (3), (6)–(7)](WILSON_SYM27_RECTANGLES.md) repacks these mixed differences and projects the previous corrections. None of these three statements refers to a polar pin or to a determinant formula. We check their local inputs.

Fix the cutoff multiples and grade choices of the positive step first. Take $\lambda$ sufficiently small, $H=D/\lambda$ sufficiently large, then the lower thresholds so $\lfloor m_\nu/4\rfloor\ge10Hb$ at every step. The fresh terms of $\Delta-U_i$ have a decomposition $\sum_B h_B$ satisfying
$$
       \sup_v\sum_{B\ni v}(1+|B|)e^{1.7\lambda d_B}\|h_B\|_\infty
                                                  \le e^{-3D b}.      \tag{5}
$$
Here the first supports can be arbitrary reading sets. It suffices to have at a base boundedly many terms of radius $C b$ and size at most $C b^p e^{-6D b}$, and tails at radii $C b+Cj$ of size $C b^p e^{-c j}$ starting at $j\ge C' b$ with $c C'>6D$. Polynomial counts and exponential losses fit by choosing $\lambda$ last. As in [the local argument §3](WILSON_SYM27_LOCAL_ERRORS.md#3-local-versions-of-each-fresh-term), use the following specific decomposition.

* Increase the cutoff in $L_i-L_i^N$ and in the output price one unit at a time. Use the common physical links, with the fixed truncated center in the reconstruction. For the clamped regular density the largest cube at successive caps is either unchanged or the next admissible cube. Its contribution has exponential tail by the consecutive-cube bound. The action words, the stationary transfers including both copies of the counters and the mark taper have the same type of tail. They can telescope on the periodic lift even after a direction has wound around. The deleted $q,l$ terms in (4) are read on the truncated patch and cost $C b^p e^{-cN}$ by [the regional proof §3](WILSON_REGIONAL_INSERTIONS.md#3-removing-the-stationary-density-before-localization), using $|\epsilon y|$ bounded.
* For $-E_{\rm norm}+\sum e_x$, insert equal and opposite signed transfers exactly as in [the regular proof (13)–(14)](WILSON_RADIAL_RECURSION.md#5-localization-near-prescribed-output-marks). At a fixed base the frozen normalization calculation at radius $N$ costs $O(b^p e^{-cN})$ where its difference has not been retained near a mark. Telescope its expectations up to the actual torus **at fixed potential cutoff**. The field-independent identity integral of a dummy row is retained exactly. The regular part, including the derivatives needed for decoupling, has exponential rows and bounded moments in the scaled variables throughout the pivot, remainder and tilt interpolations. In particular the input radial logarithms of regular pins satisfy the uniform derivative bounds in the compact tube. The actual nonsmooth or zero-mean pin price does not occur in this interpolation. If using the two-segment convention, apply the same bound to each tilt segment. Enlarging the frozen ball once to contain the full integrand costs $C b^p e^{-cN}$ by the initial comparison, then increasing its radius from $j$ to $j+1$ costs $C b^p e^{-cj}$ by weighted covariance. Readings use only the ball plus the finite potential data collar. The last ball evaluates the actual torus normalization, with no discarded winding error. The remaining action and clamp differences telescope as in the first item.
* For the last quotient of (4), order the cells by independent uniform priorities, using the same order in numerator and denominator. Factor the marginal at each occupied cell into its conditional density given the prior occupied cells. Average the **sum of log differences** over priorities. At a given cell $v\in S_C$, freeze the exterior of $B_j(v)$ to zero, ignoring all earlier pins there in each law. At $j=R'$ the two terms coincide because no other component is present and $B_{R'}(v)\subset D_C$. Each subsequent increase costs $C b e^{-cj}$ by [the conditional comparison (7)](WILSON_SYM27_LOCAL_SAMPLING.md#3-from-an-oscillation-to-a-density-ratio), also when there are other common pins. This is uniform at the recorded values. The priority comparisons inside the enlarged ball have a local law and the component description supplies membership in $S_C,D_C$. Use zero for an unoccupied cell. This supplies the desired estimates independent of a component's total diameter.

Each term can be given a bounded measurable extension to local data with inconsistent record copies, by assigning zero on undefined readings and clipping to its numerical envelope. This does not change its actual value. Fixed balls and envelopes are translated in the same way on every embedded patch.

## 4. Exact iteration

Project each old $U_i$ term to the outgoing cells, including the fixed data radius for reading $\bar U$ and the physical inputs. The previous records needed at a projected site are available there. Take the extra collar at most $Hb/1024$ by the choice of $H$. A remaining integration region $X$ in the conditional calculation retains the permanently recorded pins everywhere, releases only the other sites in $X$ with exterior zero, and permits a free entry only if its whole footprint is in $X$. When permitted, use its original activity and conditional record law, including its original data collar. Let $\mathbb P_X$ be that probability and $\Delta_X$ the sum of terms with support inside $X$. Put
$$
                       F(X)=\log \mathbb E_{\mathbb P_X} e^{\Delta_X}.
$$
The rectangle projection bounds give
$$
 \begin{aligned}
  |F(X)|&\le (16e^{-D x_i}+e^{-3D b})|X|,\\
  \sup_v\sum_{B\ni v}(1+|B|)e^{1.7\lambda d_B}\|\Delta_B\|_\infty
                          &\le e^{-0.1 D b}+e^{-3D b}.                \tag{6}
 \end{aligned}
$$
Indeed the first allocation over old supports uses at most $16|X|$ input cells, and projecting a capped diameter halves it up to the fixed small collar and rounding. This is the part of the argument in which paying a polynomial of $b$ on the first term at every step would fail.

The global compact law has the fixed lower Hessian bound, exponential mixed rows and convex single-site cutoffs of [the fluctuation proof](WILSON_MARKED_FLUCTUATIONS.md#2-a-surface-inequality-with-no-factor-of-the-volume), also with the regular tilt by $f_i$ and dummy rows, and each coordinate group has diameter $O(\sqrt b)$. Pins restrict to principal submatrices. Thus (6) has exactly the small measurable tilt required by the compact comparison. The free catalog satisfies (1) of the free component estimate by the grade-weighted sum (7) of [the counting proof](WILSON_SYM27_GRADED_GAS.md#2-numbers-for-one-decreasing-parameter-step) and the footprint bounds of the positive radial iteration. In particular a footprint of grade $j$ has size at most $C b^4 j$, diameter at most $C b j$. With $\lambda$ sufficiently small, the free component estimate gives the mixed difference bound on distinct sites with exponent $1.5\lambda$, from tilt exponent $1.7\lambda$. Telescoping individual sites gives (2) of the rectangle calculation on disjoint sets. Conditional on any subset of the other free entries, the occupancy bound of [§2 of the component estimate](WILSON_SYM27_DECORATED_GAS.md#2-conditional-probabilities-in-the-discrete-sum) is $t_C=z_C\exp(\rho |S_C|)$, with $\rho$ exponentially small in $b$ by (6). Thus for some $s>0$ independent of level and output,
$$
             \sup_v\sum_{C:\,v\in S_C} t_C e^{s b j_C}\le e^{-s b}.    \tag{7}
$$

In computing $F(X)$, the additional dependence on background data extends only a fixed multiple of $b$ beyond $X$. Terms constant in the variable sites cancel in the compact conditional normalization. Every allowed free kernel reads at most the fixed data collar of its footprint, the exclusion test reads only its exclusion collar, and every term of $\Delta_X$ already has its assigned readings. This additional radius is at most $Hb/256$. By the rectangle estimate,
$$
       \mathcal E_{b_{i+1}}\big(F(\text{torus})\big)
            \le C_0(16e^{-D x_i}+e^{-3D b})+e^{-1.2D b}.              \tag{8}
$$

The three signed log differences at the output are the high-grade free logarithm with its actual exclusions, the omitted regraded quadratic singletons and the far-from-mark discrepancy in the linear prescription. All contact rearrangements and scalar changes were exact. Their combined rectangular norm is at most $e^{-2D b}$ by [the local proof §4](WILSON_SYM27_LOCAL_ERRORS.md#4-costs-after-summing-the-free-choices). In detail a grade $j>K$ cluster can be distributed uniformly on its footprint, with total absolute bound at a site $e^{-\delta x_{i+1} j}$ and reading radius $C b j$. Increase a support to a whole axis when its width exceeds the cap. Choose $\lambda$ small in terms of $C,\delta$ and use the high cutoff at accuracy $10D+20$. The other differences have fixed radii times $b$ and the same high precision. These are exactly the terms kept out of the main measure in [the positive iteration §3](WILSON_RADIAL_EXTENSION.md#3-summation-and-the-term-with-no-extra-price).

Set $U_{i+1}$ to this signed difference plus $F(\text{torus})$. The right side of (8) plus $e^{-2D b}$ is at most $e^{-D x_{i+1}}$ because $x_i-x_{i+1}\ge\sigma$ and $x_i=b_i+O(1)$. At initialization the missing finite taper is a tail of the first type in §3. This proves (1) by induction. The reverse law given the extended output is exactly $\mathbb P$ tilted by $e^\Delta$ with its own normalization, followed by the physical reconstruction and independent Haar gauges. Indeed the subsequent scalar and log changes do not depend on the hidden choices. Integrating this conditional law against the new extended measure recovers the old one by normalization of the actual observation.

## 5. Using short intervals at two time periods

We verify the applicability of the [matching argument for the exact flow](WILSON_SYM27_EXACT_FLOW.md#4-matching-arcs-of-different-time-periods). Choose elementary readings as balls or full neighborhoods of projected sets, including unneeded interior sites. Each footprint is connected by steps of length at most $A b_i$ with $A$ fixed. This holds at initialization, projection halves earlier steps up to rounding, and joins add steps of length at most $R'$. All ancestor footprints project into the present footprint. The sum of the grades of ancestors in any one earlier generation is at most the present grade. These are consequences of the actual grade charge and hold for winding sets.

A retained label away from the cut bands transports with its full record. Its fixed data and all earlier data are reproduced on the unchanged arc: the margins double under passage to the preceding level, up to rounding, whereas the adjacent parameter ratio is at most $11/10$. In particular even the finite virtual tests for a birth use the same stencils. The numerical multipliers use the same envelope and finite contact neighborhoods and the conditional kernel sees the same data. A free entry supported in the interior of a matching arc has the same property. Use common translated priority rules for the telescopes and common estimates for short readings. The matching of rectangular terms on time intervals of length at most $\lfloor t/4\rfloor$ follows by induction as in the cited argument. The earlier supports included in such a time interval have width at most $2\lfloor t/4\rfloor\le\lfloor 2t/4\rfloor$. No earlier whole-time support can enter. The other periods are identical. The frozen law, permitted free entries, and unchanged local factors in (4) therefore give the same set function on every required short subinterval. The rectangular expansion uses the same endpoints and counts there. A term that needs a time closing functional or a telescope filling the time axis is assigned a full time support. For a fixed record read at an interior site relabel its entire matching arc as just described.

At time distance $r$ from a changed adjacency the allocated terms in (2) cancel up to intervals of length $\min(r,\lfloor t/4\rfloor)$. Remaining terms at that site cost at most
$$
      e^{-D x_i}
          \exp[-\lambda(\min(r,\lfloor t/4\rfloor)-1-H b_i)_+].
$$
Summing in time gives $C(1+H b_i+\lambda^{-1})e^{-D x_i}$ for $t\ge10H b_i$, including the plateau at a quarter of the shorter period. Summing over the spatial sites and both copies proves (3). The same label and contact matching preserves their main kernels and optional factors across sufficiently wide bands with no occupied footprint. The invariant $I_i$ and the ordinary densities in $L_i,\sum g^\#$ remain to be checked for the particular operation.

The result concerns an exact extended integral with very small **local** remainders at sufficiently weak steps. It leaves the main physical link and marked weights in place. A spectral application needs a way of finding enough valid cuts and controlling those weights at the cuts.

