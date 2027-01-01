# The radial Wilson integral at a prescribed exponential precision

26 December 2026 · Research proof for review · [Compact correction](WILSON_RADIAL_RECURSION.md) · [Positive regional integrals](WILSON_REGIONAL_INSERTIONS.md) · [Graded expansion](WILSON_SYM27_GRADED_GAS.md) · [Earlier model and geometry](WILSON_SYM27_MARKED_FLOW.md)

## 1. Output measure

Use a periodic four-dimensional $SU(2)$ Wilson system with probability Haar, and the actual normalized radial transitions of [the exterior proof](WILSON_EXTERIOR_MARKS.md), with the [witness modification](WILSON_REGIONAL_INSERTIONS.md#2-a-local-test-with-a-strict-backward-margin). There are 79 paths, $c_{\rm rad}=1/401$, nominal precision $12 b_i$ and **no** auxiliary pin decisions. Let $\nu_i$ be the joint density of the field and marks after $i$ steps, unnormalized, starting at $e^{-b_0 S_W}$ with its deterministic initial marks. The integral of every $\nu_i$ is the same bare partition function. Use $M_i$ sites, shortest period $m_i$, and exact divisions of periods by two. Use the running prescription of [the coefficient calculation](WILSON_ISOTROPIC_COEFFICIENTS.md) at sufficiently high fixed order $P$, and $x_i=b_i+h_i$ from [the compact proof §4](WILSON_RADIAL_RECURSION.md#4-the-cumulative-flux-direction), with
$$
       \sigma\le x_i-x_{i+1}\le2\kappa,\qquad
          \sigma=\kappa/2,\qquad \kappa=11\log(2)/(3\pi^2).
$$

**Claim using the linked analytic estimates.** Given $D>0$, choose fixed $b_*,C_*$ sufficiently large. On any prefix with
$$
                        b_i\ge b_*,\qquad m_i\ge C_* b_i
$$
there is a positive representation (3) below, with $K_0=1$ and a positive scalar $K_j$ exponential in the volume, such that as measures
$$
 \begin{aligned}
 e^{-\mathcal E_j}K_j\mathcal W_j\ \le\ \nu_j\
          &\le e^{\mathcal E_j}K_j\mathcal W_j,\\
 \mathcal E_j &\le C_D\sum_{i=0}^j M_i e^{-D b_i},\\
 K_{i+1} &=K_i\,w(12 b_i)^{-4M_{i+1}}(2\pi^2)^{-49M_{i+1}}
                 (2\pi/b_i)^{147M_{i+1}/2}
       \exp[-M_{i+1}(d_i(b_i)+d_i^{\rm rem}+d_i^g)] .                \tag{1}
 \end{aligned}
$$
Here $w(q)=\int_{S^3}\exp(-q(1-U_0))\,dU$. The $d$'s are common per-site numbers for all admissible volumes using the same parameters. In particular
$$
   D\sigma>\log16\quad\Longrightarrow\quad
                \mathcal E_j\le C'_D M_j e^{-D b_j}.                 \tag{2}
$$
At such precision errors from arbitrarily far in the weak past are summable, even with their volume factors. The small contributions kept in the expression for $\mathcal W_j$ can be much larger than this error.

Write $L_i=b_i\mathcal B_i+D_i^{\rm ext}+\sum_y f_{i,y}^\#$ as in [the compact proof (13)](WILSON_RADIAL_RECURSION.md#5-localization-near-prescribed-output-marks). Let $I_i$ be the exterior indicator in the witness modification. Then
$$
 \mathcal W_i(U,\Gamma)=I_i\,e^{-L_i-\sum_{y,k}g_{i,k,y}^\#(U)}
    \sum_{\mathcal P:\,\bigsqcup_{P'\in\mathcal P}\Gamma_{P'}=\Gamma}
            \prod_{P'\in\mathcal P} z_{P'}(U)
                     \prod_q(1+\psi_q(U,\mathcal P)).                 \tag{3}
$$
All choices in this formula are finite on each torus at each finite stage. Family members are separated by footprints, each has nonempty mark set $\Gamma_{P'}$ and grade $j(P')\ge|\Gamma_{P'}|$. The optional factors $\psi_q\ge0$ vanish without contact with such members. In particular at $\Gamma=\varnothing$ the sum is one. We give bounds including unbounded retained grades below. Among their consequences, for some $c'>0$,
$$
   \sum_k\|g_{i,k}^\#\|_\infty\le C e^{-c' b_i},\qquad
   \mathcal W_i(U,\Gamma)\le I_i\exp[-L_i+C M_i e^{-c' b_i}].         \tag{4}
$$
One cannot use (4) in place of (3) in the iteration. The proof is a transfer of the finite gas argument to this kernel. The nontrivial model inputs are the stationary estimates, the regular recursion and the local estimate for **one specified region**, including derivatives. This conclusion inherits their proof obligations.

## 2. Normalized comparison on separated regions

The [regular proof (1)–(2), (13)–(14)](WILSON_RADIAL_RECURSION.md) supplies $f_i,d_i^{\rm rem}$ and the error of normalizing the active compact law. Use accuracy $D+4$ in all local spatial replacements, increasing this if necessary to absorb any fixed polynomial. Inserting [the correction (8)–(9)](WILSON_REGIONAL_INSERTIONS.md#4-a-reference-and-the-exact-local-correction) changes this law to the physical integral, up to those replacements. The factor outside the normalized expectation is the product of the following terms.

* The Haar and pin prefactors of (1), and $\exp[-M_{i+1}(d_i+d_i^{\rm rem})-L_{i+1}]$.
* $I_{i+1}$, and the localized discrepancy $\prod_x\exp(-e_x)$ of the regular proof (14).

The latter product can be split over the components containing prescribed output marks, at cost $\exp(C|\Gamma'|)$ already allowed there. Include the support and all data for each $e_x$ in the mark reading, resolving overlaps by a fixed local choice, counting each $x$ once. The sign follows from $C_A-\log Z$ in the actual negative log weight. In particular $h_b$ on dummy vectors has already been counted, and the normalizers of pins meeting the exceptional set still occur in the physical correction.

Fix the full set of output marks, input retained labels, chosen optional and smooth insertions and designated large links $T$. Use the reading sets of [the earlier geometry §4](WILSON_SYM27_MARKED_FLOW.md#4-one-step-before-the-logarithm) with the following specifics. The birth, isolated repair, selection and witness rules read fixed neighborhoods of the exceptional choices after extracting $I_{i+1}$. The old retained weights and all previous exclusions are read. Include all cutoffs, physical and vector readings of (8)–(9), including the common cap for $f_i^\#$, and enlarge each charged site or link by a fixed multiple of $b_i$ sufficient for those readings and the quiet margins. Include the whole contact region of every selected optional label. An old label uses the projection of its enlarged footprint. The smooth insertion reads the projection of its clamped input cube. Join sets within $R'=C_D b_i$ and use the union as the footprint of the resulting component, with integer rounding understood. A retained component is one containing a prescribed output mark. The others are called free.

For fixed choices, compatibility, old contacts, the mark update and the exceptional readings all factor by component. A selected optional factor cannot read an old label outside its component. The remaining exterior tests hold automatically in the regular compact tube by the strict backward margin. A component without output marks uses the smooth extension of [the witness test](WILSON_REGIONAL_INSERTIONS.md#2-a-local-test-with-a-strict-backward-margin). Its value agrees on every background where its actual use is required. A prescribed output mark in a separate component cannot enter its data patch if the reading about that mark includes the additional conditional buffer and potential range. For a retained component set the weight to zero on failure of its local data conditions, allowing its own prescribed marks. Thus the nonzero discrete choices are exactly compatible families of retained components partitioning $\Gamma'$ and free components avoiding those families. The inverse is union of their choices. A product of distinct selections uses no factorial.

For a component with vector support $S$ freeze the vectors outside its $R'$ neighborhood to zero, using the conditional probability law on that neighborhood. The Hessian lower and mixed row bounds required in [the density comparison (7)](WILSON_SYM27_LOCAL_SAMPLING.md#3-from-an-oscillation-to-a-density-ratio) follow from [the active reference estimates](WILSON_MARKED_FLUCTUATIONS.md#2-a-surface-inequality-with-no-factor-of-the-volume) with the regular tilt by $f_i$ and independent inactive rows. That comparison controls the log ratio of the joint marginal to the product of the indicated marginals by
$$
                C b_i e^{-\lambda R'}\sum_S |S|
                          \le C' b_i e^{-\lambda R'}M_{i+1}.
$$
The disjoint sets summed here are the actual supports, even if the conditional buffers overlap. The physical variables on $T$ have independent base measures. This is a relative comparison on nonnegative terms of arbitrary size, including zeros. The [regional estimate (1), (12)](WILSON_REGIONAL_INSERTIONS.md) now applies to each factor individually. At some fixed $c>0$ its majorant is
$$
    e^{-c b_i(|\Gamma_{\rm old}|+|\Gamma'_{\rm here}|+|T_{\rm here}|)}
                               \prod_l u_l,                           \tag{5}
$$
with $u_l$ the old weight and insertion bounds. A free component of bounded grade and polynomial patch size has the same bound times a polynomial for derivatives through order three. With only smooth insertions, (5) uses just probability normalization and the differentiated integral. There is no factor raised to the size of the buffer. The constants of this estimate come before the grade cutoff and final spatial widths.

## 3. Summation and the term with no extra price

Use the following quantitative form of the graded expansion. Fix $0<\delta<c/20$ with $c$ also below the initial price per mark. Take $r_k=\delta(k+1)$ and a fixed $K$ with $\delta K>D+5$. Use all grades for retained components and $1\le k\le K$ for $g$ and $\psi$. The inductive estimates are

* $\sup_u\sum_{P':\,u\in C_{P'},\, j(P')=k} z_{P'}^*\le e^{-r_k x_i}$ at each grade, with $C_{P'}$ the footprint and $z_{P'}^*\ge\sup z_{P'}$,
* $\|g_{i,k}^\#\|_\infty\le a_{i,k}=e^{-r_k x_i}$, and
* at each anchor, the sum of grade-$k$ suprema of $\psi_q$ over compatible backgrounds is at most $e^{-(r_k-\delta/8)x_i}$.

These imply (4) by dropping exclusions in an upper bound and using $1+u\le e^u$. At initialization use $g=0$, no optional factors, truncate $\rho_\Gamma$ of the exterior rule to zero outside a large multiple of $b_0$, and take components of the initial witnesses joined at a radius larger than twice all initial readings. A label has grade and footprint equal to the number and set of its sites, respectively. It includes the local test of equality with the witness set after extracting $I_0$. The truncation costs at most $M_0 e^{-(D+1)b_0}$ in log. The lost Wilson price pays a fixed amount per witness even after the mark cost, by [the regional proof §2](WILSON_REGIONAL_INSERTIONS.md#2-a-local-test-with-a-strict-backward-margin). There are at most $(C b_0^4)^{2(k-1)}$ choices through an anchor by walking a spanning tree. This gives the first bound.

In a step expand the optional product and write
$$
       e^{-g^\#}=e^{-a}(1+u),\qquad
             u=\exp(a-g^\#)-1,\qquad 0\le u\le 3a.
$$
An old label of grade $j$ with $m$ marks has new cost $z^* e^{-c b_i m}$ and grade $j+m$. Each prescribed output mark and each designated link costs $e^{-c b_i}$ and has grade one. The selected $u$ and $\psi$ have their own grades. Grades add with multiplicities. Thus (5) has exactly the majorants in [the graded calculation §2](WILSON_SYM27_GRADED_GAS.md#2-numbers-for-one-decreasing-parameter-step). In particular the $m$ extra units are paid by actual sites, and for large $j$ one still has $e^{-\delta\sigma j/4}$ to sum over $j$ after the tree estimate. Formula (7) there establishes the retained bound at the next level, and a log error at most $M_{i+1}e^{-(D+1)b_i}$ for dropping grades $>K$ in the **free logarithm only**, uniformly at fixed retained family.

In the free logarithm use [the separation of contacts and the singleton (8)–(11)](WILSON_SYM27_GRADED_GAS.md#3-exclusions-against-fixed-retained-components). With no contact restriction the isolated $u$ contributes
$$
  \Theta(a-\mathbb E g^\#)
             +\Theta\,\mathbb E[\exp(a-g^\#)-1-a+g^\#].
$$
The expectation is in the local marginal and $\Theta$ the quiet extension cutoff. The second term is assigned grade $2k$ since $2r_k=r_{2k}+\delta$, or dropped if $2k>K$ at log cost at most $C M_{i+1}\sum_{2k>K} e^{-2 r_k x_i}$. In the subtracted contact part keep the original isolated term intact. Assign the other unrestricted terms to one anchor per cluster, including the regraded terms. Write $-v_{i,k}$ for their sum at that grade and anchor. The regional derivative estimate and the summed majorant (7) there give
$$
      \|\partial^j v_{i,k}\|_\infty
          \le C b_i^p e^{-(r_k+\delta/4)x_i},\quad 0\le j\le3.         \tag{6}
$$
Here the patch radius is $Q_k b_i$ with $Q_k$ fixed. Cutoffs are on squared amplitudes. Gauge invariance follows from the physical integration including the gauge-covariant repair. The piecewise old factors remain at fixed physical links when estimating (6).

For the isolated linear term use the **full** regular compact law including $f_i$ without any $g$. Denote the sum of its averages of the 16 translated input densities by $\mathcal K_i g$, and $\mathcal C s=s-s(I)$. Set
$$
   s_{i,k}=\mathcal K_i g_{i,k}+v_{i,k},\qquad
   g_{i+1,k}=\mathcal C s_{i,k},\qquad d_i^g=\sum_k s_{i,k}(I).         \tag{7}
$$
The hypotheses of [the small-source argument (3)–(8)](WILSON_SYM27_SMALL_SOURCES.md) hold with $\beta=r_k$ and $\eta=\delta/4$. Specifically, [the regular proof §2](WILSON_RADIAL_RECURSION.md#2-checking-the-analytic-estimates-for-this-rule) gives the uniform curvature rows for the deterministic group, the compact mixed Hessian, covariance, three differentiated score and one further vector derivative estimates, with $f_i$ bounded through four derivatives. The radial log correction on active stencils is regular with exactly those bounds. There is no extra score from large displacements in this average. The strict margin allows the fixed regular phase domains needed for transport. The weight that grows at the slower rate outside a large fixed radius can be chosen after $Q_k$ is known. In the notation $Z,p$ of that argument, each aligned group of $a_0$ steps gives a factor at most $e^{-\beta\sigma a_0/2}$ on $e^{\beta x}(p+\zeta_0 Z)$, for small fixed $\zeta_0>0$ and sufficiently large $b_*$. The forcing is $O(e^{-\delta x/8})$ in the rescaled bound. Starting at zero yields the asserted bound on $g$, including its extension at the largest admissible cube of radius at most $G_k b_i$.

The $16$ factors $e^{-a_{i,k}}$ at the input sites of a cell cancel against the linear constants on a quiet patch. There, combining (6) with the linear averages gives $-(s_{i,k})^\#$ up to $e^{-(D+1)b_i}$ by [the finite reading estimate](WILSON_SYM27_SMALL_SOURCES.md#4-finite-readings-for-the-linear-term). This estimate uses exponential spatial derivative tails with a prefactor allowed to grow as $e^{C_k b_i}$, so choose $G_k$ after $C_k$. Within a fixed $L_k b_i$ of output marks keep the difference as a contact term of absolute size $C e^{-r_k x_i}$. Include the other contact corrections from the free logarithm. For a signed contact log $w_q$, use a numerical bound $d_q\ge |w_q|$, $t_q(P')$ the geometric contact test and $n_q=\sum_{P'}t_q(P')$. Replace it by
$$
      \psi_q=e^{w_q+d_q n_q}-1\ge0,\qquad
      z_{P'}\longleftarrow z_{P'}\exp(-\sum_q d_q t_q(P')).
$$
This identity keeps the retained bound. The contact counts are uniformly bounded by packing and the previous estimates give the optional bounds with polynomial slack. One can use a single contact per anchor, grade and type with test for **any** footprint in the full potential contact region of that type, counting one per touching label. Take the sum of the corresponding $w$'s, zero when the region is untouched, and a common envelope $C b_i^p e^{-r_k x_i}$. This version avoids any dependence of a small retained multiplier on the actual list of higher-grade coefficients.

## 4. Fixed choices and precision of a stop

Here are the geometric details of carrying these estimates for arbitrarily many steps. They are the [support induction of the earlier proof](WILSON_SYM27_MARKED_FLOW.md#6-geometry-uniform-choices-and-closing-the-induction).

1. First fix the regular ranges and caps, $R'$ and the data radius around a conditional set needed for its frozen law. The latter is bounded by a fixed multiple of $b_i$ **relative to the footprint** independent of its diameter. Include this width and the previous exclusion test in the enlargement of any old footprint before projection. The output mark enlargement includes the full additional data and coverage width. These constants need no grade information.
2. At each grade $k\le K$ choose first the bounds for a retained footprint and a source patch $Q_k b_i$. All old retained labels in either have strictly lower grade because of $m\ge1$. An optional selection requires an old label. A smooth selection at grade $k$ alone was treated by (7). Consequently bounds at lower grades suffice. A connected list of grade $k$ uses at most $k$ original choices with multiplicities, with spaces between joined readings at most $R'$. Choose the cap $G_k$, the near-mark radius $L_k$, then the optional patch and contact radius. At that point the single smooth selection of grade $k$ has its full data width. The multiplier for a retained label uses only discrete geometry.
3. At all grades $j$, a footprint can be covered by $j$ balls of radii $C_\infty b_i$ and has diameter at most $C_\infty j b_i$. Indeed projection halves old radii and diameters and adds at most $C b_i$ per original choice including joins, with $C$ now fixed. Choose $C_\infty$ large and $b_i/b_{i+1}\le11/10$. The same induction works for wrapping sets. This gives a volume bound $C b_i^4 j$ even at unbounded grade. To count original choices at a specified cell, for an old label sum its inductive bound over the $O(b_i^4)$ input cells which could witness the enlarged reading there. New fixed patches have at most polynomial multiplicities by the same count at their anchors. Choose $C_*$ sufficient to embed every small patch through grade $K$ with collars and contacts. Then the small terms and their constants use the common cover formulas. A higher-grade wrapping footprint cannot enter a later small term. Even when it contacts one, the count uses only witnesses in a fixed patch from mutually separated footprints.
4. These choices are uniform bounds. At a step calculate the actual terms from the given input, then sources and multipliers. Apply the linear stability estimate through the present prefix under the previous bounds. The forcing constants in (6) are independent of the prefix, so the threshold on $b_*$ can be chosen once at the end. All integer widths proportional to $b_i$ can also use a predetermined $\widehat b_i=b_i+O(1)$ in place of $b_i$ after adjusting fixed constants and the threshold. In (5)–(7) and in the pin law retain the actual parameters. In particular this prescription permits common spatial cutoffs in a comparison of two flows.

The errors from the separated positive integral, the logarithm at fixed retained family and the linear replacement at fixed family are all two-sided and uniform. Hence the one-step comparison respects zero sets and survives summation. The earlier comparison survives any positive transition. This proves (1). Finally $b_i\ge b_j+\sigma(j-i)-C$ and $M_i=16^{j-i}M_j$ give (2) by a geometric sum.

For a normalized expectation, (1) controls the error on any bounded test by $(e^{2\mathcal E_j}-1)$ times its supremum. For a product of bare partition functions raised to real powers with $\sum_l a_l M_{j,l}=0$ and identical parameters, the entire $K_j$ cancels, and the error in its log is at most $\sum_l|a_l|\mathcal E_{j,l}$. This applies before taking thermodynamic limits. For a genuinely extensive terminal torus (2) by itself gives no small error on a long-range correlator. Also, a family of uniformly accurate formulas still requires convergence of its data to prove uniqueness of any refinement limit.

