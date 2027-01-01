# A positive integral bound for one specified region

26 December 2026 · Proof for review · [Cut with surface error](WILSON_MARKED_FLUCTUATIONS.md) · [Exterior rule](WILSON_EXTERIOR_MARKS.md) · [Earlier regional argument](WILSON_SYM27_COMPONENT_ENERGY.md) · [Finite readings](WILSON_SYM27_INSERTIONS.md)

## 1. The required strengthening

A small total weight for simultaneous events does not give a bound for each independently reweighted component. We prove the following local version of the radial comparison. Cover calculations can use any finite torus containing the needed data, or differences on finite sets on the cover. Periodic distance and intersections allow a component to wrap on a torus.

Prescribe old and new marks $\Gamma,\Gamma'$ **of this component only**, and a set $T$ of exceptional free links in it. Put
$$
           B=\pi\Gamma\cup\Gamma'\cup\pi T,\quad
           n=|\Gamma|+|\Gamma'|+|T|,\qquad B_l=\{x:d(x,B)\le l\}.
$$
We use a large comparison distance $N$, ultimately a fixed large multiple of $b$. Only on $B_{4N}$ with a fixed extra collar impose the local transition requirements on $U,\Gamma,V,\Gamma'$, including the output amplitude margin specified below. No global completion of the good portion around the component is required. The constants in the statements are independent of the volume, level and $N$ for the fixed choices of regular radii and transition parameters.

* After removing the regular normalization, the positive integral for the exceptional event on a prescribed reading set, with that set enlarged in the vector integration, is at most
  $$
                      e^{-c b n}\prod_l u_l ,                         \tag{1}
  $$
  for all sufficiently large $b$. Here $u_l$ bound any additional nonnegative physical insertions. There is **no factor per site in the reading set**. It can have volume $O(b^4 n)$ or much larger. The Gaussian power also cancels on each exceptional physical link.
* If there are no output marks, on a local patch the resulting function of the output has a smooth extension through order three, with the bound (1) times a polynomial in $b$ for bounded numbers of choices and polynomial patch sizes. The input insertions and the old mark decisions may be merely measurable in the physical links. The extension is used on the part of a new action where no output mark is present. No smoothness is inferred for the law of a surviving mark.

We specify the regular normalization and localization exactly in §§3–5. This is a local bound, not an assertion that the product over different regions is already an exact factorization.

## 2. A local test with a strict backward margin

We allow a modification of the birth test in [the exterior rule (9)](WILSON_EXTERIOR_MARKS.md#3-the-action-and-transition). Its only purpose is to allow integration of a genuine open tube away from prescribed events. Write $u_x(U)$ for the largest of the six based face chords. Let $T_i$ be the one-step clipped stationary interpolation, and $T_i^{[p]}$ its gauge-covariant finite-range version at fixed large $p$, truncating the generator before exponentiating. Its error is $O(e^{-s p})$ in chord. The clipped series agree on periodic fields with the corresponding cover formulas. All tests below use the same $p$, even when the later integration uses a more precise cutoff.

As in [the finite test construction](WILSON_SYM27_QUIET_TEST.md#2-a-test-using-finitely-many-virtual-refinements), choose $\gamma=2$ and an integer $a$ so large that $C(\gamma/4)^a<1/8$ for the uniform curvature bound of [the stationary history](WILSON_ISOTROPIC_SADDLES.md#1-statement-and-scope). For $0\le j<a$, $j\le i$, use $S_{i,j}=T_{i-j}^{[p]}\cdots T_{i-1}^{[p]}$ in the order of refinement, with $S_{i,0}$ the identity. Set
$$
     Q_i(x,U)=\max_{0\le j<a,\ j\le i}
             \gamma^j \max_{\pi^j z=x} u_z(S_{i,j}U).
$$
This is finite range and uniformly Lipschitz, a maximum of a bounded number of nonnegative amplitudes with smooth squares. Let $\tau>0$ be small. On a sufficiently large fixed neighborhood of $\pi y$ suppose all the $Q_{i+1}$ are at most $(1+\xi)\tau$, with $\xi=1/10$. Then all fields $U$ within a small fixed chord $r_0$ of $T_i(V)$ on the needed links have
$$
                       Q_i(y,U)<(1-\xi)\tau.                          \tag{2}
$$
For tests with $j+1<a$, evaluation at $T_i^{[p]}V$ is bounded by $(1+\xi)\tau/\gamma$. For the last test complete the regular output cube by clamping the coordinates on the cover. Every face remains an original face or collapses. The true $a$-step refinement has curvature at most $C4^{-a}(1+\xi)\tau$. Truncating each step has uniformly small error by the fixed number of Lipschitz compositions. Take $p$ large compared with $\tau$ so that all weighted errors are below $\xi\tau/2$, and $r_0$ small enough for the remaining margin. The argument uses only the finite reading neighborhood and exponential tails. At early levels the shorter list automatically suffices.

For some constant $\tau_w>0$ proportional to $\tau$, a violation $Q_i(x,U)>\tau$ implies $u_z(U)>\tau_w$ at some base $z$ within a fixed radius $p_1$ of $x$. Indeed on a clamped cube covering all readings each clipped shift is bounded by $C\max u_z$ by retaining one face in its words, and the pullback faces are original or flat. Iterate the finite list and choose $\tau_w$ small. Define the witness set
$$
        D_i(U)=\{z:u_z(U)>\tau_w,\ 
                  Q_i(x,U)>\tau\text{ for some }d(x,z)\le p_1\}.
$$
Take $\tau_w<\tau$. This contains all sites with $u_z>\tau$. Require the state indicator
$$
              I_i(U,\Gamma)=\mathbf1\{D_i(U)\subset B_{7R/10}(\Gamma)\}.
$$
Initialize with $D_0(U)$. Use the same retention, repair and selection as before and replace the birth set by sites of $D_{i+1}(V)$ farther than $7R/10$ from the selected images. No additional pin tests or random bits are imposed. Initialization and each fresh mark now have a price witnessed by $\tau_w^2$, enough after reducing $\eta$ before fixing $R$ in the exterior proof. All other uses of the amplitude bound for that proof are valid up to $(1+\xi)\tau$ outside the prescribed boxes. Take $\tau$ small enough for this. The mark decision is normalized and the proof of [the exterior inequality (2)](WILSON_EXTERIOR_MARKS.md#1-result-and-which-transition-it-uses) is unchanged apart from the witness price. At initialization one can retain $S_W-\mathcal B_0\ge c|\Gamma_0|$ by taking $2\eta\le\tau_w^2/4$.

After factoring $I_{i+1}$ out of the transition, all remaining output decisions require checking only the neighborhoods of $\pi\Gamma,\Gamma'$. Indeed outside the boxes of $\Gamma'$ the absence of witnesses follows from $I_{i+1}$. Inside those boxes check the actual equality to the prescribed mark set, including new births. Farther than $7R/10+p_1$ from the new marks, $I_{i+1}=1$ implies $Q_{i+1}\le\tau$ by the witness property. Thus by (2) the input test is automatic away from a fixed collar of $B$ on compact vectors of sufficiently small radius $r$. In the calculation without prescribed output marks replace the exterior test on the local patch by smooth cutoffs on **each squared amplitude** defining $Q_{i+1}$, equal to one through $\tau$ and zero by $(1+\xi)\tau$. Use a little less than this latter bound for the support, leaving an open domain. In that extension check that no retained marks survive, but omit output birth decisions. These depend only on the output when there are no inherited marks. This agrees wherever the free term is used without contact with a prescribed output event. All relaxed bounds above still hold.


## 3. Removing the stationary density before localization

With $U^0=T_i(V)$ and the ordinary $P_x$ of [the exterior estimate §2](WILSON_EXTERIOR_MARKS.md#2-local-stationary-input), write
$$
 P_x^0=P_x(U^0),\quad a'_x=a_{i+1}(x;V),\quad
 j_x=\sum_z(J_{zx}-J_{xz}),\qquad q_x=P_x^0-a'_x+j_x .
$$
Use the signed transfers there, with the signs chosen for cancellation at each regular base. Their absolutely summed sizes and the residual satisfy
$$
       |J_{xz}|\le C e^{-s d(x,z)} K_s e(V)(x),\qquad
                 |q_x|\le C K_s\mathbf1_{\mathcal D}(x),              \tag{3}
$$
where $\mathcal D$ is the set of output bases with a face above a regular threshold larger than $(1+\xi)\tau$. This follows from the two prefix assignments and folded completion in that proof. Under our local hypotheses $\mathcal D$ lies either within $7R/10$ of $\Gamma'$ or outside $B_{4N}$. The cover transfer changes base before terms with identical offsets are combined. A bound on $P_x^0-a'_x$ without $j_x$ would not follow from stationarity of the total action.

Let $J$ here be a fixed radius large enough for the decision and repair ranges. Take $N\ge 4J$ sufficiently large. For $X$ supported on $B_J$ define the local difference, with $Y$ the repaired input,
$$
 \begin{aligned}
  \Delta_B(X)={}&\sum_{x\in B_N}q_x+\sum_x(P_x(Y)-P_x^0)
       +\mathcal B_i(U,\Gamma)-\sum_y a_i(y;Y)\\
       &-\mathcal B_{i+1}(V,\Gamma')+\sum_x a'_x .                    \tag{4}
 \end{aligned}
$$
Differences are taken before summation. All tails are summable because only bounded neighborhoods are changed, and the tapers have exponential tails. The second sum uses the ordinary pin at $Y$, which is the actual pin. For an event with $|X_f|\ge r/3$ on $T$, we claim
$$
    \Delta_B(X)\ge c_0(n+\sum_f|X_f|^2)-C_J n e^{-s_0 N}.             \tag{5}
$$
Here $c_0>0$ can be fixed independently of $J$ before increasing $N$.

To prove (5), use $\rho=\rho_{\Gamma'}$, $\chi=1-\rho$ of the exterior proof and $\omega$ of its (5). First center the ordinary prices at $U^0$. In the rooted frames the displacement $X^Y$ of $Y$ has support in $B_{J+C_R}$ and its change from $X$ is confined to at most $C_R|\Gamma|$ free links. We use
$$
 \begin{aligned}
 \sum_x\chi(x)(P_x(Y)-P_x^0)\ge&
       c_1\sum_f\chi(\pi f)|X^Y_f|^2
       - C\sum_x\omega(\chi)(x) E_x\\
       &-C e^{-c_2 R}|\Gamma'|-C_J n e^{-s_1 N}.                     \tag{6}
 \end{aligned}
$$
For detail apply the proof of [the centered comparison](WILSON_ISOTROPIC_MINIMUM.md#22-centering-and-reassigning-the-prices) before transferring the constant prices. Only finitely many pin stencils change, all in $B_{J+C_R+C}$. On the support of $\chi$ in that neighborhood the center stencils are regular, since their distance to the near part of $\mathcal D$ is at least $3R/10-O(1)$. A positive-weight displacement can use all needed nearby stencils after moving weights. Thus the elementary-square comparison and two-history recovery there apply. The oscillation bound is unchanged by $|X^Y_f|^2\le C K_s E(\pi f)$ and the same marked derivative bounds. Singular pins outside the changed stencils need no derivative.

For the nonlocal squares keep the error with its displacement factor, bounded by
$$
 C\sum_x\chi(x)K_s\mathbf1_{\mathcal D}(x)
                 \sum_{f:X^Y_f\ne0} e^{-s d(x,\pi f)}|X_f^Y|^2 .
$$
For the near part of $\mathcal D$ use the uniformly bounded inner sum and separation as in (11) of the exterior proof. For the far part sum in $x$ first at every changed link. Its distance to that part is at least $4N-J-C_R$, so the convolution costs at most $C_J n e^{-s_1 N}$, absorbing polynomial factors. The linear gradient after transfer to its varied link has bound
$C\sum_{f:X_f^Y\ne0}\chi(\pi f)|X_f^Y|(K_s\mathbf1_{\mathcal D})(\pi f)$
and obeys the same two bounds. This gives (6) without charging for a distant irregularity at zero displacement.

For the remaining terms of (4) let $G$ denote the retained input sites and $M_-,M_+$ the two total mark charges. Substitute $P^0-a'=q-j$ into (4) and apply the repair estimate (10) of [the exterior proof](WILSON_EXTERIOR_MARKS.md#4-repair-with-polynomial-loss). The result is bounded below by
$$
 \begin{aligned}
 &\sum_x\chi(x)(P_x(Y)-P_x^0)
    +\sum_y(\theta_G(y)-\chi(\pi y))a_i(y;Y)+\sum_x\rho(x)p_x(Y,V)\\
 &\quad+M_- - M_+ -\tfrac\eta8|\Gamma\setminus G|
       +\sum_x\rho(x) j_x
       +\sum_{x\in B_N}\chi(x)q_x-\sum_{x\notin B_N}\rho(x)q_x .     \tag{7}
 \end{aligned}
$$
The transfer in the second line costs at most $C\sum\omega(\chi) E$ by (3), recovery and a fixed reduction in exponents. The two $q$ terms have total absolute bound $C e^{-c_2R}|\Gamma'|+C_J n e^{-s_1N}$ by (3) and summing the taper outside $B_N$. This cancellation is the reason for including the transfers in (4). A spatial step cutoff applied to the absolute action without first subtracting the center might instead cost a large price on the artificial boundary.

Now use the surplus in [§§5–6 of the exterior proof](WILSON_EXTERIOR_MARKS.md#5-surplus-outside-and-inside-the-transition-annulus) on (6)–(7). The fine/coarse weight comparison uses just the retained sites and their assigned neighbors. The proof pays for the oscillation wherever $d(x,\Gamma')\ge3R/4$, including at distant arbitrary fields. All annuli and the witnesses for new centers lie inside the decision collars. The recovery price for each fresh witness uses $\tau_w^2$ here. The nearest-neighbor charge and the cost of replacing $X^Y$ by $X$ are unchanged. Choose small $\mu$ and large $R$ as there to absorb the near errors. Retain half the resulting quadratic bound on $T$ for its number, using the lower displacement threshold. This proves (5).

Finite-range use of (4) is valid. Truncate clipped words, transfers, tapers and stationary generators at distance or charged length $N$ with exponential errors, retaining both incidences of every transfer. Use actual physical links in the fixed core for all decisions. For a stationary center in $q$ combine the stationary pin term with its subtraction in the second sum **before** truncating. On stencils touching the core retain the actual pin. Elsewhere the $mB$ of the radial price is smooth and $m$ Lipschitz, and varying regular stencils have bounded derivatives of every fixed order. The change of the angle to the center is bounded by $C e^{-s N}$ by the bi-invariant distance even near a cut locus. Thus one may use threshold $r/2$ at a truncated center in (5). Tails outside $B_N$ and all evaluation errors are at most $C_J n(1+N)^k e^{-s N}$ for fixed $k$. This follows by counting at most $C n(1+N)^4$ sites on each fixed multiple of that neighborhood, and outside by convolution of the tails from changed links or mark sites. One may take $X$ relative to the true center on the fixed core and use true zero displacement outside it in applying (5). The comparison of the actual truncated data then uses the stated small changes at fixed physical core links. No discontinuous decision is compared at two nearby but distinct physical inputs.


## 4. A reference and the exact local correction

Here are the definitions for (1). Use the compact law of [the surface calculation (6)](WILSON_MARKED_FLUCTUATIONS.md#3-regular-integral-on-the-exterior) with the following conventions.

* Use a finite reading set $S$ containing a sufficiently large fixed multiple of $N$ around each exceptional choice and the supports of all extra factors. Integrate independent base vectors on a domain $\mathcal V$ containing $S$ and a buffer, with all other vectors frozen to zero. The data include the complete stencil and finite-range collars of this law. Require the same quiet condition on the whole such data patch away from $\Gamma'$ as on $B_{4N}$. If a larger fixed multiple of $N$ is required to include all readings it is understood throughout. Nothing depends on the field beyond that patch. Torus readings with no buffer left can take the full lattice.
* Use finite-range versions as above, including the center $\bar U$ and incoming densities. Put $A$ equal to the cells outside the fixed excluded neighborhoods of $\Gamma'$. Write $U^A$ for the field with compact vectors only on $A$, otherwise $\bar U$. The regular law has potential
  $$
           \Psi(y)=\Psi_A(y)+\tfrac12\sum_{f\notin A}|y_f|^2,
  $$
  with $\Psi_A$ restricted to $\mathcal V$, subtracting constants. Include the extra bounded smooth-on-regular-sets tilt of [§6 there](WILSON_MARKED_FLUCTUATIONS.md#6-a-more-general-incoming-correction) if present, using fixed clamp radii in the law. Take all cap radii at most $N$ with that common cap. Its total evaluation in the reference is denoted by $F^A(y)$ before subtraction of the constant. Only differences of such sums are used. This law is normalized, with product factors $\chi(t y_f)d\ell(y_f)$, $t=b^{-1/2}$, $d\ell=d^3y/(2\pi)^{3/2}$. All its restrictions satisfy the bounds of §2 there by the same proof, since the applied local completions are available. Range truncation changes regular Hessian rows by $O(e^{-sN})$.
* Off $T$ set the actual link equal to $\exp(t y_f)\bar U_f$ in tree coordinates. On $T$ use an independent physical link variable of measure $(1-\chi(X_f))d\Lambda_b(U_f)/h_b$, where
  $$
       d\Lambda_b=2\pi^2(b/(2\pi))^{3/2}dU,\qquad
       h_b=\int e^{-|y|^2/2}\chi(t y)d\ell(y).
  $$
  Its vector in the reference becomes a dummy in the numerator. The actual tilt is $F^\#(U)$ with the largest allowed clamp bounded by the same cap. At $T$ the $X_f$ are the angular displacements of the physical variables from $\bar U$, at other positions $X_f=t y_f$. Retain all actual decisions at those physical variables.

Write $S_{\rm ord}=A_i^{\rm ext}+p_{\rm ord}$, $p_{\rm ord}(U)=p(U,V)$, with finite-range versions understood. Use $q$ of (3), the active linear coefficient $l_f=\partial_{X_f}S_{\rm ord}(0)$ at the truncated center and let
$$
 \begin{aligned}
 H_B={}&\sum_{x\in B_N}q_x
       +\sum_{f\in A:\ \pi f\in B_N} l_f\cdot t y_f\\
 &+ A_i^{\rm ext}(U)-A_i^{\rm ext}(U^A)
                      +p(Y,V)-p_{\rm ord}(U^A)\\
 &+(\mathcal B_i-A_i^{\rm ext})(U,\Gamma)
                       -(\mathcal B_{i+1}-A_{i+1}^{\rm ext})(V,\Gamma').
 \end{aligned}                                                         \tag{8}
$$
Only links in the component are changed in these terms. In particular $U$ agrees with $U^A$ except on $T$ and the fixed excluded cells in its patch. Combine singular stationary pins before evaluation as in §3. One can equivalently omit $q,l$ beyond distance $N$ of $\Gamma'$ at cost $C n e^{-s N}$ here, reducing the exponent. This convention makes both sums absent on free components. Use it for the extension of §6.

For the regular normalizer let $\mathcal R_A(y)$ abbreviate $\mathcal R_A(t y^A)$ of the surface calculation, and use $\mathcal R_{\rm actual}$ of (10) there. Define the exponent to insert into the normalized law by
$$
 \begin{aligned}
 \Xi_B={}&b H_B+D(U)-D(U^A)
      +\mathcal R_{\rm actual}(X)-\mathcal R_A(y)
      + F^\#(U)-F^A(y)\\
 &+\sum_{f\in A}\log J(t y_f)-\sum_{f\notin T}\log J(t y_f)
       +\tfrac12\sum_{f\in T}|y_f|^2
                      -\tfrac12\sum_{f\notin A}|y_f|^2 .              \tag{9}
 \end{aligned}
$$
All expressions are **differences at their bases**. Use only this component's terms, in particular the two $\log J$ sums cancel off $T\cup A^c$. Actual normalizers omitted by $\mathcal R_A$ are included in (9). Off the component neighborhood the actual and reference clamps use the same cap and see the same quiet field. The finitely supported changes and all indicator decisions after extracting $I_{i+1}$ are thus read within $S$. An optional extra factor of size at most $\exp(C|\Gamma'|)$ can be included for the local background normalization. In (1) integrate $e^{-\Xi_B}$ with the remaining indicators and any additional insertions against this law and the physical variables of $T$.

To check the identity, if all regions are taken together before separation and the $q,l$ sums are restored everywhere, the identity for $F_A$ gives
$$
         H_B+F_A(t y)=
          \mathcal B_i(U,\Gamma)+p(Y,V)-\mathcal B_{i+1}(V,\Gamma').
$$
Here all stationary transfers sum to zero. The remaining terms of $\Psi+\Xi_B$ give exactly the actual corrections up to the constants subtracted from the reference, the physical Haar log only off $T$, and independent Gaussian costs for the dummy vectors on $T$. Their integrations give the factors $h_b$ required to cancel the denominators. If the full output is admissible, deleting distant $q,l$ costs at most $C b M e^{-sN}$ in log by (3) and the gradient estimate. Finite-range replacements have the same order with decreased exponent and the common tilt cap, evaluated at the same physical inputs. At this stage no conditional density has been replaced by a product.

## 5. Proof of the integral bound

Take $L$ fixed as in the surface comparison and $N$ sufficiently large compared with $L$. For $L\le j<2L$ set $I=B_j$, $E=\mathcal V\setminus I$. The letter $E$ here denotes a set of cells. All exceptional physical links and dummy vectors lie in $I$. Write $y^I,y^E$ for the corresponding restrictions. In zeroing exterior displacements always retain the physical links of $T$.

For $\mathcal F=F_A+H_B$ at $y^I$, the first line of (8) restores the stationary density and the linear terms on every changed cell. Hence (5) applied with $J=2L$ gives
$$
  \mathcal F(y^I)\ge c_0\left(n+\sum_{f\in I}|X_f|^2\right)
                                                 -C_L n e^{-sN}.
$$
Here and below expressions in $y$ use scaled arguments $t y$ for the physical link changes. This comparison uses only the local event on the patch since the decisions in the fixed core do not change. To compare at $y$ and $y^I$, varying exterior links uses ordinary pins and the taper changes by $C n e^{-s j}$ as in [the cut proof (9)](WILSON_MARKED_FLUCTUATIONS.md#4-cutting-the-actual-marked-action). The linear terms restored in (8) outside $I$ sum to at most $C n e^{-s j}$ there, by the local gradient bound and the cutoff at $N$. Every mixed pin stencil is regular. Thus
$$
  \mathcal F(y)-\mathcal F(y^I)
    \ge F_A(t y^E)
        -C\!\!\sum_{f\in I,g\in E}e^{-s d(f,g)}|X_f||t y_g|
        -C n e^{-s j}.                                                \tag{10}
$$
The mixed terms can be obtained directly by applying two differences to the ordinary price with the interior **physical** variables, including $T$, and with the exterior vectors varied. All interior dummy contributions from $F_A$ already cancel against the ordinary differences in (8). No derivative of a decision is required.

Use the averaging argument of [the cut proof §5](WILSON_MARKED_FLUCTUATIONS.md#5-averaging-and-integration), now retaining part of the interior quadratic price on $T$ even after paying for its count. For the remaining terms of (9) the cost relative to the exterior values is at most $C L^4 n$. For $D$ and the radial terms use (10) of the surface calculation. For the tilt use the common-cube argument there, summing the exponentially small differences only within the finite readings. Haar costs on ordinary interior links are nonnegative, and the dummies retain the standard quadratic price. It follows that for positive $c_1,c_2$,
$$
 \begin{aligned}
 \Psi(y)+\Xi_B\ge\ & c_1 b n-C L^4 n+
                              c_2 b\sum_{f\in T}|X_f|^2\\
    &+\frac1L\sum_{j=L}^{2L-1}\left(
       \Psi(y^{E_j})+c_2\sum_{f\in I_j}|y_f|^2
                         -\sum_{f\in E_j}z_f|y_f|^2\right),           \tag{11}
 \end{aligned}
$$
with $\sup z_f\le C/L$ and $\sum z_f\le C L^3 n$. All comparisons are before dropping the event requirements. Once again the surviving interior term on $T$ uses a physical displacement, while the term for the vector at the same link uses its dummy.

Apply Jensen before integrating. By (3) of the surface proof each bracket's integral with the compact factors, divided by the regular normalization, costs at most $\exp(C L^4 n+C L^3 n)$. The identity quadratic used outside $A$ satisfies the same uniform estimates. There is no contribution proportional to $|\mathcal V|$. Drop the still remaining restrictions and use
$$
      \int h_b^{-1}e^{-c_2 b|X_f|^2}d\Lambda_b(U_f)
                           \le h_b^{-1}(2c_2)^{-3/2}
$$
on every additional physical link. The $h_b$ are bounded below. Take $b$ large after the choices of widths and absorb the total $O_L(n)$ in the mark price. This proves (1). If $n=0$ the normalized reference alone gives the product bound. In contrast to a bound by the total mass of $d\Lambda_b$, this estimate has no logarithmic loss per additional link.


## 6. Regularity of a disappearing contribution

Take $\Gamma'=\varnothing$. Use $A$ the full active set, the no-output-marks extension of §2, and omit both $q,l$ sums of (8) as allowed after lifting the current term. There are no inherited marks, hence all old marks in the component were repaired. This is a test on the physical input and $\Gamma$ alone. In particular, if there is an old mark and a retained site survives, its component has zero weight under this extension. Let the active set and all data patches now have sizes bounded by a fixed polynomial in $b$, and $n$ and the number of extra factors be bounded. For any external tuple of length at most three,
$$
       \sup_V|\partial^j \bar z(V)|
                    \le C b^{k} e^{-c b n}\prod_l u_l,\qquad j\le3,   \tag{12}
$$
where $\bar z$ includes the patch cutoffs. Require bounded regular first through fourth derivatives of the smooth terms with the indicated spatial tails. Each extra factor can depend measurably on the old labels and physical links in its reading set, with no other output dependence. Its readings and those of all old decisions and actual nonsmooth tilt evaluations are strictly inside the active integration set.

For the numerator change **all** compact nondummy variables to physical links while differentiating. The old decisions, possible singular repairs, old physical insertions and nonsmooth clamps then stay fixed. Terms in the auxiliary law away from the inserted differences have smooth fixed-radius evaluations. On actual pin terms, at fixed physical input $mB$ equals $12M/\sqrt{c+(1-c)|M|^2}$ even at zero mean. The derivative in $V$ of the negative log of (1) of the exterior proof is just that of $-b\,mB\cdot V$ there. Its first three derivatives cost $O(b)$ per link. The other pins depending on frozen exterior choices are regular wherever varied. In the compact chart derivatives of the inverse coordinate map and the Haar factor cost powers of $b$. A differentiated $1-\chi$ is bounded in physical coordinates and supported on the same large-displacement set. At a cut locus it is constant. The moving compact boundary is flat to all fixed orders. Differentiating a patch cutoff preserves the relaxed hypotheses by the choice of margins. The reference denominator can be differentiated directly in vector coordinates, with each log derivative costing at most a polynomial in the patch size and $b$ by the normalized differentiation formula.

For completeness, division by a compact factor when estimating a differentiated integral inside its ball introduces polynomials in derivatives of $\theta$. Their fixed moments under the comparison measures of (11) have at most polynomial growth. For a single vector condition on all others. The remaining smooth potential oscillation in its ball is at most $C b$ by (2) of the surface proof and the radius $O(\sqrt b)$ in scaled coordinates. A central half ball has $\chi=1$. On $\theta>(2C+4)b$ reserve half of $e^{-\theta}$ to integrate any fixed polynomial in $1+\theta$, giving a bounded conditional moment there after comparison with the central ball. On the remainder use the polynomial bound on the derivatives of the chosen barrier. Apply Hölder for the finitely many differentiated factors. At fixed finite volume the original physical integral can be differentiated before these divisions by the smooth zero extension and compactness, with bounded measurable old weights. Thus (11) applies to the absolute derivatives at polynomial cost. This proves (12) with a possibly smaller positive exponent. An independent scalar normalization supported at output marks is absent on the free extension.

The proof uses the **compact** reference on quiet cells. Declaring every cell in a large reading patch exceptional would instead incur a log loss proportional to its volume. The remaining steps are to compare disjoint readings under their common law, retain the small free terms in the regular output and account for the interactions that require contact with surviving marks.

