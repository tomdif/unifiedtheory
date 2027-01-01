# How closely must one sample the matched Wilson coupling?

[Finite entropy test §7](WILSON_FINITE_ENTROPY.md#7-covering-a-matched-coupling-interval) · [Cutoff comparison J42](../yang_mills_mass_gap/circle/plaquette_gap_20261211/physical/refine/volume.md#4-consequence-for-the-two-ordinary-partition-functions) · [Thermal target J46](../yang_mills_mass_gap/circle/plaquette_gap_20261211/physical/refine/criterion.md#2-the-reduction)

## 1. Conditional pressure estimate

Use the ordinary periodic, isotropic four-dimensional $SU(2)$ Wilson integral $Z(n;u)$ on an $n^4$ cube with probability Haar, all sectors, and price $u(1-\operatorname{Tr}U_f/2)$ on each face. Put
$$
 d(n;u)=16\log Z(n;u)-\log Z(2n;u).
$$
Both integrals use the same coefficient. In [the comparison calendar J1–J4](../yang_mills_mass_gap/circle/plaquette_gap_20261211/physical/refine/calendar.md) fix sufficiently large $B$, let $D_i$ be the number of ticks per physical unit at level $i$, and write
$$
 b_i=B+\xi\log D_i,\qquad \xi=11/(3\pi^2),\qquad
 m_i=\exp[(\log\log b_i)^2],\qquad D_0=1 .
$$
Here $m_i$ is an auxiliary size in the comparison, unrelated to a side length. Take a long trajectory with endpoint $N$, coefficient $\beta_N$, and its actual intermediate coefficients $\beta_i$. Let $K\le N$ be the shorter ultraviolet endpoint. The two physical cubes have sides $P,2P$ with $P$ an admissible sufficiently large multiple of the fixed even divisor of [J36](../yang_mills_mass_gap/circle/plaquette_gap_20261211/physical/refine/volume.md).

Assume the **analytic inputs and intermediate list estimates** specified in §2. These are stronger inputs than the conclusion J42 alone. Take any fixed $0<a<1/16$. For all sufficiently large $K$ there is a matched short coefficient $u_*=\beta'_K$, possibly depending on the entire long history and $P$, with the following property. Set
$$
    A_K=\exp(C_B b_K^{1-a}),\qquad
    E_K(P,\Delta)=D_K^{-1/12}+e^{-c_B P}+ A_K|\Delta|.
$$
The positive constants may depend on $a$ and the comparison choices. **Every** $u=u_*+\Delta$ with $A_K|\Delta|\le b_K^{-2}$ satisfies
$$
 \boxed{\displaystyle
 |d(PD_N;\beta_N)-d(PD_K;u)|
        \le C_B P^4 E_K(P,\Delta)^{\alpha_B}.}                     \tag{1}
$$
Here $\alpha_B=\min(1/2,m_0^{1/16}/(64B^{45}))>0$ comes from the integrated comparison [J41a](../yang_mills_mass_gap/circle/plaquette_gap_20261211/physical/refine/volume.md#5-an-integrated-comparison). If using J36 instead, replace the right side by
$$
             C_B\big[P^{C_B}E_K(P,\Delta)+P^{-10}\big].            \tag{2}
$$
The size of $B$ and the lower cutoffs must cover the estimates invoked. Neither (1) nor (2) supplies numerical values of their constants.

For example, choose $15/16<\theta<1$ and $P=P_K\to\infty$ with $\log P=o(b_K^\theta)$. Choose $a>1-\theta$. Then an ordinary short-coupling sample **within** $e^{-b_K^\theta}$ of the unknown matched point suffices up to a uniform $o(1)$ in the total pressure difference. A grid covering all possible matched points needs $D_K^{o(1)}$ sample locations. Section 5 states the implications for a finite-size test and a version allowing exceptional couplings in J46. Section 6 separates possible improvements to the exponent using more of the local estimates.

This is a reduction. It gives no upper bound on the sampled values themselves. The estimates concern the prescribed histories at fixed $B$. They do not verify existence of those histories or the continuum reconstruction.

## 2. Precisely which comparison inputs are used

All J references below are to the sibling [refinement calculation](../yang_mills_mass_gap/circle/plaquette_gap_20261211/physical/refine/calendar.md). Use its simultaneous hypotheses on the calendar, the extra free and large-field inputs, the actual trajectory on the smaller long cube, and the local stencils on both periods. If the coefficient of the fields was selected on a different period, the [same-bare extension Y32](../yang_mills_mass_gap/circle/plaquette_gap_20261211/physical/matching/stability.md#5-consequences-for-the-choice-of-bare-parameter) or an equivalent hypothesis is needed. In particular $\beta_K$ here belongs to the long trajectory. A center obtained by tuning a separate short trajectory is not substituted.

* The fixed sampling kernels use the long $\beta_i$ even on the shorter history. Their total mass is one. The [initialization J15–J16](../yang_mills_mass_gap/circle/plaquette_gap_20261211/physical/refine/lists.md#1-the-exact-representation) **explicitly** allows the ordinary short input $u=\beta_K+t b_K$ for $|t|\le b_K^{-1/8}$ on either cube. Its regular scalar coordinate is $t$, its quadratic remainder coordinate is zero, and the unrestricted remainder has norm $\le b_K^{-1+o(1)}$ and $t$ derivative bounded by $e^{-m_K/2}$. This is all the bare-input flexibility we need.
* Use the one-step list estimates J18, their local lift J20, and the [group maps J21–J23](../yang_mills_mass_gap/circle/plaquette_gap_20261211/physical/refine/response.md#1-coordinates-and-grouping). In particular use the same prescription for both inputs of a difference, with fixed stencils and zero-extension of missing labels as there. Choose the switch at level $j_*$ with $b_K^4\le D_K/D_{j_*}\le b_K^5$ as in [J31](../yang_mills_mass_gap/circle/plaquette_gap_20261211/physical/refine/tuning.md#2-short-initialization-and-the-switch). Add the same J6 correction at this switch for every short trial. Below the switch both endpoints have a common base.
* Use the long history bound J30, shooting argument J29–J33 and the period comparison [J34–J35](../yang_mills_mass_gap/circle/plaquette_gap_20261211/physical/refine/tuning.md#4-the-second-period-and-the-two-scalar-constants). We use the proof of J34 that applies to **each** history remaining in the list domain, including its uniform control of wrap-around errors and scalar terms. Only J33 needs the exact shooting solution. Use [J36–J41a](../yang_mills_mass_gap/circle/plaquette_gap_20261211/physical/refine/volume.md) on the resulting positive pushes under the same hypotheses, including both probability estimates and the prescribed divisor for $P$.

Thus the claims below use the intermediate estimates on their indicated domains. A theorem providing pressure matching just at an existential point, without these uniform fixed-kernel maps, would not imply (1).

## 3. The shooting point stays away from the ends

For a group going from $j$ down to $i$, put $D=D_j/D_i$, so $m_i^{1000}\le D\le m_i^{4000}$ and $b_j/b_i=1+O((1+\log m_i)/b_i)$. Use the tiling into groups from J29, taking the short and common segments separately. Both are long enough for full groups at large $K$. The costs of coordinates at a boundary in the notation J21 are $|x_i|,q_i,h_i$, for the scalar, the quadratic list with vanishing affine form and the unrestricted list. Write
$$
 U_i=\max(m_i^{-1800}q_i,m_i^{1800}h_i),\qquad M_i=\max(|x_i|,U_i).
$$
For a difference with a common base [J29](../yang_mills_mass_gap/circle/plaquette_gap_20261211/physical/refine/tuning.md#1-weighted-coordinates-and-the-long-reference) gives
$$
 |x_i-x_j|\le D^{-1/10}M_j,\qquad U_i\le D^{-1/10}M_j .
$$
For a single input add $b_i^{-1/3+o(1)}$ to the second inequality. For the matched histories we can take any fixed $\sigma<1/3$ sufficiently close to $1/3$ and obtain
$$
 M_i^{\rm long}+M_i^{\rm short}\le C_{B,\sigma} b_i^{-\sigma}
 \quad\text{at their common boundaries},\qquad
                  |u_*-\beta_K|\le C_{B,\sigma} b_K^{1-\sigma}.   \tag{3}
$$
Here is the detail behind this slight sharpening of the shooting range.

For the long history induct with $M_j\le b_j^{-\sigma}$. Then $U_i=o(b_i^{-\sigma})$. The scalar bound J30 reads
$$
  |x_i|\le \mathcal L h_i+
       b_i^{-1/2+o(1)}(1+q_i+|x_i|),
$$
where $\mathcal L$ costs a fixed polylogarithm in $b_i$. Since $m_i^{1800}=b_i^{o(1)}$ the $|x_i|$ term is absorbed and $|x_i|=o(b_i^{-\sigma})$. This closes the induction for large $B$. The top remainder and any initial partial group have size at most $b_i^{-1/3+o(1)}$ by J16 and J18 as in the proof of J30.

Between $K$ and $j_*$ there are $O(\log b_K)$ groups with $b_i=b_K-O(\log b_K)$ and $\sum D^{-1/10}=o(1)$. Apply the single-input bounds from the trial $t$. The product of $1+D^{-1/10}$ is $1+o(1)$, the sum of the additive errors is $b_K^{-1/3+o(1)}$, and J6 costs only $b_K^{-1+o(1)}$ at the switch. Hence
$$
 |x_{j_*}^{\rm short}-t|+U_{j_*}^{\rm short}
      \le o(1)|t|+b_K^{-1/3+o(1)}.                                 \tag{4}
$$
The same bound holds at intervening full group boundaries. This argument on the short top segment uses only the original trial range.

Take the solution of [J32–J33](../yang_mills_mass_gap/circle/plaquette_gap_20261211/physical/refine/tuning.md#3-shooting-on-the-common-segment), with scalar difference zero at level zero. Along the common segment any nonzero scalar difference dominating the two other weighted differences would keep its sign and continue to dominate strictly by J29. Therefore at every boundary, including $j_*$, the maximum on the difference equals its nonscalar part. At $j_*$ this bounds the scalar difference by $U_{j_*}^{\rm short}+U_{j_*}^{\rm long}$. Combining (4) and the long bound gives $|t|\le o(1)|t|+O(b_K^{-\sigma})$. Now (4) controls all intervening short boundaries, and J29 contracts the common-segment difference by $D^{-1/10}$ per group. This proves (3).

In particular $|t|=o(b_K^{-1/8})$ since $\sigma>1/8$. The matched trial has room for perturbations in J16. This deduction does not require the scalar shooting function to be differentiable or one-to-one.

## 4. Propagating the nearby trial

Use a difference between two **short** inputs, the matched one and its perturbation. Write the difference coordinates $x,q,h$ at the fine end of a group and $x',q',h'$ at the coarse end. Fix
$$
         a<c<\nu/2,\qquad 0<\nu<1/8.
$$
By J23, on inputs whose individual coordinates are at most $b_i^{-\nu}$, with $e=b_i^{-\nu/2}(|x|+q+h)$,
$$
 \begin{aligned}
 |x'-(b_j/b_i)x|&\le D^{0.30}h+e,\\
 q'&\le D^{0.30}(|x|+h)+D^{-0.65}q+e,\\
 h'&\le D^{-1.4}h+e .
 \end{aligned}                                                     \tag{5}
$$
Use a different norm on these differences,
$$
          W_i=\max(|x_i|,m_i^{-1800}q_i,b_i^c h_i).
$$
The scalar output in (5) is bounded by $(b_j/b_i+b_i^{-c+o(1)}+b_i^{-\nu/2+o(1)})W_j$. The weighted quadratic output is $o(W_j)$ because $D^{0.30}\le m_i^{1200}$, $D^{-0.65}\to0$ and $m_j/m_i\to1$. The weighted unrestricted output is bounded by $(D^{-1.4}+b_i^{c-\nu/2+o(1)})W_j$. Here and below the little-oh factors multiply the norm, including when the norm vanishes. Increasing $B$ if needed, this gives
$$
              W_i\le (b_j/b_i)(1+b_i^{-a})W_j .                    \tag{6}
$$
The switch adds identical lists to the two trials, so causes no increase in the difference.

Initially $W_K\le |\Delta|/b_K$ by J16. Since $D_{i+1}/D_i\ge3$, successive $b_i$ differ by at least $\xi\log 3$. Summing $b_i^{-a}$ over group boundaries costs at most $C_B b_K^{1-a}$. The leading ratios in (6) telescope. Thus throughout the calculation
$$
       W_i\le b_i^{-1}|\Delta|\exp(C_B b_K^{1-a}).                \tag{7}
$$
The assumption $A_K|\Delta|\le b_K^{-2}$ makes these errors smaller than the slack in the individual domains, even after multiplication by $m_i^{1800}$. Indeed the matched coordinates at high levels are $O(b_i^{-\sigma+o(1)})$ by (3)–(4), with $\sigma>\nu$. The strict smallness margins at the remaining levels are those of J29–J33. Induct on the first possible violation to justify (5) at each step. Thus even the perturbed short input actually reaches the bottom. At zero the conversion from $W_0$ to absolute list norm costs only a fixed constant by J21. No power of the number of fine lattice sites occurs here.

For clarity, compare the two periods separately for each endpoint. At the long endpoint use J34 as given. At the perturbed short endpoint use the same local lift argument as J34. The inputs at $K$ use the identical perturbed bare coefficient on both periods, and the kernels, switch, and stencils are identical. By J20 a fresh error at a step into level $i$ costs $C\exp(-c P D_i/R_i)$ in the local lists and scalar per output site, where $R_i$ is the polylogarithmic cover radius. The propagation bound in J34, including the volume recovery $D_i^4$ for scalars, sums these errors at zero by
$$
        \sum_i C_B\exp[C_B(1+\log D_i)^2-cP D_i/R_i]
                     \le C'_B e^{-c'_B P}.
$$
The estimates at intermediate boundaries likewise keep the larger-period calculation in the domain by the strict margin on the smaller cube. This argument uses the controlled lists for the chosen perturbed trial, with no condition on its final scalar coordinate. In particular the small difference of **vacuum scalars between periods for the same endpoint** is preserved. The difference of vacuum scalars between the two ultraviolet endpoints can be large.

At the smaller period use J33 and (7) to compare long and perturbed short lists at zero. At the larger period add the two local lift errors by the triangle inequality as in J35. On each cube this gives an absolute difference at most $C_B E_K(P,\Delta)$ with a common level-zero base. The hypotheses used in J36–J41a hold for the perturbed history by the same bounds. Both pushes are positive Wilson pushes, the level-zero regular lists are in the same small domain, the last step retains the forced-list estimate J18, and the sampling cones and symmetries are unchanged. In particular the sparsity argument applies under **both** normalized laws. Apply J41a to the integrals after removal of the vacuum scalars. In $d$ the scalar terms at each endpoint separately cost at most $16P^4 C_B e^{-c_B P}$ by the preceding lift. This proves (1), and J36 gives (2).

## 5. Sufficient tests

### A grid without action means

For each $K$ take an interval $I_K$ containing all possible $u_*$ for the prescribed long endpoints $N\ge K$ at $P=P_K$. By J3 and the original shooting range one can always use $[b_K/2-b_K^{7/8},2b_K+b_K^{7/8}]$ for large $K$. In an asymptotic family, J3 gives $u_*/b_K\to1$ uniformly. If information on the possible long centers is available, (3) allows smaller intervals around them. Covering too broad an interval can demand small pressure at coefficients far from the physical problem.

Suppose $P_K\to\infty$, $\log P_K=o(b_K^\theta)$, and $15/16<\theta<1$. On an unbounded subsequence of $K$, suppose one can find a finite set of samples so every point of $I_K$ is within $e^{-b_K^\theta}$ of a sample and
$$
          \max_{u\ \mathrm{sampled}} d(P_KD_K;u)
                \le 0.0643217-\epsilon                         \tag{8}
$$
for a fixed $\epsilon>0$. A uniform grid at this spacing over an interval of length $O(b_K)$ uses $O(1+b_K e^{b_K^\theta})=D_K^{o(1)}$ locations. It suffices to have a successful sample near each possible matched point. The proof does not give interpolation between arbitrary grid points.

By (1) or (2) choose **one** $K$ so large on this subsequence that the comparison error is below $\epsilon$ uniformly in $N\ge K$, and $P_K D_K\ge40000$. Keep $K,P_K$ fixed thereafter. [The finite two-cube criterion](WILSON_FINITE_ENTROPY.md#6-two-cubes-at-a-finite-mesh) gives
$$
  D_N\,\gamma_{\beta_N}(L)\ge\frac{3}{500P_K}
                 \quad(N\ge K,\quad L\ge 2P_K D_N) .             \tag{9}
$$
Here $L$ is the spatial side in bare ticks. The half-period thermal conclusion and the [signed slab estimate](WILSON_SLAB_PERIODS.md#4-observations-up-to-half-the-period) apply as well. The same implication works for a single specified $K$ with a verified bound on the error and the domain in (1) or (2). Without explicit constants the grid size is an asymptotic statement. Counting locations does not bound the cost of obtaining a certified partition integral at any one of them.

There is a second tradeoff. Replace $0.0643217$ in (8) by $0.06560$ with the same positive margin and require $P_KD_K\ge400000$. The [three-entropy test](WILSON_DELAYED_ENTROPY.md#1-conditional-bounds) then gives (9) with $0.0013/P_K$ on the right. This changes only the last finite-size implication.

### Exceptional bare coefficients in the thermal target

Let $\mathcal R(u)$ be [J43](../yang_mills_mass_gap/circle/plaquette_gap_20261211/physical/refine/criterion.md), the least integer clock $t$ at which the excited Perron-normalized trace on the spatial $2t$ cube is at most $10^{-4}$, with value $+\infty$ if no such clock exists. A consequence of (1) allows exceptions to the uniform target J46.

Fix $\delta>0$ and $0<\epsilon<1$. Choose $\lambda>0$ sufficiently small that
$$
          4\lambda<\alpha_B\min(1/12,\delta\xi).                 \tag{10}
$$
On an unbounded sequence of $K$ suppose the set
$$
         \left\{u:\ \mathcal R(u)\le
               \exp[(1+\lambda/2)u/\xi]\right\}                 \tag{11}
$$
meets every interval of radius $e^{-\delta b_K}$ centered in $[(1-\epsilon)b_K,(1+\epsilon)b_K]$. In particular this holds if on the **slightly larger** band $[(1-2\epsilon)b_K,(1+2\epsilon)b_K]$ with $\epsilon<1/2$ the bad set has Lebesgue measure at most $e^{-\delta b_K}$. One can equivalently use a smaller inner band. No bound on $\mathcal R$ at every matched coefficient is demanded.

Take $P_K\asymp D_K^\lambda$ rounded to the fixed divisor. J3 places each matched point in the inner band eventually. Choose any neighbor satisfying (11) within $e^{-\delta b_K}$. It obeys $u=(1+o(1))\xi\log D_K$ uniformly. Hence $t=\mathcal R(u)\le D_K^{1+3\lambda/4}$ eventually. By the [spatial enlargement and doubling argument J44–J45](../yang_mills_mass_gap/circle/plaquette_gap_20261211/physical/refine/criterion.md#1-a-finite-volume-amplification),
$$
             d(P_K D_K;u)\longrightarrow0
                   \quad\text{since }P_KD_K/t\to\infty .
$$
This convergence is uniform since J45 depends only on the size ratio. Also $A_K e^{-\delta b_K}=D_K^{-\delta\xi+o(1)}$. Condition (10) makes (1) tend to zero, including the $P_K^4$ factor. Therefore $d(P_K D_N;\beta_N)\to0$ uniformly over $N\ge K$ on the chosen subsequence. Fix one successful $K$ and apply the same finite-size argument as for (9).

In contrapositive form, failure of a uniform positive large-volume physical transfer bound in this family would require, for every sufficiently large $K$, a whole interval of radius $e^{-\delta b_K}$ near $b_K$ where (11) fails. Here $\delta$ can be arbitrarily small and fixed, with $\lambda$ then chosen by (10). The coefficient at the center may vary with $K$. A full-measure set of successful coefficients would meet every such interval. An asymptotic density of one by itself need not do so.

For the continuum-field conclusion in either test one still needs common bare parameters for the fields, the ordered limiting and approximation hypotheses and the reconstruction argument of [the physical criterion](../yang_mills_mass_gap/circle/plaquette_gap_20261211/physical/refine/criterion.md#2-the-reduction). The procedure keeps the successful physical side fixed during further refinement.

## 6. Sharper meshes with finer local estimates

The preceding argument used (5) exactly in the range stated in J23. Here is a distinction between that result and what can be obtained by using more detailed estimates from the proof. The following additional inputs are specified to make the dependence on the implementation clear.

**Using the derivative estimates behind J18.** In the same fixed-stencil list norms assume, in addition, the bounds
$$
  \|D\Phi_i(0)-\mathsf H_i\|\le b_i^{-1/3+o(1)},\qquad
  \sup_{\|F\|\le b_i^{-1/8}}\|D^2\Phi_i(F)\|\le\mathcal L .       \tag{12}
$$
Here $\Phi_i$ acts on lists, with the vacuum scalar stored separately, and $\mathsf H_i$ is the centered linear map J17. Use the bounds on the actual list splittings used for differences. These are the derivative estimates argued in [the proof of J18, §4](../yang_mills_mass_gap/circle/plaquette_gap_20261211/physical/refine/lists.md#4-difference-estimate-and-spatial-information-retained-by-the-expansion), where the analytic variables are input coefficients. Also take the leading estimates **before** the last telescoping loss in [the proof of J23, §5](../yang_mills_mass_gap/circle/plaquette_gap_20261211/physical/refine/response.md#5-counts-and-the-remainder-in-the-full-map). For the composed linear map these give (5) with a remainder $b_i^{-1/2+o(1)}(|x|+q+h)$, including the absolute remainder $\mathcal L m_i^3 D^{-13/8}h$ absorbed by $D^{-1.4}h$. These are intermediate analytic estimates of that proof. They do not follow from the final numerical exponents of J18 and J23 alone.

With these inputs (1) holds for every $0<a<1/3$, and the first test in §5 works for every $2/3<\theta<1$. Indeed choose
$$
                  a<c<\tau<\sigma<1/3,\qquad \tau>1/8.
$$
The matched coordinates satisfy (3) and the perturbed trial will stay in the domain $\max(|x_i|,q_i,h_i)\le b_i^{-\tau}$ by the same induction as in §4. A group input of this size has absolute list norm $b_i^{-\tau+o(1)}$ or less by J21. All intermediate lists have the same bound by J18 at zero, $\|\mathsf H_k\|\le\mathcal L$, (12) and the $b_i^{o(1)}$ total cost of multiplying polylogarithmic factors within a group. In particular these lists are in the ball of (12). Along the segment joining two such lists, (12) bounds the derivative difference from $\mathsf H_k$ by $b_i^{-\tau+o(1)}$. Telescoping the full group against the product of the linear maps therefore costs at most $b_i^{-\tau+o(1)}(|x|+q+h)$. All this difference is in the unrestricted list by the splitting in J23. Combining with the leading estimates just specified gives (5) with this smaller remainder. Now (6)–(7) follow since $c<\tau$. The remaining steps are unchanged.

**A further conditional variant.** Suppose the same local construction is available with $1/3$ in the zero-input bound J18 and in the first bound of (12) both replaced by some $1/3<\kappa<1/2$. Require the same uniform estimates on both periods, in particular J20, J30, the leading linear estimates just used, and the lift and volume arguments. Then the same proof gives (1) for every $a<\kappa$ with $a>0$. To check (3) use $\sigma<\kappa$ instead. The single-input error at a full or partial group is then $b_i^{-\kappa+o(1)}$ by the zero-input estimate, while the independent J30 error is still $b_i^{-1/2+o(1)}$. At the switch $b_K^{-1+o(1)}$ is smaller as well. The sign and contraction argument for the shooting solution is unchanged. Use $\tau<\sigma<\kappa$ in the preceding paragraph. Under such inputs for every fixed $\kappa<1/2$ sufficiently close to $1/2$, meshes with $\theta>1/2$ would suffice.

A possible source for this last strengthening is the **auxiliary logarithm clip** in [the step construction, §4](../yang_mills_mass_gap/circle/plaquette_gap_20261211/physical/refine/rows.md). Its chosen size is $b^{-1/3}$. The clear-region estimate J12 is $b^{-1/2+o(1)}$, suggesting a clip $b^{-\kappa}$. This variant requires retaining all the expanded-list and marked-region estimates for that changed splitting. We have not verified them here and do not use this variant in §§1–5.

The unresolved dynamical issue even after these reductions is a bound on the ordinary short pressure or the location of good thermal clocks at large bare coupling. All estimates in this note concern the cost of transferring such information to the actual longer histories.
