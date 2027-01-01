# Choosing Wilson trials with small scalar susceptibility

[Cell curvature](WILSON_CELL_CURVATURE.md) · [Companion history](../yang_mills_mass_gap/circle/plaquette_gap_20261211/physical/history.md) · [Short pressure](../yang_mills_mass_gap/circle/plaquette_gap_20261211/physical/rows/uniform.md) · [Checks](scripts/wilson_sequence_selection.py) · [Record](data/wilson_sequence_selection.json)

The prescribed target fixes **one** bare coupling within the pinned recursion. Its nearby trials give a separate conclusion. A vanishing change of the level-zero target can preserve the construction's limiting separated field correlations and force small elementary action susceptibility. Under a uniform short-pressure hypothesis one choice works on **every comparable comparison box** at one bare coefficient.

**Update at the prescribed coefficient.** [The unreset response estimate](WILSON_VACUUM_RESPONSE.md) controls the scalar isolated in §6 under the additional pinned one-step estimates. [Leading susceptibility](WILSON_VACUUM_LEADING.md) then gives $b^2 f_n''(b)\to9/2$ on the reference cube. The nearby argument below uses fewer analytic inputs.

## 1. Result and hypotheses

Use the ordinary periodic isotropic four-dimensional $SU(2)$ Wilson action. Let $p$ index the construction's reference period $P=P_p$ and let $D=D_N\ge3^N$ be ticks per physical unit. Fix the schedule and write $B$ for its prescribed level-zero coupling. For this recursion write $b_{Np}(x)$ for the bare coefficient reaching level-zero target $B+x$. The variable $x$ is in a fixed neighborhood of zero. The physical reference cube has tick side $PD$.

Use the family in the [pinned source](https://github.com/yang-mills-group/YM/tree/55ba9fc36293b3f4d52c6b1f813169a0be76ee98/submissions/openai-20261028/submission/YM) identified by the companion history note. File and declaration names below refer to that tree. We take its stated real-trial, gain and separated-correlation results as inputs. We inspected the source statements without rebuilding that formalization. Section 3 specifies the extra pressure input. Simultaneous use requires the hypotheses for the **same** family.

For a rectangular torus $Q$ of $V_Q$ lattice sites put
$$
 f_Q(b)=V_Q^{-1}\log\int e^{b S_Q}\,dU,\qquad
 S_Q=\sum_{p'\subset Q}W_{p'},\qquad
 \chi_Q=f_Q''=V_Q^{-1}\operatorname{Var}_b S_Q ,
$$
with probability Haar and fundamental half traces. A linear Wilson subtraction cancels in all second differences. Write $\ell=1+\log D$. There is a deterministic sequence $u_N\in[0,1]$, the same for every fixed period index, such that with
$$
        x_N=u_N\ell^{-1/32},\qquad b=b_{Np}(x_N),
$$
for each fixed $p$ and every fixed $0<c<C<\infty$ we have eventually
$$
 \boxed{\displaystyle
  \sup_{cD\le n_i\le CD}\chi_{(n_1,n_2,n_3,n_4)}(b)
                   \le C_{c,C}\ell^{-15/16}.}                     \tag{1}
$$
Thresholds can depend on $p,c,C$. The conclusion for just the reference cube needs no short-pressure input, allowing a constant depending on $P$. The target may also be kept much closer. For almost every **one** $u\in[0,1]$, taking $x_N=u\ell^6/D$ gives the simultaneous upper bound $C_{c,C}D/\ell^3$ eventually for every fixed $p$.

Consequently on a comparable even cube the fraction of squared weight through any fixed physical energy $E_*$ in [the cell estimate (2)](WILSON_CELL_CURVATURE.md#1-the-scalar-estimate) is at most $C_{c,C,E_*}\ell^{17/16}/D$ under (1), and $O_{c,C,E_*}(1/\ell)$ under the closer choice. Here $\theta=E_*/D$, $b\asymp\ell$, and the spatial cell coefficients must satisfy the noncancellation hypothesis there. The unnormalized estimate applies to arbitrary weights. These comparisons concern the trial action density. They give no exclusion for general scalar fields.

## 2. How far a trial moves the bare coefficient

Use the family of `FullVolume/Finale/Program.lean`, in particular `Jewel.primary`, `Jewel.unique`, `Jewel.tuning` and `Jewel.serves`. Success is for the fixed recipe `T.L.tunes`. Its real target is $B+s\,\mathrm{beamWidth}$ with $|s|\le1$ and positive width independent of $N,p$. Uniqueness at $s=0$ leaves no adjustable offset at **exact** $B$. Analytic dependence alone would allow the image of a trial interval to be very short. We need a quantitative inverse bound.

Write
$$
 H_i=B+\xi\log D_i,\qquad r_i=H_i^{31/32},\qquad g=1/128 .
$$
Here $\xi>0$ and $D_0=1$. For two trials let $d_i$ be the difference of their actual coefficients at level $i$. Let $z_i$ denote distance in the normalized scalar coordinate `pitch`, and $y_i$ the norm of their difference of activity coordinates in the common completion `realm`. The source gives the following inequalities.
$$
 \begin{aligned}
 z_i &\le |d_i|/r_i,& y_N&\le8g z_N,\\
 y_i&\le8g\max(z_{i+1},y_{i+1}),&
 |d_i-d_{i+1}|&\le 4a_i\max(z_{i+1},y_{i+1}),\\
 a_i&\ge0,&\sum_{i<j}a_i&\le g r_j .
 \end{aligned}                                                     \tag{2}
$$
The declarations are under `FullVolume/`.

* `Table/Atlas.lean` defines `normedWidth` and `salary`. The latter is $r_i$. In `Gain/Cannon.lean`, `riseB` expresses $|d_i|$ as $r_i z_i$ times the sum of two `due` values, each at least $17/20$ by `dueP`.
* Use `bootD` in `Gain/Motion.lean` at the finest level and `ticket` in `Gain/Rate.lean` at the other steps. These are the local inequalities used in `beauty_last` and `beauty` of `Gain/Cannon.lean`, **before** replacing the input distance by a maximum over the entire trajectory. The isometry `hope` identifies that distance with $\max(z_{i+1},y_{i+1})$. The scalar output difference is the difference of `owed` at step $i$, equal up to sign to $d_i-d_{i+1}$ by subtracting consecutive instances of `strideB`.
* The cost $a_i$ is `stow`, twice `fn`. The scalar bound in `ticket` uses $8\,\mathrm{fn}$. The prefix budget is `Search.radiusB` in `Gain/Motion.lean` and `Amp/Shelf.lean` fixes `glint` at $g$.

Put $M_i=\max_{i\le j\le N}|d_j|$. Since $8g<1$ and the $r_i$ increase, descending induction gives $\max(z_i,y_i)\le M_i/r_i$. Thus $M_i\le(1+4a_i/r_{i+1})M_{i+1}$. With $A_j=\sum_{i<j}a_i$,
$$
 \sum_{i<N}\frac{a_i}{r_{i+1}}
 =\frac{A_N}{r_N}+\sum_{j=1}^{N-1}A_j(1/r_j-1/r_{j+1})
 \le g(1+\log(r_N/r_0)).
$$
Use $1-t^{-1}\le\log t$ for $t\ge1$. Taking the product and using $1+z\le e^z$ yields
$$
 \boxed{\displaystyle
 |b_{Np}(x)-b_{Np}(x')|\ge
 e^{-1/32}(r_0/r_N)^{1/32}|x-x'| .}                              \tag{3}
$$
The comparison for $N=0$ is immediate. The inverse is Lipschitz with constant $O(\ell^{31/1024})$ uniformly in $p$. Continuity and injectivity give an interval image. No choice of sign of the derivative is needed. The coefficients throughout this interval lie between $3H_N/4$ and $5H_N/4$ by `Contest.bound`.

Both trial offsets in §1 also give a **vanishing bare shift**. For this direction retain the factor $17/10$ in $|d_i|\ge(17/10)r_i z_i$. We claim $y_i\le z_i$ by descending induction. It holds at $N$. If it holds at $i+1$ then
$$
 |d_i-d_{i+1}|\le\delta_i |d_{i+1}|,\qquad
 \delta_i=\tfrac{40}{17}a_i/r_{i+1}\le 5/272.
$$
The upper bound $|d_i|\le(23/10)r_i z_i$ gives $z_i\ge (1-5/272)(17/23)z_{i+1}\ge8g z_{i+1}\ge y_i$. Hence
$$
 |d_N|\le|d_0|\prod_{i<N}(1-\delta_i)^{-1}
  \le |d_0|\exp(3g(1+\log(r_N/r_0)))=O(\ell^{93/4096}|d_0|),
$$
using $-\log(1-\delta_i)\le\delta_i/(1-5/272)\le3a_i/r_{i+1}$. The exponent is strictly below $1/32$.

## 3. One pressure test for every comparison box

For the simultaneous conclusion use the following input at each of three bare coefficients $b,b\pm h$. At a fixed sufficiently small physical side $c'>0$ assume the excess of the log partition over the infinite-volume bulk is bounded uniformly in $N,p$ on the trial interval. To allow arbitrary $c$ in (1) assume this for each fixed $c'>0$. For a single such side $c'<1$ it suffices to take $c>c'$. By monotonicity of the ordinary Wilson pressure in each length, throughout $cD\le n_i\le CD$ and on a chosen comparison cube $Q_0$ of side $D$,
$$
     0\le f_Q(t)-f_\infty(t)\le K_c D^{-4},\qquad t=b,b\pm h,     \tag{4}
$$
using $c'<\min(1,c)$. Here the bulk is evaluated at $t$ each time. No equality of the three bulks is assumed.

A sufficient input is [RC37](../yang_mills_mass_gap/circle/plaquette_gap_20261211/physical/rows/uniform.md) with its analytic single-history hypotheses for these trials. To see the relevance of the nearby recursion, the argument for RC37 only retains levels $h'\ge H>i\ge0$ in RC39, since $r_i=4$ in that note's length notation and $T_0^{0.12}>4$ can be imposed. The other cases use the bounded bare action. The exact endpoint $\beta_0=B$ is unused on these retained levels. Their hatted schedule stays fixed. The pointwise pushes, bands and represented estimates use the actual trial coefficients and common recipe, as in `Travel.active`, `Travel.roads` and the per-step construction of `FullVolume/Stage/Rods.lean`. In invoking RC37 we still assume the required slow calendar, reference geometry, local and posterior estimates on this family. The existence of an analytic family on its own does not establish those hypotheses. An A6 estimate given **only at the central coefficients** is insufficient for this step.

Define the second difference $\Delta_h f(b)=f(b+h)+f(b-h)-2f(b)$. Suppose
$$
      h=D^{-2}/\sqrt{T},\qquad \Delta_h f_{Q_0}(b)\le T h^2=D^{-4}.
                                                                    \tag{5}
$$
Equation (4) gives $\Delta_h f_Q(b)\le(1+4K_c)D^{-4}$. For independent copies $S,S'$ of the total action statistic in $Q$ at $b$,
$$
  1+h^2 V_Q \chi_Q(b)
   \le \mathbb E_b\cosh(h(S-S'))
   =\exp(V_Q\Delta_h f_Q(b))
   \le \exp(C^4(1+4K_c)).
$$
The first inequality uses $\mathbb E (S-S')^2=2V_Q\chi_Q$. Since $V_Q\ge c^4 D^4$, this proves $\chi_Q(b)\le C_{c,C}T$. The number of boxes never enters. At the exact prescribed coefficient one can use (5) there if available. For the single reference cube with no pressure assumption one can take $Q_0$ to be that cube and apply the same cosh inequality directly, allowing a constant depending on $P$.

## 4. Selecting the common sequence

The formula $\Delta_h f(b)=\int_{-h}^h(h-|v|)f''(b+v)\,dv$ gives $\int_{\mathbb R}\Delta_h f\le12h^2$ for any box. We use also a weak-coupling refinement. Uniformly in the box, for large $t$,
$$
      6t-C\log t\le f_Q(t)\le6t .
$$
For the lower bound place all four links per site in Haar balls of radius $t^{-1/2}$ about the identity. Each ball has mass at least $c_0t^{-3/2}$ on the three-sphere. Each face then has chord at most $4t^{-1/2}$ and half trace at least $1-8/t$. Convexity and the secant from $t/2$ to $t$ give
$$
       \int_t^\infty f_Q''\le 6-f_Q'(t)\le C\log(t)/t.
$$

Take $x=u\rho_N$, $0\le u\le1$, with $\rho_N$ as in either choice of §1. By (3) the exceptional measure in $u$ for failing (5) is at most
$$
 C\frac{\ell^{31/1024}}{\rho_N T}\frac{\log\ell}{\ell}.          \tag{6}
$$
Indeed the three coefficients lie above a fixed multiple of $\ell$ for large $N$, so integrate the triangular formula over that tail and use Markov's inequality. Pull the bad set back using the inverse Lipschitz estimate. The same (3) on a larger fixed target interval ensures that both $b\pm h$ are in the available trial image for large $N$. At each probe every comparison box uses the **same** bare coefficient as the reference. No shooting at any auxiliary size occurs.

For $\rho_N=\ell^{-1/32}$ and $T=\ell^{-15/16}$, (6) is $O(\ell^{-1/1024}\log\ell)$. Choose a common $u_N$ avoiding the bad sets for the first $\lfloor\ell^{1/2048}\rfloor$ period indices, using a union bound. One may include both choices of $Q_0$ per index. The bound is uniform in $p$ and the union has measure tending to zero. For the finitely many initial failures choose zero. This yields (1) for every fixed index. For $\rho_N=\ell^6/D$ and $T=D/\ell^3$, even the crude total integral gives a summable $O(\ell^{-3+31/1024})$ since $D_N\ge3^N$. Borel–Cantelli and a countable intersection over $p$ prove the second claim.

## 5. Which construction limits are preserved?

Fix $p$ before refinement. In `FullVolume/Finale/Program.lean`, `Travel.flight` gives target $B+s\,\mathrm{spin}\,\mathrm{beamWidth}$ with positive fixed radius for this $p$. The center is the original family by `milestones`. The trial at $x_N$ eventually lies in this chart and uses the unique corresponding bare coefficient by `active` and `Jewel.unique`. Its field insertions use the actual trial calibration in `Travel.price`.

For any fixed finite field program on a compact set of separated points, `Travel.payments` and `FullVolume/Finale/Atlas.lean` (`Spending`, `TargetSpace`) allow a further fixed positive shrink $w$. The resulting coordinate $s_N=x_N/(w\,\mathrm{spin}\,\mathrm{beamWidth})$ tends to zero. Uniform convergence on an interior compact disk gives the central limit at this varying parameter. For uniformity in position use the same assertion for the next parameter derivative. Its limit is bounded uniformly on the compact patch and disk by uniform approximation with a fixed sufficiently fine spatial interpolant, a finite interpolation of analytic data. Indeed at fixed mesh and on a compact spatial patch only finitely many vertices enter, and the equality with this interpolation extends from the real interval by uniqueness. The mean value bound on the real segment then controls the change from $0$ to $s_N$. The same conclusion holds for the specified smears by their locally uniform convergence. Thus these ordered readings are unchanged along the same subsequent period extraction. There is no claim for collisions, a growing field program or an exchange of the limits.

This argument does **not** identify the unrenormalized microscopic actions, excess pressures or curvatures of the new and original sequences. Both choices have vanishing bare shift by the direct estimate in §2.

## 6. Where an exact-center Fisher zero must occur

This section uses the full real trial coordinate $s$ of §2, with $x=s\,\mathrm{beamWidth}$, and its complexification $z$. Fix $p$. Write $\mathcal B_N(z)$ for the analytic bare coefficient, $t_N=\mathcal B_N(0)$ and $Z_N(t)$ for the fine reference partition with the positive Wilson price $6V-S$, $V=(PD)^4$. The change of linear subtraction does not move zeros. On real trials the exact push gives
$$
      Z_N(\mathcal B_N(s))=\exp(P^4 v_{Np,0}(s))\,Q_N(s),           \tag{7}
$$
where $Q_N$ integrates the **level-zero** representation with its field-independent scalar removed.

**A uniform disk for the stripped factor.** The following is an analytic consequence of the source bounds at fixed $p$. In `FullVolume/Stage/Coup.lean`, `coupons` gives real power series with sum of coefficient norms at most $1$ for the activity coordinate at each level and at most $16H_i$ for its coupling. See `FullVolume/Amp/Cot.lean` for the $\ell^1$ convention. At zero level the coupling is affine in this parameter. The paths, threshold and label layout at fixed $N,p$ are common to the trial curve.

Here is why the completion in that statement is sufficient. For level zero, take the linear evaluation map from `Home` to the sequence of masked regular occurrences and forced values, each in the sup norm on bounded measurable functions of the coarse field. The sum over all labels of those sup norms is bounded by $C_B P^4$ times the `Home` norm. Indeed `FullVolume/Table/Tabs.lean` (`Show.budget`), `Table/Vars.lean` and `RG/Activities.lean` bound the regular terms at derivative order zero on their healthy sets, and the forced terms everywhere. The mask gives zero on the remaining regular inputs. Sum the site budgets, using nonempty supports and weights at least one. This gives a bounded map into the $\ell^1$ sum of the sup spaces, extending to the completion used by `realm`. This argument needs no off-mask regular values.

Consequently the resulting complex series have total absolute sup bound $C_B P^4$ on $|z|<1$. If $k_j$ are the bounds for forced entries, the sum of absolute gas products is at most $\prod_j(1+k_j)\le\exp(\sum_j k_j)$. Eligibility and exact coverage depend only on the fixed layout, masks and field. The regular sum has the same absolute convergence before exponentiation. The path action, affine in the coupling, is bounded by $C_B P^4$ there by the fixed level-zero path budgets. Uniform summation and Haar integration give a holomorphic $Q_N(z)$ with $|Q_N|\le C_{B,p}$ independent of $N$. At the real center `FullVolume/Scalar.lean` (`saved` at $m=0$) gives $Q_N(0)\ge c_{B,p}>0$. Cauchy's estimate thus gives
$$
                |Q_N(z)|\ge c_{B,p}/2\qquad (|z|\le r_p)
$$
for some $0<r_p<1/2$ independent of $N$. There is no radius asserted uniformly as $p\to\infty$.

**The scalar left over.** Thus $\mathcal V_N(z)=Z_N(\mathcal B_N(z))/Q_N(z)$ is holomorphic in this disk and agrees with $\exp(P^4v_{Np,0}(s))$ on its real interval. All zeros of the composed partition there belong to $\mathcal V_N$. A complex exponential of a holomorphic $v$ would have no such zeros. The source defines the reset scalar using a **real** logarithm of the flat-field push in `UVNext/COUPLING_RESET/Reset.lean`. The analytic convergence of `FullVolume/Glide/Vac.lean` (`Winter`) omits $v$. RC37 uses positive real probability laws, and `Travel` continues normalized separated field readings. These statements do not supply a holomorphic logarithm of $\mathcal V_N$ on the fixed disk.

For a quantitative criterion put $\gamma=31/1024$. Suppose $\mathcal V_N$ is zero-free for $|z|<\eta_N\le r_p$. By (3) and the uniform bare coefficient norm $16H_N$ in `coupons`,
$$
 |\mathcal B_N'(0)|\ge c\ell^{-\gamma},\qquad
 |\mathcal B_N(z)-t_N-\mathcal B_N'(0)z|\le C\ell |z|^2
                           \quad(|z|\le1/2).
$$
Use a circle of radius $r=c'\min(\eta_N,\ell^{-1-\gamma})$ with $c'$ small. The remainder is at most a quarter of the linear modulus. By Rouché, every point within $\frac12|\mathcal B_N'(0)|r$ of $t_N$ is attained inside. Hence the reference partition is zero-free in a bare disk of radius
$$
        R_N=c''\ell^{-\gamma}\min(\eta_N,\ell^{-1-\gamma}).
$$
On this disk let $L(z)=V^{-1}\log[Z_N(t_N+z)/Z_N(t_N)]$ with $L(0)=0$. The real-part bound
$$
 \Re L(z)\le V^{-1}\log[Z_N(t_N-|z|)/Z_N(t_N)]
         \le C R_N\log\ell/\ell
$$
follows from the positive price and the real slope bound in §4. The second Taylor coefficient is at most twice the real-part upper bound divided by $R_N^2$ in modulus. This follows by taking the second Fourier coefficient of the nonnegative difference between the upper bound and $\Re L$ on circles and increasing their radii to $R_N$. Therefore
$$
       \chi_{\rm ref}(t_N)\le C\log\ell/(\ell R_N).
$$
In particular **$\eta_N D/(\ell^{1+\gamma}\log\ell)\to\infty$ suffices** for the normalized cell weight at every fixed physical energy to vanish at the exact central coefficient on this reference cube. Conversely if that weight stays bounded below along a subsequence, $\mathcal V_N$ must have a zero within $O(\ell^{1+\gamma}\log\ell/D)$ there. This reduction uses no comparison of derivatives between two volumes.

For an obstruction to inference from pressure magnitude alone, consider the abstract factor $1+\exp(V_Q(b-b_*))$. It is a positive transfer trace along every axis with the exponent split over the slices. Its log excess above $V_Q\max(0,b-b_*)$ is between zero and $\log 2$ on every rectangle. Its slope per site is between zero and one, yet its curvature per site at $b_*$ is $V_Q/4$ and its nearest zeros are $b_*\pm i\pi/V_Q$. Appending such a factor independently of observed variables preserves their normalized correlations. This example is outside the Wilson recursion and only illustrates a limitation of the pressure and observation data. The separate [pre-subtraction estimate](WILSON_VACUUM_RESPONSE.md#3-the-signed-budget-at-identity) controls this scalar for the cited Wilson construction. An [alternative insertion argument](WILSON_VACUUM_INSERTION.md) gives a second route to the trial disk. Neither argument proves the mass gap.

The [finite checks](scripts/wilson_sequence_selection.py) cover the prefix algebra, the exponents, the two-copy moment comparison and the local inversion constants. They do not verify the upstream or companion analytic hypotheses.

