# The prescribed Wilson vacuum and a disk without Fisher zeros

[Sharp leading term](WILSON_VACUUM_LEADING.md) · [Independent insertion argument](WILSON_VACUUM_INSERTION.md) · [Trial family](WILSON_SEQUENCE_SELECTION.md) · [Explicit token](WILSON_VACUUM_TOKEN.md) · [Cell curvature](WILSON_CELL_CURVATURE.md)

Fix a physical period index $p$ in the ordinary periodic four-dimensional $SU(2)$ Wilson construction. The elementary scalar susceptibility at the **prescribed** coefficient tends to zero on the reference cube. The key is a signed estimate on regular functions **before** the update subtracts their values at the identity. This estimate also controls the logarithm of the scalar discarded by that update.

This is a mathematical deduction from statements in the [pinned source](https://github.com/yang-mills-group/YM/tree/55ba9fc36293b3f4d52c6b1f813169a0be76ee98/submissions/openai-20261028/submission/YM). We use the same real recipe, trial and gain inputs as [Trial family §§1–2 and 6](WILSON_SEQUENCE_SELECTION.md), including the unreset estimates specified below. We inspected the source at that revision without rebuilding the upstream formalization. We do not assume a complex extension of the real densities, a posterior mixing bound, or a pressure comparison between periods.

## 1. Statement

Put $W_i=(P_p D_i)^4$, $H_i=B+\xi\log D_i$, $D=D_N$, $\ell=1+\log D$, $\gamma=31/1024$. The level-zero target in the real trial coordinate $s\in[-1,1]$ is $B+s\,\mathrm{beamWidth}$. Denote the level-$i$ coefficient by $\beta_i(s)$, its bare endpoint by $\mathcal B_N(s)=\beta_N(s)$ and the prescribed bare coefficient by $t_N=\mathcal B_N(0)$. Write
$$
 Z_N(b)=\int\exp[-b(6W_N-S)]\,dU,\qquad
 S=\sum_{\text{plaquettes }a}\tfrac12\operatorname{Tr} U_a,\qquad
 \chi_N(b)=W_N^{-1}\operatorname{Var}_b S .
$$
Here Haar measure is normalized. For some $r_p,c_p,C_p>0$ independent of $N$, for all sufficiently large $N$,
$$
 \begin{aligned}
 &Z_N(\mathcal B_N(z))\ne0 &&(|z|<r_p),\\
 &Z_N(b)\ne0 &&(|b-t_N|<2c_p\ell^{-\gamma}),\\
 &\chi_N(b)\le C_p\ell^{-1+\gamma}
        &&(b\ \text{real},\ |b-t_N|\le c_p\ell^{-\gamma}).
 \end{aligned}                                                     \tag{1}
$$
The real coefficient interval in the third line may be taken inside the real trial image. This result concerns the selected reference period with $p$ fixed during refinement. Uniformity as $p$ grows and a spectral gap are separate questions.

Below, `F/` means `FullVolume/` and `R/` means `PhysicalNext/RG_NEXT_COMPLETE_REPEATABLE_NONLINEAR_STEP/` in the pinned source.

## 2. A scalar function on the real input space

Fix $m<N$. Put $\Omega=H_{m+1}$, and use the incoming real coordinates
$$
 y=(a,X)\in\mathbb R\times\mathrm{Home},\qquad
 \beta(y)=\Omega(\Omega^{-1/32}a)^2,\qquad
 \|y\|=\max(|a|,\|X\|).
$$
The space `Home` uses the incoming team from `Campaign.halls` in `F/Stage/Coup.lean`. Its observation gives the actual regular and forced activities. Write $y_0$ for this step's input at the prescribed center. For any $\|y-y_0\|\le1/4$, $\|u\|\le1/4$, the whole line $y+t u$, $|t|\le1$, admits the following representation.

* By `Contest.mildS` and `sparkN` in `F/Gain/Motion.lean` and `Dance.lean`, $a_0$ satisfies `mild` and $\|X_0\|\le1/8$. By `samples` in `F/Table/Atlas.lean`, the scalar at $y$ satisfies `emcee`. Thus `band_full` in `F/Table/Aces.lean` puts the line's couplings in the eligible band. Its activity norms are at most $5/8$.
* Fix the step's `Chord` $H$ from `L.prim`. Take `invitation` along this line. By `vers` in `F/Table/Aces.lean` and `teacher` in `F/Table/Vola.lean` the input $I(y+t u)$ has the specified coupling, the observed activities and **incoming vacuum zero**. The path, clip and budgets are fixed by the recipe. `register` gives the required `Flight` at each point.
* As in the proofs of `income` and `tours` in `F/Table/Aces.lean` and `Mirth.lean`, `Pass.priced` supplies the `Mist` and `SectorOn` data. Indeed the square-root coordinate is affine, the label layout is fixed by `prier`, and on every fixed field the masked regular and forced readings are affine. The healthy test is independent of $t$. `PriceCompiler.beta_eq` identifies the fine hat with `betaF` of this step. This is the construction *inside* `tours`, before its output is passed to `stamped`.

Use `guitar` in `F/Sym/Chill.lean` with these data to obtain the `Tune` $C$. On the real interval `gatestone` identifies its notes with $I(y+t u)$ and its actual guides with $H.\mathrm{sight}$ for those inputs. The auxiliary base guide uses `pass_zero` and can depend on the line. Fix one admissible forest for the step, and take the canonical choice of `Chi` everywhere.

Let $\mathcal P_m(y)$ be the step push of $I(y).\mathrm{eval}$ at coarse field $\mathbf1$, using $\beta(y)$. Let $L_m(\beta)$ be the log of the step token with incoming vacuum zero, as in [Explicit token (1)](WILSON_VACUUM_TOKEN.md). The following identity holds on each such line, writing $Y=y+t u$,
$$
 \mathcal P_m(Y)=
 \exp\left\{L_m(\beta(Y))-\sum_j
               (\mathrm{plays}\ C\ \mathrm{Chi.canonical}\ \alpha_m\ t)
                   .\mathrm{logRead}_j(\mathbf1)\right\}.           \tag{2}
$$
Here $\alpha_m$ is the recipe's fixed kinetic correction. In particular $\mathcal P_m(Y)>0$. The function
$$
         F_m(Y)=\frac{L_m(\beta(Y))-\log\mathcal P_m(Y)}{W_m}
                                                                    \tag{3}
$$
is independent of the chosen line and its auxiliary guide.

Here are details connecting the two source statements used in (2).

1. In `F/Sym/Stage.lean`, `plays` is exactly `Song.plusone` with the alliance `recital C t`. Take the **second** conclusion of `Boulevard.lays` in `R/Boulevard/Blue.lean` on this alliance with the actual torus size equality. For the actual guide `Chord.capacity` in `F/C/Ribbon.lean` supplies `Opera.Price`, the `Cash.Renewed` condition called `SeekR` there. Compare `R/Opera.lean`. The remaining inputs are `R.inn.chip` for the register factor, `H.paid`, `H.earns.jewels`, `H.earns.conducts.full`, the first component of `H.earns.agenda` at `step_paid` and `Jams.decentA`. These are the hypotheses used for the same application in `F/C/Dart.lean`, `masts`. The resulting equality is `Song.forward` in `R/Song/Embassy.lean`, with `weighty` equal to $L_m/W_m$. Only the actual guide needs the renewed condition in `lays`. The fixed forest is allowed for each input, and the explicit token has no dependence on the auxiliary guide.
2. Expand `earlyValue` and `frozen` in `AnalyticBridge/VERIFIED_RESET_STEP/Evaluation.lean`. At $\mathbf1$ there are no flags by `UVNext/COUPLING_RESET/Probe.lean`, so `Activities.gas_one` gives gas one and every mask passes. The path channels vanish by the calculation of `channels_flat` in `SectorNext/VACUUM_NORMALIZATION/Stripped.lean`. The additional `receipt` also vanishes since each `Low.plain` in `AnalyticBridge/VERIFIED_RESET_STEP/Rows.lean` is a plaquette price or an inner product of two curvature slots divided by two. Each is zero here, also after the seat transformations. The remaining exponent is exactly the token log **minus** the unreset regular sum. Its absolute convergence also follows from §3.

## 3. The signed budget at identity

For each step and line as above put $v=\mathrm{fire}/2$ and $\delta_m=\mathrm{wind}$, with the arguments of `Jams.pocket` in `F/Sym/Chill.lean`. We have
$$
           v\ge2,\qquad 0\le\delta_m\le \Omega^{-1/4}\le1.          \tag{4}
$$
Indeed `Plato.Shears` in `F/Gain/Motion.lean` gives the `Degree` used by `setting`. The resulting `Slot.height` and `Slot.pace` are in `F/Sym/Prices.lean`. In the latter `abundantP` equals `wind` plus a nonnegative term by `torusP` in `F/Sym/Avenues.lean` and `oroW` in `R/Trio/Weld.lean`. Its upper bound `good_gross` equals $\Omega^{-1/4}$.

Take any finitely supported **signed real** weights $w_t$ on $[-1,1]$. Then
$$
 \left|\sum_t w_t F_m(y+t u)\right|
       \le \delta_m\sup_{k\ge0}\left|\sum_t w_t(t/v)^k\right|.      \tag{5}
$$
To see this put $\eta$ equal to the supremum. This is the test `Stripe w v η` in `F/Sym/Stage.lean`. Use the **first** conjunct of `pocket`, on `plays` itself. The other conjunct concerns a modified family. By `sanction` we have `Meadow.Budget` at cost $\eta\delta_m$ on the signed mixture of the `logRead` functions. By `R/Meadow/Oriole.lean` and `RG/Masks.lean` the individual bounds $k_j$ dominate the absolute value at $\mathbf1$ of each mixed function. Take the empty derivative list in `supBounds`. The bound is on the functions themselves, so the distinction between `Beam.marquee` addresses in this price and `posting` addresses in (2) causes no difference at the unflagged field.

By `Quotes.early` in `AnalyticBridge/VERIFIED_RESET_STEP/Quotes.lean` the sum of the $k_j$ at each anchor, with weights at least one, is at most $\eta\delta_m$. Summing over $W_m$ anchors gives (5) using (2)–(3). Single-point weights first give absolute convergence, justifying exchange of the regular sum with each finite mixture.


## 4. Passing from real lines to the actual trial curve

For completeness, the analytic step in this argument can be done with scalar series. This also deals with the activity seminorm and with auxiliary choices that need not vary continuously.

For fixed $y,u$ as in §2 associate to $t$ the vector $e(t)=((t/v)^k)_{k\ge0}$ in $c_0(\mathbb R)$. By (5), assigning $e(t)\mapsto F_m(y+t u)$ defines a linear functional on their span of norm at most $\delta_m$. Indeed any relation has zero right-hand side in (5). Hahn–Banach and the dual of $c_0$ give
$$
 F_m(y+t u)=\sum_{k\ge0} d_k(y,u)(t/v)^k,\qquad
       \sum_k |d_k(y,u)|\le\delta_m,\quad |t|\le1.                \tag{6}
$$
For the dual assertion one may simply test the extended functional on finite sign vectors and then approximate each $e(t)$ by its truncations.

The line coefficients at $y_0$ come from continuous symmetric multilinear forms $A_k$ on the completed input space, with
$$
                 \|A_k\|\le (4e)^k\delta_m.                       \tag{7}
$$
Here are details verifying this implication.

* Equation (6) gives a local Lipschitz bound $4\delta_m$ by rescaling the direction to length $1/4$ and using $v\ge1$. A displacement $h$ of seminorm zero can be written $t(h/t)$ with arbitrarily small $t>0$, so its effect is zero. This first passes the function on the open $1/4$ ball to the separated quotient. See `F/Table/Tabs.lean` for the seminorm and `F/Gain/Rate.lean` for the completion `World` and dense isometry `zipped`.
* Restrict to any finite-dimensional subspace of displacements in that quotient. At all points of the open ball and for any unit direction the $k$th directional derivative has absolute value at most $k!4^k\delta_m$ by (6). To see that these are ordinary smooth Taylor coefficients, integrate by parts on parallel lines against compactly supported test functions. Each directional derivative of order $k$ is measurable by finite differences and represents the distributional derivative, by the displayed uniform bound and Fubini. Polarization of the constant-coefficient differential operators now bounds every mixed distributional derivative locally in $L^\infty$. Convolving with smooth approximate identities on smaller balls gives smooth functions with locally uniform bounds of every order. The bound of the next order gives equicontinuity. Successive compactness and convergence to the continuous function identify it as smooth.
* At $y_0$, divide the $k$th differential by $k!$. On diagonal unit inputs the resulting polynomial is bounded by $4^k\delta_m$. Real polarization multiplies this by at most $k^k/k!\le e^k$ for $k\ge1$. The forms agree under restriction of finite-dimensional spaces. Taking the span of arbitrary finite lists of arguments and extending by continuity proves (7), also with the evident constant bound for $k=0$.

Thus for any real input displacement $h$ of norm at most $1/4$ the sum $\sum_k A_k[h,\ldots,h]$ equals $F_m(y_0+h)$, by the one-dimensional series (6). Only real input points in the original space are needed for this equality.

Now use `Contest.score` in `F/Gain/Resolve.lean` with the central contest and common `halls`. Just as in the proof of `coupons`, the actual trial displacement in the completed coordinates `pitch` and `realm` has the series
$$
 h_m(s)=\sum_{j\ge1} h_{m,j}s^j,\qquad
                 \sum_{j\ge1}\|h_{m,j}\|\le 2\,\mathrm{lux}=1/8.
                                                                    \tag{8}
$$
Indeed the norms of the two series are separately at most `lux` by `Rally.perN`. The component norm is the sum of the coefficient norms by `F/Amp/Cot.lean` and `lux` is $1/16$ by `F/Amp/Shelf.lean`. Evaluating at $s=0$ shows both constant coefficients are zero. On the real interval the actual point comes from `chair` in the original space by `Contest.home_observe` and `spoken`.

Substitute (8) into (7) and collect coefficients of a single scalar variable $z$. The sum of absolute values of the terms from order $k$ is bounded by $\delta_m(4e|z|/8)^k$ for $|z|\le1$. In particular the resulting series $\mathcal F_m$ is holomorphic on $|z|<1/4$, equals the actual (3) on real trials there, and satisfies
$$
              |\mathcal F_m(z)|\le2\delta_m\quad (|z|\le1/4).       \tag{9}
$$
This substitution uses only real multilinear coefficients followed by complex scalar powers. No complex gauge fields or off-mask activity representatives enter it.

## 5. Assembling the unnormalized logarithm

On the actual real trial let $E_i$ be the level-$i$ representation, $v_i$ its vacuum per site, and $J_i=W_i v_i$. By `Competes` in `Shoot/Reach.lean` and `Lives`, `Relays`, `Starter` in `Shoot/Criteria.lean` we have $J_N=0$, a bare starting density, lawful representations and exact push equalities at every step. In §2 the invitation at the actual input agrees with $E_{m+1}$ except for replacing $v_{m+1}$ by zero. The fixed recipe matches the path, clip and point by `Contest.twines` and the `Flight` conditions. The activities match by `home_observe`. Thus its density is precisely $e^{-J_{m+1}}E_{m+1}.\mathrm{eval}$. By `reveal` in `SectorNext/VACUUM_NORMALIZATION/Composition.lean`,
$$
 J_m(s)-J_{m+1}(s)=\log\mathcal P_m(y_0+h_m(s))
              =L_m(\beta_{m+1}(s))-W_m\mathcal F_m(s).             \tag{10}
$$
In the left evaluation the real input represented by $y_0+h_m(s)$ is understood. This argument avoids identifying any of the *reset* regular labels with the pre-subtraction labels.

For the explicit term apply [Explicit token §3](WILSON_VACUUM_TOKEN.md#3-along-the-prescribed-trial-curve) using the coupling bounds from `coupons` and `Contest.bound`. Its change from the real center has a holomorphic extension of modulus at most $2 W_{m+1}$ on $|z|\le1/256$. The forest, hatted data and kernel are fixed within each step, so its determinant constant cancels. By (9) the change of the second term is bounded by $4W_m$. Telescoping (10) now gives a holomorphic extension $\mathcal J_0$ of $J_0$ on that disk's interior with
$$
      |\mathcal J_0(z)-J_0(0)|
       \le\sum_{m<N}(2W_{m+1}+4W_m)\le 3W_N.                     \tag{11}
$$
Here $W_{m+1}\ge 3^4 W_m$. In particular $|J_0''(0)|\le 6\cdot256^2 W_N$ by Cauchy's inequality. No summability assumption on the center values of the determinant constants is used.

Let $Q_N$ be the stripped level-zero partition. By [Trial family §6](WILSON_SEQUENCE_SELECTION.md#6-where-an-exact-center-fisher-zero-must-occur), for fixed $p$ it is holomorphic and bounded away from zero for $|z|<r_p$, uniformly in $N$, upon shrinking $r_p<1/256$. This uses the fixed level-zero volume and `FullVolume/Scalar.lean`, `saved` at the center. The real push identity and uniqueness of holomorphic continuation give
$$
           Z_N(\mathcal B_N(z))=e^{\mathcal J_0(z)}Q_N(z).
$$
The left side is holomorphic since the bare finite-volume partition is entire and `coupons` gives the coupling series. This proves the first line of (1). In particular the leftover scalar quotient in Trial family §6 has a holomorphic logarithm on the common disk.

## 6. The bare disk and the real susceptibility

Use the inverse bound [Trial family (3)](WILSON_SEQUENCE_SELECTION.md#2-how-far-a-trial-moves-the-bare-coefficient). It holds for every pair of real trials, hence
$$
       |\mathcal B_N'(s)|\ge c\,\ell^{-\gamma}\qquad (|s|<1)
$$
with the fixed positive `beamWidth` absorbed in $c$. By real monotonicity the image of $[-r_p/2,r_p/2]$ contains every $x$ with $|x-t_N|\le c r_p\ell^{-\gamma}/2$.

Suppose $x+i y$ is a zero with such a real part. Necessarily $y\ne0$, and $x-i y$ is also a zero. Choose $s$ in this smaller real interval with $\mathcal B_N(s)=x$. Then
$$
       g(w)=\frac{\mathcal B_N(s+(r_p/2)w)-x}{|y|}
$$
is holomorphic on the unit disk, vanishes at zero and omits both $i$ and $-i$. These functions have an absolute common bound on $|g'(0)|$. Indeed, as meromorphic functions they omit the three values $i,-i,\infty$. Montel's normal family theorem gives a spherically locally convergent subsequence from any sequence. Its limit is finite at zero, so convergence is ordinary uniform on a small closed disk about zero, and the derivatives converge there at zero. This rules out unbounded derivatives. Therefore $|y|\ge c'_p\ell^{-\gamma}$. Taking $2c_p$ smaller than both constants proves the bare disk in (1).

For the real slope we use the elementary two-sided estimate
$$
     q_N(b)=W_N^{-1}\log Z_N(b)=-\tfrac92\log b+O(1)
                    \qquad (b\asymp\ell).                         \tag{12}
$$
For the upper bound use `Next/RANK/Axial.lean`, `elimination`, with $F(u)=\exp[-b(1-\tfrac12\operatorname{Tr}u)]$. It gives $Z_N(b)\le(\int F)^{3W_N-3}$. The one-link density in [Explicit token §2](WILSON_VACUUM_TOKEN.md#2-a-uniform-complex-disk-for-the-one-bond-denominator) gives $\int F\le C b^{-3/2}$. For the lower bound fix a spanning tree by gauge transformations. Conditional on its $W_N-1$ links, the remaining $3W_N+1$ links still have independent Haar laws after left and right translations setting the tree to identity. Require all those links in chord balls of radius $b^{-1/2}$, each of probability at least $c b^{-3/2}$. By the triangle inequality each plaquette price is at most $8/b$. This gives the lower bound with a cost $e^{-48W_N}$ times $(c b^{-3/2})^{3W_N+1}$. The errors $O(\log b/W_N)$ in both estimates are bounded on the stated range.

The price is nonnegative, and $q_N$ is convex. The secant from $b/2$ to $b$ in (12) gives $0\le -q_N'(b)\le C/\ell$ uniformly for comparable $b$. For any real $|b-t_N|\le c_p\ell^{-\gamma}$ put $\rho=c_p\ell^{-\gamma}$. On $|z|<\rho$ take the holomorphic logarithm
$$
    L(z)=W_N^{-1}\log[Z_N(b+z)/Z_N(b)],\qquad L(0)=0.
$$
Positive price gives $\Re L(z)\le q_N(b-|z|)-q_N(b)\le C\rho/\ell$. Taking the second Fourier coefficient of the nonnegative function $C\rho/\ell-\Re L$ on circles of radius increasing to $\rho$ gives $|L''(0)|\le4C/(\ell\rho)$. Since $L''(0)=\chi_N(b)$, this proves the last line of (1).

In particular the real second difference at $t_N$ is at most $C_p\ell^{-1+\gamma}h^2$ for every $|h|\le c_p\ell^{-\gamma}$. On the reference cube the [cell estimate](WILSON_CELL_CURVATURE.md) now suppresses the normalized elementary scalar weight through each fixed physical energy by $O_{p,E_*}(\ell^{1+\gamma}/D)$ under its noncancellation condition. Small weight still permits nonzero weight arbitrarily close to zero energy, and the estimate does not control every continuum scalar reading.

