# Keeping spatial windings in a long time cylinder

23 December 2026 · Research proof for review · [Marked flow](WILSON_SYM27_MARKED_FLOW.md) · [Switch of estimates](WILSON_SYM27_LAST_STEPS.md) · [Compact regular calculation](WILSON_SYM27_COMPACT_REFERENCE.md)

## 1. Why the remaining error matters

For a spatial three-torus of side $m$ and a time circle of length $T$, an error $C m^3 T e^{-c m}$ in log partition can be large before the clock reaches the inverse spatial gap. The spatial periodicity should be the **same** in all calculations used when comparing $T$ and $2T$. Here we keep a density accounting for finite spatial size on $\mathbb T_m^3\times\mathbb Z$, so only closing the time direction gives a winding error.

Use the stationary and quantum recursions and the normalized auxiliary kernels of the linked arguments. The result below is conditional on those analytic arguments, including the proposed estimates on the earlier marked flow. Use $k$ exact dyadic steps and put
$$
       b=b_k,\qquad m_i=2^{k-i}m,\qquad t_i=2^{k-i}T,\qquad
                   M_i=m_i^3 t_i .
$$
All $b_i$ are sufficiently large. For definiteness take
$$
       (\log b)^2\le m\le 3(\log b)^2,\qquad T\ge m                    \tag{1}
$$
for large $b$. Integer roundings within the interval are allowed. Other sizes with the same margins work as well. Let $\mathcal C_i=\mathbb T_{m_i}^3\times\mathbb Z$.

**Claim.** With $L_i=b_i\mathcal B_i+D_i^{\rm ext}+\sum_y f_{i,y}^\#$ from the compact calculation, there are translation- and gauge-invariant real densities $h_i$ on regular fields of $\mathcal C_i$, evaluated at each base, and extensions $h_i^\#$ to all fields, such that the terminal density of [the Wilson pushforward](WILSON_SYM27_MARKED_FLOW.md#1-statement-and-dependencies) obeys
$$
 \begin{split}
  \nu_k(V,\Gamma)&\le K_k e^{E} I_k(V,\Gamma)
                           e^{-L_k(V,\Gamma)-\sum_y h_{k,y}^\#(V)},\\
  \nu_k(V,\varnothing)&\ge K_k e^{-E} I_k(V,\varnothing)
                      e^{-L_k(V,\varnothing)-\sum_y h_{k,y}^\#(V)},\\
  E&\le C M_k(e^{-c b}+e^{-c T}),\qquad
                  |h_{k,y}^\#|\le C e^{-c m}.                        \tag{2}
 \end{split}
$$
Use periodic lifts in the time coordinate to evaluate the cylinder functions. Their definitions are independent of $T$, and $\log K_k$ is linear in $T$ at these fixed spatial sizes. The new term in the exponent must be retained. Its value times the volume is not estimated by a small number.

## 2. Where to start using the cylinder

Choose $D\sigma>\log16$ in the marked calculation. Take $j$ to be the largest index with $m_j\ge C_* b_j$ as in [§3 of the last-steps comparison](WILSON_SYM27_LAST_STEPS.md#3-choice-of-the-switch), or zero if none. This depends only on the spatial size and the parameters. For $j\le i\le k$,
$$
      k-j\le C(1+\log b),\qquad
      b_i=b+O(1+\log b),\qquad
      M_j\le C b^8 M_k .                                              \tag{3}
$$
Use the earlier marked estimate and at $j$ its upper simplification and empty-mask lower bound, at log cost $C M_j e^{-c b_j}$. If $j=0$ the initial comparison with $I_0 e^{-L_0}$ suffices as before. Set $h_j=0$. We will use the same constants $c_i,d_i^{\rm rem}$ as in the compact calculation. The $d_i^g$ for steps from $j$ onwards may still be included in $K_k$, by bounding their total as in (3) of the last-steps argument.

## 3. A change of regular anchoring domain

Here is an explicit definition of the input for the new recursion. On a regular cover use one base of the negative log of the compact reference including the full $f_i$ tilt at that step, **without** adding the removed $D_i(\widehat U_i(V))$ or classical stationary value. Denote the density by $p_i^\infty(V)$, an output density. We use the following order of integration in the potential.

* Start with the independent Gaussian with compact factors, assigning $-\log h_{b_i}$ at each vector as in §1 of the compact calculation. This scalar $h_{b_i}$ in that notation is unrelated to our spatial densities.
* Add the integral of the expected quadratic derivative along $I+v(H-I)$, with one specified first slot at the base.
* Add the anchored expectation integral for the subtracted remainder $R_t$ with coefficient from 0 to 1, and then that for the full tilt from 0 to 1. For input densities use the 16 offsets in their projected output cell.

These are the exact formulas of [§3 of the compact calculation](WILSON_SYM27_COMPACT_REFERENCE.md#3-the-compact-regular-recursion). Use identical anchor conventions when the active $Y$ live on the spatial cylinder, and evaluate the regular interactions $A_i,D_i,f_i$ on lifts periodic in space. In particular repeated spatial copies now use the **same** vector. Denote the result by $p_i^{\rm sp}(V)$. The latter is an output density on $\mathcal C_{i+1}$. When both are evaluated at the same spatially periodic $V$, define
$$
               r_i^{\rm sp}(V)=p_i^{\rm sp}(V)-p_i^\infty(V).         \tag{4}
$$
Only the actual integration uses different numbers of variables. No formal term of the running-coupling prescription is recomputed on the cylinder. Indeed after adding and subtracting $p_i^\infty$, every transfer in the regular identity (6) of [the local remainder argument](WILSON_SYM27_EXACT_STEP.md#3-matching-and-defining-the-recursion) is still a cover identity evaluated at the periodic field.

Use the norm $J$ of [the response proof](WILSON_SYM27_RESPONSE.md#1-setting-and-norms) now on cylinder coordinates. It consists of the summed anchored weak norm through four derivatives with weight $e^{s\max|e_l|}$ and a stronger supremum through order two with weight $e^{S\,\mathrm{diam}(0,e_1,\ldots,e_l)}$, $s=S/1000$. Spatial distances are periodic shortest distances. We may choose $S$ much smaller than the rate for the previous regular $f_i$. Use the same phase domains with spare margins as in [§7 of the response estimate](WILSON_SYM27_RESPONSE.md#7-consecutive-steps), restricted by spatial periodicity. If an additional interior margin is needed for variations in (4), take nested margins at the fixed number of phases in a group. At its entrance and exit the strict grouped curvature bound allows a uniform reset of the margins. All constructions here can use a common smaller full regular domain at every phase.

We claim that for a fixed $a_1>0$ and a fixed power $p$,
$$
                J(r_i^{\rm sp})\le C b_i^p e^{-a_1 m_{i+1}} .         \tag{5}
$$

### 3.1 Values

The cylinder has the same uniform polynomial ball growth as the cover. Periodizing a differentiated covariant row on a lifted configuration sums the rows at all corresponding copies. Its exponential absolute sum with periodic distances is bounded by the original one. This applies also to anchored higher derivatives of a single density. When a total potential is differentiated at a fixed cylinder slot, one can unfold this slot to one representative and sum over all translated bases without repeating any. Thus the real lower and upper Hessian estimates and the bounds for the regular scores apply on the cylinder. For the pivot lower bound one can equivalently test by repeated copies of a finitely supported vector cut off in large spatial cubes on the cover. The boundary loss divided by the number of copies tends to zero by the exponential rows and bounded fiber sizes at each step. For the other terms use the same small Hessian perturbations as on the cover. These arguments work on finite intervals with exterior vectors zero, and for all the interpolation parameters defining $p$.

The limit as these intervals exhaust time is defined by [the cut comparison](WILSON_SYM27_RESPONSE.md#23-infinite-volume-interpretation). It uses the same compact factors throughout. For comparing an anchored expectation in (4) cut both systems to an embedded ball of radius $m_{i+1}/10$ about its base, with a smaller ball for any truncated test. This costs $C e^{-c m_{i+1}}$ in value by the weighted covariance estimate, exact moments and the gradient difference across a cut. On this common ball the cylinder computation lifts to the cover computation with all its spatial copies of the active vectors. Changing the distant copies to zero gives a gradient change exponentially small on the ball in fixed moments. For example integrate along the changes of the copies with the mixed Hessian rows, using that the distance to every other ball is at least $4m_{i+1}/5$ up to fixed slot conventions. At each anchored observable use its summed first derivative estimates in the same way. For the quadratic and classical subtractions take the lifted first slot or the same anchored Taylor remainder before identifying the copies. This covers the entries where both derivatives on the cylinder refer to one vector. Exponential rows bound the extra images. The interpolation of the two restricted potentials remains uniformly convex, so the normalized expectations have the same exponential accuracy. The estimate holds throughout the slightly enlarged phase domains at the same spatial periods.

### 3.2 Derivatives

We give the regularity details because differentiating the value comparison four times without additional input would be invalid. On its own space of active variables, the cover or the cylinder respectively, each formula in (4) has

1. exponential decay in the maximum radius of its specified external slots through order four, with bound $C b_i^p e^{-s' \max |e_l|}$ at some fixed $s'>0$,
2. a fixed-slot Lipschitz bound $C b_i^p$ on its fourth derivatives.

For the Gaussian interpolation and $R_t$ these follow by the anchored normalized derivative formulas with the smooth high reference. Five derivatives at fixed slots are bounded by the moment estimates, since at those stages the $f_i$ tilt is absent. In the tilt use the smoothing estimate (9) and (14) of [the response argument](WILSON_SYM27_RESPONSE.md#4-a-one-derivative-smoothing-estimate) and their compact version. For $p_i^\infty$ the estimates hold on the cover before restricting to periodic variations. In taking one periodic derivative of the fourth derivative for a Lipschitz estimate one must avoid summing a mere fixed-slot bound over infinitely many copies. The following direct version does this for the cover calculation.

Consider simultaneously changing the copies of one external slot by velocity at most one. The differentiated stationary link rows have bounded absolute sums. In the term where the continuous fourth derivative of an input density is transported by integration by parts, the bound on the vector field summed over **all** fine links would now be infinite. Instead one may avoid a periodic Lipschitz assertion by first making a **finite-copy comparison**, as follows.

Hold the cover background periodic at the starting point. At a mesh increment $u$ in any of the at most four specified cylinder coordinates change only the corresponding cover copies in a cube of radius $3m_{i+1}$ about the anchor, with all other copies left unchanged. The change from the full periodic variation in the *value* of $p_i^\infty$ is $O(e^{-c m_{i+1}})$ by the first anchored derivative estimate. Its derivatives through order four at the unvaried point differ from the true periodic derivatives by $O(b_i^p e^{-c m_{i+1}})$, by the summed exponential tails. This truncated arc is within the spare uniform margin, and for each specified cylinder slot it changes only a bounded number of copies. Its fourth-derivative Lipschitz bound follows directly from the fixed-slot estimate. For $p_i^{\rm sp}$ the actual cylinder slot already has the fixed-slot Lipschitz bound: the vector field is summable in periodic distance and the hybrid exhaustion in time leaves only exterior times frozen. Thus for the lifted member of (4) it suffices throughout to use property 2 on the cover and on the indicated finite-copy stencils. We do not require property 2 on arbitrary simultaneous periodic variations.

In coordinates given by successive group multiplications, use finite differences exact on polynomials through degree four and mesh $u=e^{-c_1 m_{i+1}}$, small $c_1>0$. The difference of the two values on this stencil is exponentially small by §3.1 and the finite-copy comparison. A derivative of order $d\le4$ costs at most $C u^{-d}$ on the values and a remainder $C b_i^p u^{5-d}$. Taking $c_1$ less than one fifth of the value decay exponent gives the desired fixed-slot exponential accuracy, including the error of replacing the true periodic derivative at the origin of the stencil. Ordered multiplications in repeated slots give the same derivative convention as in the response calculation. Interpolate this estimate geometrically with property 1 at the cylinder slots, and sum with a sufficiently small $S$ to get (5). This proof does not assume any quantitative modulus of continuity for an unevaluated fourth derivative of $f_i$.

## 4. The regular recursion on the cylinder

At a regular cylinder field $V$ start with the compact law including the whole $f_i$ tilt. Add $\rho\sum_y h_{i,y}(U)$ to the potential, with $0\le\rho\le1$. As usual on a finite active set subtract constants wherever necessary to make the infinite sums meaningful. Let
$$
     h_{i+1}(V)= r_i^{\rm sp}(V)+
         \sum_{\xi\in\{0,1\}^4}
                      \int_0^1\langle h_{i,\xi}(U)\rangle_\rho\,d\rho .\tag{6}
$$
Do **not** center at identity. The constants in a spatially periodic density are part of the cylinder answer. After summing over a finite periodic time this formula accounts for the change of log normalization, up to the temporal period error below.

For $J_i=J(h_i)\le1$ a single step obeys, with fixed powers and constants,
$$
        J_{i+1}\le C b_i^p(e^{-a_1 m_{i+1}}+J_i).                    \tag{7}
$$
Here a simple noncontracting estimate suffices. To verify the second term use the response proof with the extra single density tilt $u h_{i,\xi}$ for $|u|\le 1/J_i$ when $J_i>0$. The normalized high tilt and this perturbation together have Hessian row change $O(t^2)$ at rate $1.9 S$ in the scaled variables. For $h_i$ the fine diameter in each pair of slots is at least twice the output distance less a fixed rounding and the charged stationary row displacements, just as in (5) of that proof, now using the exact factor of two in the spatial periods. The same argument applies to the tilt when differentiated in a pair of external slots. Take $S$ small compared with the original mixing rates.

For the expectation of the distinguished density its fixed-slot bounds through four cost $C J_i$, and its Lipschitz bound on the fourth derivative costs $C t^{-1}J_i$. In the latter calculation the fourth derivative may land on $f_i$, on $h_i$ in the law, or on the distinguished density. In each case transport that derivative in physical links by the compact integration by parts. If it landed in the law the undifferentiated distinguished factor supplies $J_i$. When a gradient falls on that factor it still supplies $J_i$. Fixed differentiated slots locate the base sums in the score. The additional local tilt can cost $1/J_i$ only alongside a term of size $J_i$. These estimates give the first-slot exponential bound with $q=1.8S$ by the weighted covariance calculation. The second derivative in an external pair of the negative log integral with the additional tilt has decay $C e^{-q d}$ in their separation $d$. Its third derivative in $u$ is bounded at fixed slots by $C J_i^3$. A centered difference in $u$ of mesh $J_i^{-1}e^{-q d/3}$ thus gives $C J_i e^{-2q d/3}$ for the pair derivative of the expectation at $u=0$. A difference on the first-slot estimate gives the same decay in distance to the anchor. Interpolating the first-slot estimate with the fourth-derivative Lipschitz bound as in (14) of [§5 of the response calculation](WILSON_SYM27_RESPONSE.md#5-recovering-the-stronger-spatial-bound) gives $C t^{-1} J_i e^{-(q/4)\max|e_l|}$ through four derivatives. The needed weak sums and strong bounds follow. The case $J_i=0$ is immediate. The finite estimates pass to time exhaustion as in §3, using summability of the derivative indices and continuity for the undifferentiated highest input derivatives. This proves (7).

Choose $0<a_2<a_1/2$. Since $m_i=2m_{i+1}$ and $m_{i+1}\ge(\log b)^2$, (3) and (7) give by induction
$$
                              J_i\le e^{-a_2 m_i}                     \tag{8}
$$
on this whole part of the run. Indeed the ratio after inserting the inductive bound is at most $C b_i^p(e^{-(a_1-a_2)m_{i+1}}+e^{-a_2 m_{i+1}})$. No small factor per omitted spatial image has been raised to the time period.

## 5. Extensions, holes and closing the time direction

Use the same $\#$ rule for $f_i$ as in the compact comparison **without** a cap on the infinite regular cover. It tests four-dimensional cubes on the lift, which may be wider than the spatial period. For $h_i$ clamp only the time coordinate of the spatial cylinder. At a base take the largest centered integer time interval on which every face contained in it has chord below the small common clamping threshold, using a closed inequality. A zero-width interval tests the spatial faces of the base slice. If even this fails take zero for the density. An infinite interval means the original field. The clamping map pulls back spatial links at the endpoint slices, with temporal links collapsing to identity outside the interval. The rule is gauge invariant. Two consecutive clamps are compared by transporting the two endpoint images along the corresponding time link. This matches the frames, makes the changed spatial links differ by one plaquette, and leaves the gauge trivial inside the smaller interval. Short arcs stay in the spare margin. The consecutive-clamp argument of [§2 of the transport proof](WILSON_SYM27_SMOOTH_TRANSPORT.md#2-local-comparison-with-the-flat-field) now gives the following bound: agreement on all links of an interval of radius $u$ about the base changes the clamped value by at most
$$
                         C e^{-a_2 m_i}e^{-c u}.                      \tag{9}
$$
If a test fails strictly inside the common interval the selected clamps coincide. With the regularity margin the same estimate holds for first derivatives of evaluations with a **fixed** clamp on the inner half, in summed norm, by using the second derivative. A slot at a temporal endpoint can have several clamped preimages, and the sum of their bounds is controlled by the corresponding tail. No derivatives of a selected radius are used.

For the one-step proof of (2) of [the last-steps calculation](WILSON_SYM27_LAST_STEPS.md#2-a-comparison-without-spatial-separation-in-the-last-steps) add the following terms to the normalization law on $O$.

* For $f_i$ use the same auxiliary clamped cubes at a small fraction of the distance to the excluded set in **four-dimensional** periodic distance. When a cap is used take a small fraction of the **time** period. Repeated spatial cells inside a clamped cube are evaluated by lifting the same field. On an unperforated law use the whole lift.
* For $h_i$ discard the fixed enlarged time slabs at the excluded times and use fixed temporal clamps at a small fraction of the distance to the nearest excluded time, with the same time cap. Here excluded times mean those meeting the fixed excluded cells for $\Gamma'$. With none use the time-periodic lift. The clamped configurations remain in the common regular domain by the same local interpolation estimate on all the surviving slices. Call the resulting tilt $F_h^O$.

The row estimates with summed bases used for $F_f^O$ remain valid. In particular a clamped argument can only move closer to its base in the respective lifted coordinates, and the periodic distance to that base is no larger. For a one- or two-slot row sum use the exponential tail to reach the specified slots and sum locations by periodic ball growth. For $h_i$ one may also bound the sum over a whole spatial slice by $C m_i^3 e^{-a_2 m_i}$, and use temporal distance for the tail. This is enough for estimates across a time cut. Thus adding $F_h^O$ preserves the uniform compact bounds. The error in replacing the actual $h_i^\#$ sum by $F_h^O$ in the cut comparison is at most
$$
   C m_i^3 e^{-a_2 m_i} (|\Gamma|+|\Gamma'|+|T_{\rm exc}|)
                                      + C M_i e^{-c t_{i+1}} .        \tag{10}
$$
$T_{\rm exc}$ denotes the large links. Indeed discard fixed time collars of all exceptional coordinates at the absolute bound in (8). Elsewhere the two evaluations agree up to the tail (9) at a fraction of the distance to such a collar, capped as stated. Sum the geometric time tails and use the number of spatial bases per slice. For $f_i$ the same calculation uses distances to individual exceptional cells and the four-dimensional ball bound, giving $C$ per exception and the same period error. The absolute derivative rows used in the comparison with an interior set frozen at zero give the same bounds. This is consistent with the original $f_i^\#$ even in the presence of different spatial holonomies.

We verify that the analogue of (3) of the last-steps proof, now including $\sum_x h_{i+1,x}^\#$ on the output, is bounded by
$$
                              C|\Gamma'|+C M_{i+1}e^{-c t_{i+1}}.     \tag{11}
$$
Keep the compact interpolation and all signed transfers of §5 of [the compact comparison](WILSON_SYM27_COMPACT_REFERENCE.md#5-where-the-discrepancy-of-6-lives). Add the integral of the last tilt $F_h^O$ after the $f_i$ tilt. At base $x$ let $u$ be the periodic distance in **time** to the nearest output mark, infinite if absent, and $d$ its full periodic distance. Work in output units and abbreviate $m'=m_{i+1}$, $t'=t_{i+1}$.

If $u\le 4m'$ we have $d\le C m'$. For the old terms up through the $f_i$ tilt use the previous cover comparison at radius $c_0\min(d,m',t')$ with small fixed $c_0$, using just boundedness in fixed collars. Its error is $C e^{-c d}$ since $t'\ge m'$ and $d\le C m'$. The incoming extra tilt expectation at its base and the entire outgoing $h_{i+1}^\#$ cost $C e^{-a_2 m'}$ each in absolute value. The number of these sites per mark is at most $C(m')^4$. Thus these errors sum to $C|\Gamma'|$.

If $u>4m'$ use a regular completion by clamping a **whole spatial cylinder** over a time interval of radius a fixed fraction of $\min(u,t')$ about the base. There are no excluded cells in this interval after allowance for the fixed collars. Use a smaller concentric interval for the comparison of expectations. The argument of §5 of the compact calculation works with these intervals and all spatial variables retained, as follows.

1. For clamped values and first derivatives of $f_i$ the four-dimensional cubes on the lift now have a common radius comparable to $\min(u,t')$ in the interior. For $h_i$ this is true of the whole time intervals. Repeated spatial slots in the cover series cost the sum of their exponential bounds. Consequently the anchored regular terms and the gradients of the compared potentials on a smaller interval agree to exponential accuracy in that radius in moments. In particular the classical comparison subtracts constants and linear terms identically, so no extensive factor of $b_i$ is introduced.
2. Cutting to this smaller interval by interpolation with the decoupled complement costs the same exponential accuracy. Across the cut, the mixed Hessian rows bind the change of gradient at each site by an exponential in distance to the cut. Use the covariance estimate with a weight in time about the anchor. The test and its gradient have bounded weighted moments. Summing over all spatial sites of the interval can cost a polynomial in $m'$ which is absorbed by reducing the exponent since the radius is at least a fixed multiple of $m'$. Interpolate the restricted potentials with the same compact factors on the common interval. The gradient difference just bounded gives the same accuracy for the expectation. Identifying the other temporal copies of the inner variables in one system costs exponentially little by this argument or the derivative sum over the distant copies. The $h_i$ tilt stage is treated with the full $f_i$ law, exactly as in (6).
3. On the regular cylinder the extra anchored part up through the old tilt is exactly (4), and the new integral is the second term of (6). These cancel the added outgoing $h_{i+1}$. The remaining formal comparison uses the original cover transfers. All clamped output evaluations differ from those of this regular completion at the base by the same exponential estimates.

The cost at each such site is therefore $C e^{-c\min(u,t')}$. The sum over $u>4m'$ is at most $C|\Gamma'|+C M_{i+1} e^{-c' t'}$, since $(m')^3 e^{-c m'}$ is bounded. This proves (11), including the case of no marks. The two-region argument is useful here. Using a cylinder completion everywhere and bounding each near-base error by a constant on the **whole** nearby spatial slab could lose a divergent factor per mark.

## 6. End of the comparison

In the one-component integration of the last-steps proof use $\Psi_O+F_h^O$. The leading cut inequality is unchanged. The costs (10)–(11) are bounded by a constant per exception plus the stated time tail, and the interpolation deleting the interior still uses the compact moment bounds. With empty marks at both ends, taking the small compact pieces gives the same lower comparison, including the new tilt. Therefore the two estimates (2) of that calculation hold with the extended $L_i+\sum h_i^\#$ and $t_{i+1}$ in place of the shortest period in the error. Iterate as there using the positive upper bound for all masks and the empty-mask lower bound. Use (3) here to absorb the polynomial volume ratio into the exponential in $b$, and sum the time errors by the dyadic period estimate. This proves (2).

In particular if $\log T=o(b)$ and (1) holds, then the comparison error in (2) tends to zero uniformly in $k$. This step does not yet compare the two terminal integrals. They have different mask domains in the bounds and the terminal regular action has interactions of unbounded time range.
