# Linear transport of very small sources whose support grows with the coupling

23 December 2026 · Research proof for review · [Smooth transport](WILSON_SYM27_SMOOTH_TRANSPORT.md) · [Compact reference](WILSON_SYM27_COMPACT_REFERENCE.md) · [One connected insertion](WILSON_SYM27_INSERTIONS.md)

## 1. The two spatial estimates

We use $x_i=b_i+O(1)$ of [the decreasing-parameter calculation](WILSON_SYM27_RUNNING_ERROR.md#2-a-parameter-with-uniform-decrease), so $x_i-x_{i+1}\ge\sigma>0$ and $|b_i-b_{i+1}|$ is bounded. All conclusions are for $b_i$ above a sufficiently large fixed threshold. The constants can be very large.

Keep $f_i$ of (5) of the compact calculation in the reference law. No source treated in this note is put into its potential. On the regular cover let
$$
  \mathcal K_i g(V)=\sum_{\xi\in\{0,1\}^4}
       \left\langle g_\xi\big(\exp(tY)\widehat U_i(V)\big)\right\rangle_{i,V},
    \qquad t=b_i^{-1/2}.                                              \tag{1}
$$
The formula means left displacements on free links only. The law includes the entire tilt by $f_i$, and the fixed compact factors. For a translated real gauge-invariant density $g$ write $\mathcal Cg=g-g(I)$ and use
$$
                 g_{i+1}=\mathcal C(\mathcal K_i g_i+v_i),\qquad
                 g_0=0 .                                             \tag{2}
$$
Here $I$ inside a density denotes the identity field. All derivatives are ordered left-frame derivatives as in the smooth transport proof. Only three derivatives of $g$ will be used. The compact reference tilt has the fourth.

Assume $v_i$ is gauge invariant and depends only on a patch of radius $\le Q b_i$ about its base. Suppose its value and all its specified derivatives through order three are bounded by
$$
                        C b_i^p e^{-(\beta+\eta)x_i},                 \tag{3}
$$
with fixed $Q,p,C$ and $\beta,\eta>0$. The choices of $\beta,\eta$ and $Q$ may come **after** the tube radius has been fixed. The claim is that on a suitable sequence of regular domains,
$$
    \|g_i\|_{C^3\ {\rm summed}}\le e^{-\beta x_i},\qquad
    \sup_e e^{a_0|e|}\sup |D_e g_i|\le e^{a_0 H_1 b_i} .               \tag{4}
$$
The first norm sums the suprema over all slots, including the value, as in (1) of the smooth transport argument with weight one. A fixed $a_0>0$ depends only on the original regular estimates. $H_1$ can be any sufficiently large constant after $Q$ is fixed. These bounds include the case of finitely many recursions, with separately specified constants and a common threshold. There is an analogous value bound $C e^{-\beta x_i}$ on the subtracted constant at step $i$. The two bounds in (4) serve different purposes. The first keeps the magnitude small under arbitrarily many steps. The second makes a finite-range replacement accurate to $e^{-D b_i}$ for **any** fixed $D$ by increasing its range.

There is a potential circularity here. With a fixed exponent in the norm of the smooth transport proof, a source (3) could cost $e^{s Q b_i}$. Starting that proof afresh with $s$ chosen from $Q$ might force a smaller tube and a smaller $\eta$ before $Q$ could be chosen. We give details of an order of choices avoiding this.

## 2. A weight with a later choice of tail rate

Fix a small $s_0>0$ **before** choosing the grouping size, as specified below. Later let $0<s_1<s_0$ and take $H_0$ large. Use
$$
 w(n)=\exp\big(s_0\min(n,H_0)+s_1(n-H_0)_+\big).
$$
It is nondecreasing and submultiplicative, with $w(n+u)\le w(n)e^{s_0u}$ for $u\ge0$. For any fixed list of polynomials $p_0$ and constants $c_0$, and $L\ge2c_0$, we can choose $H_0$ after $s_1$ to give
$$
   \sup_{n\ge0}
       \frac{|p_0(1+n)|\, w(c_0(1+n)/L)}{w(n)}
                              \le C_{p_0,c_0,s_0},                   \tag{5}
$$
where the right side is independent of $s_1,H_0,L$. Indeed for $1\le n\le H_0$ use the rate $s_0$ over an interval of length at least $(n-1)/2$. For $n>H_0$ use $s_1$ over that interval and make $H_0$ large enough to bound the polynomial times the exponential by one. The same argument bounds $\sup(1+n)^p/w(n)$ for each of the finitely many powers used below.

Write $N^w$ for the summed norms through order three with weight $w(\max|e_l|)$, $H^w$ for the corresponding Hessian norm at identity, and $m$ for the six-by-six quadratic response. All norms are on the same regular sets as in the smooth argument. The estimate $|m(g)|\le C H^w(g)$ has uniform $C$ by the polynomial bound just noted.

### 2.1 Deterministic uniformity

The following grouped direct estimates are uniform in this weight choice. Use $L=2^a$ large, $d$ small, then tube radius $r$ small. With $\mathcal P$ the stationary sum over the group and $\mathcal P_X$ its fixed-displacement version, the needed estimates for $g(I)=0$ are
$$
 \begin{aligned}
 m(\mathcal P g)&=m(g),&
 H^w(\mathcal P g)&\le C |m(g)|+(C/L) H^w(g),\\
 N^w_3(\mathcal P_X g)&\le (C/L^2)N^w_3(g)+C_L H^w(g)
                                      +C_L(d+r)N^w(g),\\
 N^w_1(\mathcal P_X g)+N^w_2(\mathcal P_X g)+N_0(\mathcal P_X g)
              &\le C_L H^w(g)+C_L(d+r)N^w(g).                      \tag{6}
 \end{aligned}
$$
Use the same larger exit and smaller entrance domains and the same margins as in §§1–5 of [the smooth proof](WILSON_SYM27_SMOOTH_TRANSPORT.md). We spell out the weight changes in its derivation.

For an input tuple of maximum radius $n$, all the coordinate paths, face fillings and connectors for the rooted link rows in that proof stay within $c_0(1+n)$ of the input base. The projection of each such point lies within $c_0(1+n)/L+C$ of the output base. In each derivative product, write the location of an external slot as a projected point plus its additional row displacement. Thus the **single** weight of the whole tuple is at most
$$
    C\, w(c_0(1+n)/L)\prod_{\rm rows}e^{s_0|\text{additional displacement}|}.
$$
The product is only on the extra displacements from these projected points. Do not put one copy of the first weight on each row. For the $\ell^2,\ell^4$ and difference estimates on the linear curvature rows use (6) there at rate $s_0$ about the respective projected points. Shifting the offsets by a fixed vector permutes their reduced cell positions, with the common translation already accounted for above. For a nearest-neighbor difference crossing the cell boundary the row norm includes the adjacent-cell shift as in the original estimate. Telescoping longer differences adds only a polynomial in $1+n$. The same convention works for the perturbation of these rows at nonflat links and for the higher derivatives of rooted links. All powers from path enumeration, area factors, differentiation and telescoping are fixed. The common exponential row estimates of §3 there apply without a change of radii depending on $s_1$.

Consequently (5) pays for all the area and path factors in the Hessian replacement (11) there, giving the first line of (6). For the highest third derivative use the product of cell norms $2,4,4$, yielding $C/L^2+C_L(d+r)$. For the terms with one or two input derivatives compare to the rooted field at identity as in §2 there. The frame rotations and the extra derivative integrated on the consecutive-clamp arcs cost fixed polynomials. In an arc with an extra differentiated slot take $n$ to be the maximum radius including that slot. The variation of such a slot of radius $m$ appears in at most $m+2$ comparisons and each arc costs at most a constant times the bottom chord. The rotations on a tested frame likewise cost a polynomial in its own radius times the bottom chord. Estimate all these polynomials together by (5), now with up to three input derivatives. The first derivative at identity vanishes. This proves the lower-slot bounds with the displayed coefficient of $d+r$. For the value sum the consecutive increments from the identity using $\sup (1+n)/w(n)$ and the bottom margin. This proves (6). In particular the constants determining the required $L,d,r$ were fixed without $s_1$. The assertion does not follow just by replacing an exponential by an arbitrary weaker weight in a final norm inequality.

### 2.2 Errors from averaging

Choose $s_0$ sufficiently small relative to the regular localization and mixing rates of the compact law with the $f_i$ tilt. These rates are available before grouping. For a fixed $s_1,H_0$ the weight is equivalent to $e^{s_1 n}$ with comparison constant at most $e^{s_0 H_0}$. We can pay this constant on errors that tend to zero with $t$.

For one linear average the direct derivative terms through order three have $N^w$ bound $C N^w(g)$, with the finitely chosen weights. All the terms involving a derivative of the law have summed weight at most $C t N^w(g)$. To verify the last claim repeat the argument of [§3 of the response proof](WILSON_SYM27_RESPONSE.md#3-response-at-the-reference-law). The distinguished factor receives at most two derivatives. Subtract its value at $Y=0$ in the cumulant and use one extra derivative and the first moments. Its gradient also has this $O(t)$ factor. The remaining score products and their first $Y$ derivatives have exponential moment bounds around the specified slots at a fixed positive rate, including the contributions from fourth derivatives of $f_i$. In fact a term from $f_i$ has the weak exponential slot sum about its base. With a specified slot, distance to that slot is bounded by twice the maximum radius. Summing the bases first with a fixed smaller exponent gives the required gradient tails. The split of at most three score slots in the outer quarter of the maximum radius, as in that proof, gives a summed error at rate $s_1$, uniformly for $s_1\le s_0$ except for constants. The high reference contributes the compact covariance bound from §2 of [the compact calculation](WILSON_SYM27_COMPACT_REFERENCE.md#2-estimates-on-the-compact-law).

In orders one and two, comparison of the direct derivative with its value at zero noise also costs $C t N^w(g)$ in the summed norm. Interpolate the displacements along their radial segments at fixed $V$, using at most three derivatives of $g$ and one extra factor $tY_h$ with bounded moment. The exponential row bounds on the stationary shifts and the factor two in the projection of distances give the same slot summability. No second-order expansion in $t$ is needed here. Lower-order boundedness, using the covariance terms with one fewer distinguished derivative, also holds with just the corresponding input norms through order two.

Over the fixed group, the derivative formulas differ from the averaged direct formulas in (6) by at most $C_{L,w} t N^w(g)$ through order three, and the identity Hessian differs from that of $\mathcal P$ by the same bound. For the first statement substitute the direct chain rules at successive phases, propagating errors only through direct rows. For the second telescope with deterministic maps on the input side and use the two-derivative boundedness on the remaining steps. These operations are the linear part of [§7 of the response proof](WILSON_SYM27_RESPONSE.md#7-consecutive-steps). Centering after a step has no effect on the derivative formulas and a group of centered linear averages equals the centered composition, since constants map to constants.

## 3. Stability and the second bound in (4)

The finite triangular weighting of $H^w,N^w_3,N^w_1,N^w_2,N_0$ in (6) gives an equivalent norm $Z$. Choose $L$ sufficiently large simultaneously for (6) and for the original regular grouping, then $d,r$ small. A sufficiently large threshold on $b$ later absorbs the errors in §2.2. For $p_i=|m(g_i)|$ and $Z_i=Z(g_i)$, over each full group of length $a$ starting at $i$,
$$
 \begin{split}
  Z_{i+a}&\le \tfrac12 Z_i+C p_i+C_{L,w} v_*,\\
  p_{i+a}&\le p_i+C_{L,w} b_i^{-1/2} Z_i+C_{L,w}v_* ,                 \tag{7}
 \end{split}
$$
where $v_*$ is the maximum of the source norms $N^w$ on this group. At every partial group a bound $C_{L,w}(Z_i+v_*)$ suffices, with sources only up to the phase in question.

Take $s_1 Q<\eta/8$ and $H_0$ as in (5), after $Q,\eta$ are known. The factor $e^{s_0 H_0}$, the derivative tuple counts in the patch and the polynomial in (3) are absorbed for sufficiently large $b$. Thus $v_*\le C e^{-(\beta+\eta/2)x_{i+a}}$. Fix $\zeta>0$ so small that $1+\zeta C<e^{\beta\sigma a/2}$. Then increase the threshold so that $C_{L,w} b_i^{-1/2}<\zeta/2$. Multiply the inequality for $p+\zeta Z$ from (7) by $e^{\beta x_{i+a}}$. The coefficient on the similarly weighted preceding norm is at most $e^{-\beta\sigma a/2}$. The remaining source is at most $C_{L,w} e^{-\eta x_{i+a}/2}$. By a geometric sum and the prefix bound the first estimate of (4) holds, even with an arbitrarily small fixed prefactor by increasing the threshold. This argument permits constants depending on the finite list of grades in a later application.

For the second estimate let $B_a(g)=\sup_e e^{a |e|}\sup|D_e g|$. With a fixed sufficiently small $a_0>0$,
$$
     B_{a_0}(\mathcal K_i g)\le C B_{3a_0/4}(g)
                           \le C B_{a_0}(g)^{3/4} N_1(g)^{1/4}.       \tag{8}
$$
Use the differentiated law once. In the direct term the input rate becomes $3a_0/2$ in output positions, up to an absolute offset and the exponentially local stationary shifts. In the covariance term the gradient of the observable has this same localization, while the gradient of the score has a rate fixed by the regular estimates. Apply the weighted covariance bound with exponent strictly between $a_0$ and $3a_0/2$, smaller than the score and mixing rates. This proves the first inequality, and the second is pointwise interpolation. On the finite active sets the same proof applies, so the bound passes to the cover. For (3), $B_{a_0}(v_i)$ is bounded by $C b_i^p e^{a_0 Q b_i}$. Choose $H_1>Q+1$. Using $b_{i+1}=b_i+O(1)$, (8) and the first part of (4) close the second bound by induction for large $b_i$.

## 4. Finite readings for the linear term

On arbitrary fields use $g_i^\#$ by clamping at the largest cube of a small common regular threshold, capped now at $\lceil G b_i\rceil$ in input units. The threshold is within the enlarged domains for all phases and all actual quiet fields have ample margin inside it. Fix such a choice before the actual test thresholds. At an anchor with a regular cube of radius $u\le G b_i$, values on any two allowed clamped completions differ by at most
$$
              C \exp(a_0 H_1 b_i-a_0 u/2)                            \tag{9}
$$
using the consecutive clamp estimate and the first derivative tail in (4). This assertion uses the margin on the common regular threshold for the intermediate arcs. The same estimate compares with a globally regular field of this threshold. On rough fields the uniform bound by $e^{-\beta x_i}$ still holds.

Here is a useful comparison with a single free insertion. On a quiet patch take the compact reference restricted to a region containing the readings of $g_i^\#$ and an $R$ collar as in [§3 of the insertion proof](WILSON_SYM27_INSERTIONS.md#3-making-the-readings-local). Evaluate $g_i^\#$ at the actual input with no $T$ and no marks. Sum the resulting means over the 16 cell offsets. Choose $G$ sufficiently large after $H_1,D$, and use a patch of radius $C(G+1)b_i$ about the output anchor containing all these data, the output clamping radius and the test margins. On this patch assume the original quiet tests pass. The difference of this sum from the clamped output value of $\mathcal K_i g_i$ is at most $e^{-D b_i}$. Here the means may use the smooth extension of the insertion proof, whose outer cutoff equals one in this case. The clamping convention on the output is the one for (2), with radius $\lceil G b_{i+1}\rceil$.

To verify this, clamp a larger quiet cube of $V$ to the cover. In the true compact law on the completed field, the input is globally small by the one-step bound and the displacement cap, with the common clamping margin. Equations (8)–(9) give the needed accuracy for replacing the output density and the input observable by their clamped values. A cover ball of changing external links need only agree on the stated enlarged patch. Now freeze all vectors beyond the reading collar of the input observable at zero. The relative marginal comparison applies also in the cover limit by finite exhaustion. For this bounded signed observable use its absolute bound times the density-ratio error. On the restricted region the remaining change of the normalized law costs at most a polynomial in $b_i$ times $e^{-cN}$ in log density. In fact the gradients of the regular potentials on this region agree to this accuracy per slot, by the uniform truncations of the stationary shifts and the classical and correction rows. For the $f_i$ tilt use the first-derivative consecutive-clamp comparison with the cap $N$, reserving an exponential to sum anchors far from the differentiated slot. The two completions are compared only in a quiet region with a larger data collar. These estimates are uniform on the compact cube. Integrate their gradient difference using its diameter in each vector, as in §4 of the conditional density proof. The change of centers in the observable itself costs $C e^{-cN}$ by the summed first derivatives on the common small domain. The numbers of sites in these patches are polynomial in $b_i$ for each fixed $G$. Thus the coefficients chosen for $N,R$ can be independent of $G$, with the final lower threshold on $b_i$ increased after $G$. Take the patch large enough for the actual input and output cap comparisons and increase $G$ to pay (9). This proves the comparison.

Near output marks we can always use the sum of the absolute bounds $C e^{-\beta x_i}$ on these two versions of a singleton. The discrepancy can be kept as an interaction supported only when a mark is nearby. There is no need to propagate a density-ratio error as a new arbitrary smooth function.

The same reasoning applies if the finite-radius source $v_i$ is included in the output comparison. Take $G>2Q+2$ so its value on the clamped quiet output agrees with its actual value there. One can apply the argument at successive fixed grades, choosing each $Q$ from the **earlier** grades and the model constants. In this usage the contribution of a singleton of the very same grade must be isolated in (1), before bounding the remaining terms by (3).
