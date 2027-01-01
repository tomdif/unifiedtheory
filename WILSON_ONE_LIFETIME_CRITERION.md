# One stochastic lifetime on a two-cut prediction

29 December 2026 · Conditional mass-gap criterion · [Response bound](WILSON_PAIR_RESPONSE_LIMIT.md) · [Alternative on one frequency interval](WILSON_BAND_MASS_CRITERION.md) · [Local readings and reconstruction](WILSON_THREE_PROBABILITIES.md)

## 1. The new input

Use the original periodic four-cubes with their actual coefficients. Assume the [pair prediction inputs](WILSON_PAIR_CUT_FREQUENCIES.md#1-the-two-sets-of-spectral-weights) and the ordered field, primary approximation, generic convergence, local-to-selected, phase and reconstruction inputs of [the three-probability theorem](WILSON_THREE_PROBABILITIES.md#1-statement). No small-trace or auxiliary-rectangle assumption is needed in this implication. A unit of time is $D$ ticks, $m=PD$ and $4\mid m$.

Fix a nonempty open physical box with closure in positive time. For **every** event $A$ determined by the fine links inside that box define
$$
       v_A=\Pr(A\mid X_0,X_{m/2}),\qquad
       \bar v_A=m^{-1}\sum_{j=0}^{m-1}\tau_{j/D}v_A .
$$
Fix $q>0$, $0<r<1$. Use either generator of [the response estimate](WILSON_PAIR_RESPONSE_LIMIT.md#1-an-upper-bound-in-physical-units), started in the ordinary Wilson measure. Set $s=3 b_*q^2/(2D^2)$. At an independent exponential time of **mean $1/s$** measure the same prediction, with the same rule, on the changed field. The only new sufficient bound here is
$$
 \boxed{\displaystyle
  \limsup_{P\to\infty}\limsup_{D\to\infty}
    \sup_A\left[
        r\|v_A-\bar v_A\|_2^2
                  -\tfrac12\mathbb E|v_A(U_{\rm end})-v_A(U_{\rm start})|^2
           \right]\le0 .}                                           \tag{1}
$$
This bound is **open**. Under it, the selected mass is at least
$$
                    \boxed{\quad M=\frac{q r}{\sqrt{1-r^2}}.\quad} \tag{2}
$$
For example with the unit-rate heat bath at each original link, $q=\sqrt3$ and $r=1/2$, the mean time is $2D^2/9$ and (2) gives one in the chosen physical units. Any fixed positive fraction at any fixed positive multiple of $D^2$ would suffice. The prediction is conditioned on whole cuts, but the event may be confined to an arbitrarily small fixed box. No lower bound is requested on all functions of these cuts. Subtracting the empirical time average on the first term permits static components.

## 2. An event test controls the positive spectrum

Write $\mathcal D_s(v)=\langle v,R_s v\rangle$ with $R_s=L(L+s)^{-1}$. This equals the half mean square above by reversibility and the exponential clock. The time average is the orthogonal projection onto the zero frequency. In particular (1) follows if the same response bound holds only for $v_A-\bar v_A$, because $L$ commutes with time shifts.

For a bounded real $F$ in a slightly smaller box use a spare link with private endpoint in the remaining open set. A uniform variable from this link is independent of $F$ **and both cuts**, by integrating a vertex gauge change at the private endpoint. Thus for $|F|\le1$ the event that this uniform variable is at most $(1+F)/2$ has prediction $(1+v_F)/2$. The contribution of constants vanishes from both terms in (1). This proves the inequality for bounded real readings with a factor four on the error, and for arbitrary fixed bounds by scaling. Add the real and imaginary tests for complex readings.

On any converging subsequence of the reflected moments of such readings, [the frequency law](WILSON_PAIR_CUT_FREQUENCIES.md#4-no-mass-lost-at-the-moving-edge-of-the-frequency-range) gives
$$
       \liminf\|v_F-\bar v_F\|^2\ge\nu((0,\infty)).
$$
The [response estimate (1)](WILSON_PAIR_RESPONSE_LIMIT.md) and (1) therefore imply
$$
            \int_{E>0}\left(\frac{E}{\sqrt{E^2+q^2}}-r\right)
                                                  d\nu(E)\ \ge\ 0 . \tag{3}
$$
No identification of a finite-mesh static projection with a selected vacuum is used here.

## 3. Passing a possibly discontinuous test to primary words

The following transfer of signs will be useful also for the interval criterion. Write $x=e^{-E}$ on $[0,1]$ with $x=0$ for infinite energy. Suppose a bounded **upper semicontinuous** multiplier $B(x)$ has nonnegative integral on every limiting positive measure of bounded readings in the box. For (3), use the displayed multiplier off zero energy with $B(1)=0$, $B(0)=1-r$. The jump at $x=1$ is upward.

For a fixed finite linear combination of strictly ordered local primary words in a smaller box, approximate it exactly as in [the primary passage](WILSON_THREE_PROBABILITIES.md#3-passing-the-sign-to-all-local-primary-words). More explicitly, take $N$ perturbed placements at a fixed fine level $h$ with all spatial coordinates untied across placements. Take their mean after conditioning the finite-level products on the original field. For fixed $h,N$ the resulting reading has a fixed finite bound and for sufficiently fine levels has support inside the available box. For any finite list of nonnegative integer reflected lags the disjoint read cones permit the M20 replacement on the two sides. The untied terms converge by the generic convergence input and continuity. The $N$ diagonal terms cost $O(1/N)$ after normalization, by the uniform separated bounds. These facts apply to any fixed finite lag list, including lag zero by the positive separation. Hence by first fixing $N$, taking $h$ sufficiently large and selecting the ordered limits, then increasing $N$, one obtains a sequence of measures of bounded readings whose first arbitrarily many moments converge to the primary moments. Bounds of the readings need not stay uniform as this last step is taken. The total masses converge because the zeroth moment is included.

On $[0,1]$ this is weak convergence by polynomial approximation. The upper semicontinuous portmanteau inequality now gives nonnegative integral for the limiting primary measure too. This direction would require care for a test with the reverse jump at the vacuum.

For a single primary word $A'$ in a still smaller open box take linear combinations of its time translates by $0<u<\epsilon$ remaining in the same box. Their measures are $|\sum c_j e^{-u_j E}|^2 d\mu_{A'}(E)$ by the OS translation law. The span is dense in $L^2(\mu_{A'})$ by uniqueness of the Laplace transform on an open interval. Consequently a bounded multiplier with these nonnegative integrals is nonnegative almost everywhere for each such $\mu_{A'}$. The multiplier in (3) is strictly negative for $0<E<M$. The [selected-spectrum step](WILSON_SELECTED_HOLE.md) with the assumed hypotheses gives (2). In particular the only use of the short time translates is **after** passing to the primary hierarchy.

## 4. A version requiring just a fixed displacement

At a fixed positive integer $t$ take $g_A=v_A-\tau_t v_A$. One can replace (1) by
$$
       \limsup_P\limsup_D\sup_A
                   [r\|g_A\|^2-\mathcal D_s(g_A)]\le0 .            \tag{4}
$$
When $rq>1/t$ this gives the positive selected bound $rq-1/t$. Indeed $W(\omega)=2(1-\cos t\omega)$ is the squared multiplier for the difference, so [the weighted estimate (6)](WILSON_PAIR_RESPONSE_LIMIT.md#4-separate-energies-without-conditioning-the-probability-law-on-an-energy) and the frequency law give the sign of
$$
          \frac{E}{\sqrt{E^2+q^2}}(1-e^{-t\sqrt{E^2+q^2}})
                                   -r(1-e^{-tE}) .
$$
We dropped a common factor two and used the Cauchy Fourier integral. This bounded multiplier is continuous at zero, and strictly negative for $0<E<rq-1/t$ since $1-e^{-tE}\ge tE/(1+tE)$. Use §3. For example $q=4$, $t=1$ and $r=1/2$ give a sufficient test for a selected mass of at least one.

The rate or the fraction cannot be varied freely with the refining mesh in (1) or (4). An uncontrolled loss in either can remove the excluded interval. Both inequalities concern the actual conditional probabilities with the full ordered error, and neither is a consequence of the finite checks.
