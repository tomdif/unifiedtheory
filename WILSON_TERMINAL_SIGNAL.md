# A bounded local signal and neutral spectral counts at the stopping scale

25 December 2026 AST · Conditional proof for review · [Local comparison](WILSON_TERMINAL_LOCAL_LAW.md) · [Arbitrary integer periods](WILSON_TERMINAL_ARCS.md) · [Earlier microscopic signal](WILSON_SYM27_SIGNAL.md) · [One-step transfer observations](WILSON_SLOW_NEUTRAL.md)

## 1. Scope

Use the original four-dimensional periodic isotropic $SU(2)$ Wilson action at coefficient $B$. Assume the estimates of [the local comparison, §2](WILSON_TERMINAL_LOCAL_LAW.md#2-exact-inputs-to-this-deduction) and the [running prescription](WILSON_SYM27_RUNNING_ERROR.md#2-a-parameter-with-uniform-decrease) throughout the indicated run. These are substantial analytical inputs, particularly the marked integration estimate. We use the translation-covariant finite-range auxiliary rule there. All transfer and energy claims here are for the **original Wilson law**.

Fix a sufficiently large constant $b^\dagger$ once. Stop at the last index $j$ just before the compensated parameter $x_i$ drops below $b^\dagger$. Thus $b=b_j=b^\dagger+O(1)$ and, as $B\to\infty$, the number of ticks per stopping unit is
$$
          D=2^j,\qquad
          \log D=\frac{3\pi^2}{11}B+O(1+\log B).                    \tag{1}
$$
This uses (2) of the running prescription, summing $O(1/b_i)$ with the compensated decrease. Constants can depend on $b^\dagger$, which is independent of $B$. Periods must be multiples of $D$ with their quotients sufficiently large, depending on the same fixed choices. Denote the spatial quotients by $m_i$ and their product by $V$. [Changing the periods](WILSON_TERMINAL_ARCS.md#4-consequences-for-the-actual-spectrum) removes divisibility, gives a version for every positive lower bound on the quotients and allows arbitrarily small fixed patch radii in the same units.

We obtain the following consequences with $0<u<v<\infty$ and $c,C>0$ independent of the cutoff and of all periods in that range.

* A gauge-invariant scalar reading in $[0,1]$, on a patch of diameter $O(D)$, has **positive** reflected spectral weight at least $c$ between $u/D$ and $v/D$ in fine tick energies. This holds in the stationary cylinder and on sufficiently long finite time periods, using signed differences in the latter. The reading is invariant under all three spatial center flips.
* In the stationary cylinder there are at least $c V$ neutral transfer states counting multiplicities in that interval. With $\gamma^0$ the neutral gap and $z_0$ the Perron-normalized neutral trace,
$$
 \boxed{\qquad
     \gamma\le\gamma^0\le v/D,\qquad
          \log z_0(t)\ \ge\ c V e^{-C t/D}\qquad(t\ge1).
       \qquad}                                                     \tag{2}
$$
Here $\gamma$ includes all sectors. The trace statement is stronger in large volume than a lower bound of order $V$ on the trace itself.

These are a nonvanishing local test, an **upper** constraint on the gap and a lower bound on thermal weight. They allow much lower positive energies too. They do not prove a positive lower edge. The normalization $D$ is fixed by the running rule, not yet identified with an independent two-loop or experimental scale. No full Euclidean invariance or identification of local continuum Yang–Mills fields is assumed or deduced by (2).

## 2. A separated signal in the Gaussian comparison

In the notation of the local comparison let $R_j(t)$ be the one-color covariance for face 12 between the origin and $t$ steps in direction 4 in the infinite Gaussian law $\mathcal G_j$. We claim, uniformly in $j$ for sufficiently large integer $t$,
$$
                 c_0 t^{-4}\le R_j(t)\le C_0 t^{-4}.               \tag{3}
$$
Indeed $M_j(p)=I+O(|p|^2)$ near zero with uniform derivatives from the [positive extension](WILSON_SYM27_POSITIVE.md#2-a-uniformly-positive-extension-from-exact-two-forms). Let $\Pi$ be the orthogonal projection onto curls in Fourier space. Its derivatives of order $r$ are $O_r(|p|^{-r})$ off zero by the formula with $e^{ip_\mu}-1$. The covariance symbol is
$$
              \Pi[I+\Pi(M_j-I)\Pi]^{-1}\Pi .
$$
Uniform positivity and differentiation show that its difference from $\Pi$ has derivatives of orders $r\le5$ bounded by $C_r |p|^{2-r}$ near zero and uniformly bounded away from zero momentum. Thus its time coefficient is $O(t^{-5})$. The fifth derivatives are integrable in four dimensions and integration by parts on the complement of a ball of radius $\epsilon$ costs vanishing boundary terms, including $O(\epsilon)$ at the fourth derivative.

For $\Pi_{12,12}$ put $a^2=\sum_{i=1}^3\sin^2(p_i/2)$ and $d^2=\sum_{i=1}^2\sin^2(p_i/2)$. Its exact time coefficient at fixed nonzero spatial momentum is
$$
          d^2\,\frac{e^{-2t\operatorname{arsinh}a}}{a\sqrt{1+a^2}} .
$$
This follows from the geometric Fourier series of the reciprocal of $a^2+\sin^2(p_4/2)$. Integrate with normalized Haar on the spatial momentum torus. The integrand is bounded by $C|p|e^{-ct|p|}$. It is at least $c/t$ on a fixed fraction of the shell $1/t\le|p|\le2/t$ where $d\ge a/2$. This proves (3).

With $\sigma_j$ the variance per color, the limiting Gaussian covariance of the two scalar observations $y(Z)=e^{-|Z|^2}$ is
$$
     R_j^y(t)=\left[(1+2\sigma_j)^2-4R_j(t)^2\right]^{-3/2}
                                       -(1+2\sigma_j)^{-3}.
$$
Here $\sigma_j$ is uniformly bounded by (4)–(5) of the local comparison. The formula follows by three real two-variable Gaussian integrations. Thus $c_1 t^{-8}\le R_j^y(t)\le C_1 t^{-8}$ for the same large times. We will use two **fixed** times $T$ and $K T$ with integer $K$ so large that $C_1 K^{-8}<c_1/4$.

## 3. Returning to a bounded reading of the original field

At a final site $a$ use $Y_a=\exp(-b|\operatorname{Im}(U_j)_{p_a}|^2)$ for face 12. Generate the output links and mark decisions in their original order from the fine field $U_0$ and independent random variables. The output link pins are independent conditional on the input links and marks, with radial laws about the repaired centers. The subsequent Bernoulli decisions can use separate uniforms. The [test, thinning and birth decisions](WILSON_SYM27_QUIET_TEST.md#3-marks-that-can-be-charged-at-their-own-sites) use a fixed range. In particular thinning has only sixteen successive offset rounds. A repair reads the shell and paths within a fixed finite enlargement. These facts concern the forward sampling rule. The range of an evaluation used to approximate its integrated density does not enter the sampling rule.

It follows that $Y_a$ uses links of $U_0$ within distance $rD$ of $Da$ for a fixed integer $r$, and random variables only inside cones of the same scaled bound. Sum the finitely bounded per-step radii times $2^i$ over $0\le i<j$. In particular
$$
                  f_a(U_0)=\mathbb E[Y_a\mid U_0]\in[0,1]            \tag{4}
$$
has the same link support. It is gauge invariant since the paths used in the repair transform covariantly, each pin law is covariant and $Y_a$ is gauge invariant. Coarse translations give fine translations by multiples of $D$. The center seam for each spatial flip can be taken outside the support of one reading, since its extent is strictly less than the period with margin. Moving that seam changes the flip by a vertex gauge transformation. Thus $f_a$ is neutral. If two of the cones are disjoint, their output noises are conditionally independent, so
$$
              \operatorname{Cov}(f_a,f_{a'})=\operatorname{Cov}(Y_a,Y_{a'}).
$$

Choose $T$ in §2 greater than $2r+2$ and above the threshold of (3). Keep $T,K$ fixed before increasing $b^\dagger$. Apply [the local law (1)](WILSON_TERMINAL_LOCAL_LAW.md) to the scalar and to its products at both indicated displacements. The Lipschitz and boundedness constants are finite. Thus on sufficiently large periods and for sufficiently large but **fixed** $b^\dagger$, with $f=f_0$,
$$
    \operatorname{Cov}(f,\tau_{TD}f)
          -\operatorname{Cov}(f,\tau_{KTD}f)\ge\Delta>0               \tag{5}
$$
uniformly. One can take $\Delta=c_1 T^{-8}/2$ after decreasing $c_1$. All constants are independent of the earlier depth. The difference is useful since an unmoving random variable would make no contribution.

## 4. A finite positive band

Let $A=\theta\tau_{-rD}f$, $B'=\tau_{rD}f$, both on $[0,2rD]$ with spatial translations indexed by the final spatial site $x$ when needed. Center each. Put $s=T-2r>0$, $s'=KT-2r$. Reflection at time zero gives
$$
    C_{AB'}(s)-C_{AB'}(s')\ge\Delta,\qquad
          C_{AB'}(z)=\mathbb E[(\theta A)\tau_{zD} B'] .
$$
This use of two readings does not require the forward blocking to commute with reflection. The Wilson transfer yields a positive two-by-two matrix of measures $\nu$ in the energy variable $E$ in stopping units, with
$$
             C_{AB'}(z)=\int e^{-z E}\, d\nu_{AB'}(E).
$$
For a time period $P D$ and $0\le z\le P-4r$ with $zD$ integral, use the [reflected insertion formula](WILSON_FILTER_CALIBRATION.md#2-the-calibration-and-the-class-of-measurements) and polarization. Both diagonal measures have mass at most one and moment at $P-4r$ at most one. These endpoint bounds hold for the total variation of the off-diagonal entry too by Cauchy–Schwarz.

On $E<0$ the absolute contribution to the difference is therefore at most
$$
                    \frac{s'-s}{e(P-4r-s')}.
$$
Divide the multiplier by $e^{-(P-4r)E}$ and use the maximum of $x e^{-a x}$. On $0\le E<u$ the contribution is at most $(s'-s)u$, and on $E>v$ at most $e^{-s v}$. Fix $0<u<v$ and a minimum $P$ so that these three costs total at most $\Delta/2$. Since the multiplier is at most one on the remaining interval, matrix positivity gives
$$
      \nu_{AA}([u,v]),\ \nu_{B'B'}([u,v])\ \ge\ \Delta^2/4=:\delta.   \tag{6}
$$
The proof is uniform over all admissible volumes.

Send time to infinity at fixed fine spatial periods. The bounded local pairings in (5) pass to the stationary cylinder by trace convergence. Repeat this argument there with nonnegative transfer energies and no negative-tail cost. The two vectors of the ordinary stationary reflection construction are neutral. Explicitly, a positive-time reading maps to its conditional expectation given the initial cut in the stationary chain. The transfer commutes with the flip, the Perron vector is invariant, and the supported slab functions are invariant. This proves the local claim and the upper bound on $\gamma^0$.

## 5. Counting linearly many states

Use the proxy coupling (16) in [the whole-layer comparison](WILSON_TERMINAL_LOCAL_LAW.md#8-simultaneous-comparison-of-a-whole-layer), after taking the infinite time limit at fixed spatial periods. Pack a set $I$ of $n\ge c_r V$ spatial points with disjoint cones in a layer, for instance by maximal packing at cyclic maximum distance greater than $2r+2$. Write $Y$ and $Z$ for the restrictions to $I$ of the layer variables and their proxy. Their coupling has
$$
    \mathbb E|Y-Z|^2\le C V/\sqrt{\log b},\qquad
    \log\mathbb E e^{q\cdot(Z-\mathbb E Z)}\le C|q|^2 .               \tag{7}
$$
The norm is the ordinary Euclidean norm in $n$ coordinates. Use a probability kernel from $Y$ to $Z$ realizing this joint distribution. The underlying spaces are compact metric, so a regular conditional distribution suffices. Apply it after drawing the indicated layer in the slab for $B'$. Write $b_x'$ for the centered stationary vectors of the readings $B'_x$, and $z_x$ for those of the corresponding proxy coordinates, centered and averaged over both the original auxiliary randomness and the last kernel. These new readings can use the whole spatial slice but stay in the time slab. They remain neutral because the selected cones are disjoint and the joint conditional law of $Y$ is the product of the separately invariant output laws. The same argument as for (4) applies to each.

Projection to the initial cut contracts $L^2$, and centering and averaging also contract it. Consequently
$$
              \sum_{x\in I}\|z_x-b_x'\|^2\le C V/\sqrt{\log b}.
$$
For the projection $P_{[u,v]}$ on the indicated neutral band, (6) implies $\sum_x\|P_{[u,v]} b'_x\|^2\ge n\delta$. Increase $b^\dagger$ once so that the error is at most $n\delta/4$ uniformly. By the triangle inequality in the direct sum,
$$
                  \sum_x\|P_{[u,v]}z_x\|^2\ge n\delta/4 .             \tag{8}
$$
On the other hand $\|\sum q_x z_x\|^2\le2C|q|^2$ by conditional contraction and differentiating (7) at zero. The Gram matrix of the projected family has this same norm bound. Its rank is at least $n\delta/(8C)$ by (8), proving the volume count. This does not use a count of states inferred solely from a large partition function.

## 6. An extensive logarithm of the neutral trace

Let $\mathcal P$ denote the self-adjoint stationary Markov transfer, obtained by conjugating the Perron-normalized transfer by its ground state function. Denote by $\Pi_0$ the average of the eight spatial flips. It is an orthogonal projection and a Markov kernel. Use two stationary cuts whose transition is $\mathcal P^l\Pi_0$, $l\ge1$ integral. The mutual information of the cuts is at most $\log z_0(2l)$. Indeed their density relative to product marginals is the kernel of the transition in stationary measure. Its squared integral is the Hilbert–Schmidt square $\operatorname{Tr}\mathcal P^{2l}\Pi_0=z_0(2l)$. Apply Jensen to the log of this density under the joint law.

Independently from those two cuts generate the entire one-sided slab experiments of §5, with fresh auxiliary random choices and the same proxy kernel. This yields vectors $Z,Z'$ with the marginal in (7). Each conditional centered mean is $z_x$ on its corresponding cut. In particular, by (8),
$$
   \mathbb E[(Z-\mathbb E Z)\cdot(Z'-\mathbb E Z')]
           =\sum_x \langle z_x,\mathcal P^l\Pi_0 z_x\rangle
                  \ge (n\delta/4)e^{-v l/D}.
$$
The positivity here uses the squared projections of the **proxy vectors themselves**. Subtracting an error at every long time in a direct observation of the original layer could swamp the signal.

Under product marginals, conditioning on the first vector and applying (7) to the second bounds the log moment at real $\xi$ of the same scalar product by $C\xi^2 n$, since $Z\in[0,1]^n$. The entropy variational inequality and optimization in $\xi$ give
$$
        \log z_0(2l)\ \ge\ I(Z;Z')\ \ge\
                       \frac{n\delta^2}{64C} e^{-2v l/D}.            \tag{9}
$$
The first inequality uses data processing for the independent kernels. Monotonicity with $l=\lceil t/2\rceil$ proves (2) for all $t\ge1$. The constants may be small even in the units specified by (1).

## 7. Meaning of the scale

Equation (2) gives an upper bound $e^{-(3\pi^2/11)B+O(\log B)}$ on the gap in ticks on all these compatible large spatial boxes. It is conditional on the uniform analytic inputs, so this is distinct from [the direct power-law bound](WILSON_SLOW_NEUTRAL.md) on the ordinary Wilson action. It also supplies a necessary size for the one-cube purity tests. Indeed a proposed all-larger-volume estimate $\gamma^0\ge g/a$ in ticks, with fixed $g>0$ and tested side or clock $a$, would have to obey $a\ge (g/v)D$ by testing even one sufficiently large compatible side. Thus [the short neutral criterion](WILSON_INTEGER_DISC.md), if used on a refining family with tested side $a=O(D)$, would be at the correct order in these units. The requisite small input remains unknown.

Conversely any such lower bound for all large spatial sides would overlap (2) at actual finite energies in the units (1). The spatial and temporal positions of (4) use a fixed multiple of $D$ and its range is bounded. In particular its positive spectral signal does not use a norm blowing up with the cutoff. Passing from bounded-patch tests to local continuum fields with arbitrary small supports and the requisite spacetime symmetries calls for additional arguments.

