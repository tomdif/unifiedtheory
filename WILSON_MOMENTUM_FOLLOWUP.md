# A test for one gapped physical phase by ordinary Wilson readings

[Momentum estimate, §6](WILSON_THREE_PHYSICAL_REVIEW.md#6-an-alternative-test-with-a-positive-baseline-decay-rate) · [Phase algebra](WILSON_PHASE_MOMENT_AUDIT.md) · [Joint measures](WILSON_SHIFT_CELLS.md#2-audit-of-the-continuum-inputs)

This mathematical reduction uses the pinned construction. It has no new Lean verification. I find no strict improvement to the cone exponent from the audited upstream decay or copy bounds. But a search for **one** gapped physical phase can allow a different weighting of the ordinary readings for each time and each finite batch of probes. If every phase is gapless, at each proposed exponent a single finite batch obstructs every such weighting at all sufficiently large times.

## 1. Statement

Use the same accepted extraction. Write $X$ for its compact character space, $\rho$ for the full-support phase probability and $m_x$ for the lower edge of strictly positive energy in the attached actor at $x$. Allow $+\infty$ for an empty positive spectrum. Fix $0<a<b<\pi$ and $m=\sqrt{b^2-a^2}$. Use a smooth even $2\pi$-periodic bump $0\le W\le1$ strictly positive on $a<|t|<b$ in the principal interval and zero elsewhere there. Here retain its constant Fourier coefficient.

Take a countable family $A_j$ of separated compact positive-time smeared words total in every phase as in [the cell argument, §5](WILSON_SHIFT_CELLS.md#5-why-almost-every-cell-carries-a-signal). Write
$$
 V_{j,n}(x)=\int e^{-nE} W(k_1)\,d\mu_{x,A_j}(E,k),\qquad
 Y_{J,n}(x)=\sum_{j=1}^J V_{j,n}(x).
$$
These are continuous in $x$. For fixed spatial displacement the reflected pairing is a character value of a whole compressed word before smearing by Resolution.receives. Use Resolution.Out.weak, the uniform spread cap on separated compact supports and dominated convergence. Summation against the absolutely summable Fourier coefficients is uniform by contractivity and the bounded continuous zero-gap squared norms. The chamber measures equal the actor measures by the onto attachment, heat and spatial translation identities. Thus
$$
           0\le Y_{J,n}\le C_J e^{-an},
  \qquad C_J=\sum_{j\le J}\max_X\|[A_j]_x\|^2.
$$

The following are equivalent.

1. Some $x\in X$ has $m_x\ge m$.
2. For every finite $J$, at arbitrarily large **fixed physical integers** $n$,
   $$
                     \min_X Y_{J,n}\le (1+C_J)e^{-bn}.                 \tag{1}
   $$
3. For every finite $J$, at arbitrarily large such $n$, some polynomial $p$ in finitely many separated slab expectation functions and their conjugates, with $\rho(|p|^2)>0$, satisfies
   $$
       \frac{\rho(|p|^2Y_{J,n})}{\rho(|p|^2)}
                       <(2+C_J)e^{-bn}.                               \tag{2}
   $$

All fixed positive prefactors in the sufficiency direction may be replaced by $\exp(o_J(n))$. The polynomial may depend on $J,n$. The same weight must serve the entire batch at that clock.

**Proof.** A phase with $m_x\ge m$ has invariant masses at least $m$ off the origin. Lorentz covariance moves timelike support points to rest and nonzero lightlike points to arbitrarily low positive energy. Hence $E\ge b$ on the filter support, including periodic copies. This proves (1).

For (1) to (2), use the strictly larger tolerance, continuity, full support and uniform polynomial approximation of a continuous bump about a minimizer. The algebra separates points. Indeed the compression slots generate the ground algebra as a closed unital star algebra and the characters are distinct by Resolution.Out.onto. Their values are separated slab expectations. Smooth independent smearings also separate points by continuity of each phase table in separated coordinates, so they suffice. Apply complex Stone–Weierstrass.

Conversely suppose $m_x<m$ for every $x$. For each $x$ take a spectral support point with $0<E<m$. Its invariant mass $M<m$ permits a boost and rotation to spatial momentum $(p,0,0)$ with $a<p<\sqrt{b^2-M^2}$, hence energy strictly below $b$. The joint projection in the open region $E<b$, $W(k_1)>0$ is nonzero by covariance of support. Some $A_j$ detects positive mass there. Choose $s_x<b$ and a continuous function $0\le f_x\le1$ of $e^{-E}$ supported in $E\le s_x$ with
$$
          \int W(k_1)f_x(e^{-E})\,d\mu_{x,A_j}>0 .
$$
This persists with a positive lower bound on a neighborhood of $x$ by polynomial approximation and the same continuity argument as above. A finite subcover gives **fixed** $J$, $\epsilon>0$, $s<b$ with
$$
                 Y_{J,n}(x)\ge\epsilon e^{-sn}
                 \qquad(x\in X,\ n\ge0).                              \tag{3}
$$
This contradicts (2) even for arbitrary moving probability weights. No uniform constants on individual low-energy packets are needed.

## 2. Just powers of the tested reading

No separate search for localizing observables is necessary for existence. Choose $D_J>C_J$ and let $Z=1-Y_{J,n}/D_J\in[0,1]$. Then
$$
            \min_X Y_{J,n}=D_J\left(1-\lim_{r\to\infty}
                         \rho(Z^r)^{1/r}\right).
$$
This is the elementary $L^r$ limit, with full support ensuring the essential maximum is the maximum. In particular the strict upper test with $(2+C_J)e^{-bn}$ needs just **one finite power** for each successful $J,n$ if (1) holds. Conversely that finite-power test bounds the minimum, enough by (3). One may use any finite upper bound on $C_J$ throughout. The potentially large power and required precision remain uncontrolled.

Each moment here and in (2) can be read from the ordinary hierarchy. Truncate the spatial Fourier sums for fixed $J,n,r$ to arbitrary accuracy by absolute summability. Each remaining monomial is a product of phase expectations of whole separated groups. For point groups use the corresponding ground slots $P_0 B_i P_0$, with $B_i$ the bounded spread placements and $P_0$ the full ground projection. Conjugation uses the adjoint slab. The ground expectation of their product is exactly the phase integral of the product by multiplicativity and Resolution.Out.ground. Replace the interior $P_0$ by $e^{-T H}$ and send $T$ to infinity. Strong convergence, contraction and boundedness of the finite list of placements give the limit. Concatenation reads the approximant as one ordinary expectation with the groups separated by free time $T$. For smearings integrate with independent variables in each occurrence. The spread cap gives an integrable uniform bound on fixed separated compact supports. Finally each **fixed** such expectation is supplied by the ordered Wilson mesh-then-period limits. No convergence rate in $T$ or uniform passage with $n,r$ growing on a finite torus has been inferred.

## 3. What this says about the chosen actor

The minimum in (1) does not single out the preassigned $x_*=F.\alpha.\mathrm{atPoint}$. For that actor, in (2) require also that the tilted probability $\nu=|p|^2\rho/\rho(|p|^2)$ satisfy
$$
     \int |h_i(x)-h_i(x_*)|^2\,d\nu(x)<1/J\qquad(1\le i\le J)
$$
for a fixed countable separating list of slab expectation functions $h_i$. Such a list exists by second countability of $X\times X$ off its diagonal and the separating family above. If the chosen actor has the gap, localization around $x_*$ gives both strict tests. Conversely if it lacks the gap, the local signal lower bound used in (3) holds in a neighborhood of $x_*$. For sufficiently large fixed $J$, the extra tests force at least half the weight into this neighborhood. Indeed finitely many squared differences have a sum bounded below on the compact complement. Include their indices and the detecting probe, then increase $J$ to make the summed tolerance small. This contradicts (2) along its late clocks. The extra test uses selected phase values as data.

For existence, changing the selected character gives an admissible physical realization in this upstream interface. In [the pinned submission](https://github.com/yang-mills-group/YM/tree/55ba9fc36293b3f4d52c6b1f813169a0be76ee98/submissions/openai-20261028/submission), retain the calibration, room, sector, unselected chamber, resolution, ensemble and full contour of Spec.Final in YM/Spec/Closed.lean. Replace the chosen point, chamber and spread by $x$, L.chambers x and L.spreads x of EveryPhase.Almanac. The only point-specific certificate fields goes and heat come from (L.pantries x).counter and EveryPhase.every L x respectively. Use L.contours x and L.actors x with (L.cards x).fromPhase and EveryPhase.boundary_realizes L x for the chosen continuation and realization. See YM/Phase/Mixture.lean, YM/Bid/Corners.lean, YM/Next/BOUNDARY/Stage.lean and YM/EveryPhase/{Pack,Vacuum}.lean. For the original point L.baseR identifies the actor with the original action. This repackaging has not been compiled.

The construction's available inverse-square decay and the cone yield no proof here that (2) holds. The smooth filter can introduce subexponential suppression near its edge even in a massless model, while any fixed open interval immediately above that edge still forces obstruction (3). The criterion removes a demand for one common gap across mutually different physical phases when a single realization suffices.

## 4. Exact asymptotic distinction

Take positive weights $\gamma_j$ with $\sum_j\gamma_j\max_X\|[A_j]_x\|^2\le1$ and set $R_n=\sum_{j\le n}\gamma_j V_{j,n}$. Then with $-\log0=+\infty$,
$$
\begin{aligned}
 \lim_{n\to\infty} -n^{-1}\log\min_X R_n
                  &=\sqrt{a^2+(\max_X m_x)^2},\\
 \lim_{n\to\infty} -n^{-1}\log \rho(R_n)
                  &=\sqrt{a^2+(\inf_X m_x)^2}.
\end{aligned}
$$
Indeed $\{x:m_x<c\}$ is open for $c>0$ by a detecting word and a continuous positive energy cutoff compactly inside $(0,c)$, using continuity as in §1. The maximum is attained by compactness. The invariant mass bound gives the lower bounds on both decay rates. For the first upper bound take any finite $v$ strictly larger than the proposed rate. The obstruction proof works with energy ceiling $v$ and $a<p<\min(b,\sqrt{v^2-M^2})$. A finite subcover supplies the lower estimate on $R_n$ once $n$ includes those finitely many indices. For the second take any $v$ above its proposed rate and choose just one phase with $\sqrt{a^2+m_x^2}<v$. Its detecting neighborhood has positive probability by full support. Integration gives the lower estimate there. Let $v$ decrease. These formulas also imply the analogous individual exponent for each fixed phase by the single-phase argument.

For the explicit bump $\exp(-1/(|t|-a)-1/(b-|t|))$ inside the band the cone alone gives $R_n\le e^{-an-2\sqrt n}$, by $n(|t|-a)+1/(|t|-a)\ge2\sqrt n$ on principal representatives. This subexponential improvement is compatible with either limiting rate being exactly $a$.

