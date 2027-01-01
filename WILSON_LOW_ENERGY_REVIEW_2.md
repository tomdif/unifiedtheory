# What the conserved Wilson stress trace excludes at low energy

This is a mathematical derivation from the actual reconstruction interfaces, without a new Lean build. For an accepted simple-group extraction the same stress trace probes a **nonzero timelike sector in every physical phase**. Its centered spectral measure has no lightlike part and satisfies an infrared inverse sixth moment estimate. The argument gives no positive lower edge for the entire spectrum, or even for this one spectral measure.

## 1. Results and scope

Use an accepted record $F$ with the selected trace tests and its every-character reconstruction $L$. Let $X$ denote the compact character space. Write $E=p^0$, $k=\mathbf p$, $s=E^2-|k|^2$ and use metric $\eta=(+---)$. For $x\in X$ let $\mu_x$ be the positive spectral measure of the stress trace after subtracting its **own** phase expectation. In particular its separated Euclidean two-point function is
$$
               C_x(t)=\int e^{-tE}\,d\mu_x(p),\qquad t>0 .
$$
Then
$$
 \boxed{\quad \mu_x\{s=0\}=0,\qquad
                \sup_x\int_{0<E\le1} E^{-6}d\mu_x<\infty .\quad}          \tag{1}
$$
There are $\delta>0,\ R<\infty,\ c>0$ independent of $x$ with
$$
                  \inf_x\mu_x\{s\ge\delta,\ E\le R\}\ge c.             \tag{2}
$$
The constants can depend on the extraction. In (2) one may use **one common Schwartz test of the uncentered trace**, with Fourier support compactly inside the positive timelike cone, producing a packet of squared norm at least $c$ in every actor. This is a spectral window, without compact spacetime support.

The argument uses the following interfaces from the [pinned submission](https://github.com/yang-mills-group/YM/tree/55ba9fc36293b3f4d52c6b1f813169a0be76ee98/submissions/openai-20261028/submission).

* The signatures in YM/EveryPhase/Extension.lean, Implement.lean and Tensor.lean give the symmetric, covariant, conserved stress tensor $T_{ab}$ on the actual vacuum domain. In their notation $M_{ab}=-\zeta_a\zeta_b T^{\rm Eucl}_{ab}$ and $-\zeta_a^2=\eta_{aa}$, so the Minkowski metric trace has exactly the Euclidean stress-trace label. Use covariant tensor indices. If momentum is the upstream Fourier covector, raise its index by $\eta$ when passing to $p$. This converts the dual Lorentz action in YM/Fields/Spectrum.lean to the ordinary one and leaves $E,s$ unchanged.
* Reselect a character as in [WilsonFinalGap](external/yang_mills/ThreeReadings/WilsonFinalGap.lean) using the same algebra, chamber, actor and contour of $L$ at that character. YM/TraceExtension/WilsonTrace.lean gives traceSpectrum_exists for **any** Final. Its TraceSpectrum includes laplace, core, boost and forward support. YM/TraceExtension/Link/Identity.lean, center_field, identifies the subtraction as a scalar multiple of the identity. These steps require no appeal to a new ultraviolet theorem at the reselected character.
* The nonzero input in §4 uses just the originally designated positive short-distance coefficient from the accepted trace tests, as in [Excitation](external/yang_mills/Excitation.lean). It is not needed for (1). The generic inverse-square estimate in EveryPhase.Completed concerns compact physical words. It does not imply (1).

## 2. A tensor inequality on true momentum space

Fix the phase and suppress its index. Denote the centered trace by $\theta$. Its zero-momentum atom vanishes by vacuum centering and the physical zero-energy projection onto the vacuum. Indeed apply TraceSpectrum.core to a test nonzero in Fourier space at zero.

On $p\ne0$ use the positive matrix of vacuum spectral measures for the components $T_{ab}$ and $\theta$, denoting the mixed entries by $N_{ab,\theta}$ and the $00,00$ entry by $\nu$. The trace entry is $\mu$. For clarity this matrix does not require a new field-value assumption at a point. For a smooth momentum cutoff $h$ equal to one on a compact set take the ordinary joint PVM matrix of the vectors created from the vacuum by tests with Fourier transform $h$. Restrict to the interior of that set. This agrees for nested cutoffs. Indeed multiplication of the Fourier test by a compact smooth function $g$ is application of $g(P)$ to the vector, by integrating translation covariance against its inverse Fourier transform. The integral converges in Schwartz seminorms before applying the continuous vacuum field map, since translations grow at most polynomially there. This proves consistency by first testing against smooth interior cutoffs, then uniqueness of locally finite measures. It gives the corresponding tensor transformation rule by covariance of the vacuum, the fields and the PVM. The choice of Fourier normalization is the one in TraceSpectrum.core.

Write $B_{ab}=dN_{ab,\theta}/d\mu$. Positivity gives absolute continuity and $|B_{00}|^2\,d\mu\le d\nu$, by taking the positive matrix of densities against its trace. For $\mu$-almost every nonzero momentum,
$$
    B_{ab}=B_{ba},\qquad p^aB_{ab}=0,\qquad \eta^{ab}B_{ab}=1.            \tag{3}
$$
Here the middle identity is the Fourier transform of Force.conserve on vacuum tests, and the last holds because centering changes only momentum zero.

The form $B(p)$ is invariant under the little group of $p$ almost everywhere. To handle the quantifier, for each Lorentz transformation $g$ covariance gives $B(gp)=g\cdot B(p)$ for $\mu$-almost every $p$, with the covariant action on forms. Fubini with Haar measure gives for almost every $p$ a conull set of good $g$. For **each** $h$ fixing such a $p$, choose $g$ for which both $g$ and $gh$ are good, using preservation of null sets by right translation. This proves invariance for all $h$ at that $p$.

For null $p\ne0$ choose a null frame $p,n,e_1,e_2$ with $p\cdot n=1$ and orthonormal spacelike screen. Null rotations fixing $p$ send $n$ to $n+t e_j+t^2p/2$ and $e_j$ to $e_j+t p$. By (3), invariance of $B(n,n)$ forces $B(e_j,e_j)=0$ for both $j$. The metric trace would be zero, a contradiction. This proves the first part of (1).

For timelike $p$, in the rest frame (3) and rotations determine the whole form, and consequently
$$
     B_{ab}=\tfrac13(\eta_{ab}-p_a p_b/s),\qquad
     \boxed{\ \frac{|k|^4}{9s^2}\,d\mu\ \le\ d\nu.\ }                  \tag{4}
$$
No density with respect to four-dimensional Lebesgue measure has been used.

## 3. A finite inverse moment and the time decay

In coordinates $(s,k)$ on the open forward timelike cone, invariance implies
$$
                    d\mu=d\rho(s)\frac{d^3k}{E},\qquad E=\sqrt{s+|k|^2}.
$$
For a direct proof the infinitesimal boost in direction $j$ is $E\partial_{k_j}$ at fixed $s$. Testing invariance against compact smooth functions yields $\partial_{k_j}(E\mu)=0$ for every $j$. Thus for each compactly supported smooth test of $s$ the remaining distribution is a constant multiple of Lebesgue measure in $k$ (convolve with approximate identities). The constants are integration against a positive measure of $s$, obtained using one nonnegative unit-integral test in $k$. This proves the product formula by testing products.

On $0<s\le1,\ 1\le|k|\le2$, inequality (4) gives
$$
 \frac{\operatorname{vol}\{1\le|k|\le2\}}{9\sqrt5}
                   \int_{(0,1]}s^{-2}\,d\rho(s)
       \le \nu\{0<s\le1,\ 1\le |k|\le2\}.
$$
The right side is bounded **uniformly over the character space** by the squared norm of a fixed $T_{00}$ vacuum smearing with Fourier cutoff one on the compact closure. Its norm squared is continuous in the phase by EveryPhase.Completed.depends applied to the corresponding two-point test, and $X$ is compact. The tensor label and adjoint convention are common to all actors.

Now
$$
 \int_{0<E\le1} E^{-6}\,d\mu
 \le4\pi\int_{(0,1]} d\rho(s)\int_0^\infty
                 \frac{r^2\,dr}{(s+r^2)^{7/2}}
 =\frac{8\pi}{15}\int_{(0,1]}s^{-2}\,d\rho(s).
$$
This proves (1). In each fixed phase it gives $\mu\{E\le u\}=o(u^6)$ and $C(t)=o(t^{-6})$, and even
$$
      \int_1^\infty t^5 C(t)\,dt<\infty,\qquad
      C(n)-C(n+1)=o(n^{-7}).
$$
Use dominated convergence against $E^{-6}d\mu$ at low energy, and the finite Laplace value $C(1)$ above energy one. Integration in time gives the factorial moment bound directly. The corresponding big-O estimates and the time integral bound are uniform, since $C_x(1)$ is continuous in the phase by whole-word evaluation and phase centering. No uniform little-o claim is needed.

For the single reflected trace vector at positive time $t_0$, the law is $e^{-2t_0 E}d\mu$ after projecting to energy, by Laplace uniqueness. Centering in any other fixed convention adds at most a stationary term. Thus the continuum positive three-reading defect on this probe is
$$
       o_x\left(\min\{(1-q)^8,(1-q)(1+n)^{-7}\}\right)
$$
as $q\uparrow1$ with arbitrary $n\ge0$. Indeed the defect multiplier is at most $(1-q)^2/4$ on $0<E<-\log q$, and at most $(1-q)E e^{-nE}$ there. For the second estimate use the supremum of $(1+n)^7 E^7 e^{-nE}$ on $0<E\le1$ and integrate $E^{-6}d\mu$ on the shrinking interval. This is stronger than the general [three-reading bound](WILSON_THREE_PHYSICAL_REVIEW.md) for this specific trace.

**Actual ordered Wilson probe.** Take one smooth compact smearing $A$ of the uncentered common trace with support at positive Euclidean time. On each phase, its reflected vector is the integral of translates of the point-letter vectors. Applying the energy projection of a Borel set $B\subset(0,1]$ before taking the norm, each point term has projected norm at most $\sqrt{\mu_x\{E\in B\}}$, since spatial translations are unitary and the damping is at most one. Stationary pieces vanish. Thus the squared projected norm is bounded by the latter measure times the squared $L^1$ norm of the smearing. Average over the phases by [the whole-word identity](WILSON_SHIFT_CELLS.md#5-why-almost-every-cell-carries-a-signal). The ordinary unselected positive-energy measure $\lambda_A$ for this smeared vector therefore has finite inverse sixth moment through energy one. No transfer of the invariant mass tensor to the individual lattice thermal differences is required.

Consequently in the notation of [the ordinary thermal lists](WILSON_THREE_PHYSICAL_REVIEW.md#2-the-thermal-lists-and-physical-interfaces), for $1/2\le q<1$,
$$
   B_{D,P}(q,n)\le C\,\epsilon_A(q)
     \min\{(1-q)^8,(1-q)(1+n)^{-7}\}+o_{\rm ord}(1),\qquad
   \epsilon_A(q)=\int_{0<E<-\log q} E^{-6}\,d\lambda_A \longrightarrow0
$$
as $q\uparrow1$ for the last factor. The additive error is uniform in $q,n$ by precompactness of the positive-part multipliers and ordered weak convergence. Use the same fixed raw representative of the trace in the lattice smearing, with independent smearing variables at the two ends. This controls registered trace readings, without a relative error estimate or a uniform bound on arbitrary cutoff probes.

## 4. A uniform excitation after arbitrary phase reselection

Here is a way to prevent the successful phase in a one-phase test from being trivial. It uses equality of the **all-spectator** null spaces in the upstream certificate. The centered trace label can vary with the phase, but its class modulo the unit cannot.

**One-slot fact.** In any of these phases a point letter at positive time gives a zero chamber vector only if its raw label lies in the phase's all-spectator null space at that grade.

To see this, move the letter later by the heat semigroup and translate it spatially. All those vectors are zero. For any finite spectator configuration, a reflected chamber pairing thus vanishes when the marked time is sufficiently far in the future. Put a reflection plane just above all spectator times, and realize them as the reflected word on the left, using the adjoint involution. The far letter on the right still has a zero vector.

First consider configurations whose first spatial coordinates are all distinct. For fixed spectators and fixed spatial position of the letter the expectation is real analytic in its time on the **whole line**. Indeed interchange the first spatial axis and time by a signed orthogonal coordinate change with the corresponding label action. The phase hierarchy has this symmetry. The moved letter now translates transversely in a fixed free axial slab. Use the bounded spread placement $B$ of this letter in a narrower slab with free collars of width $d>0$ on both sides. By spread concatenation the dependence is a matrix element of
$$
                e^{-dH}U(t)B U(-t)e^{-dH}.
$$
The other groups give fixed outside vectors, with vacuum allowed. The translation rule for $B$ follows by applying Spread.reads and spatial translation to dense future-word vectors. Each padded translation is holomorphic in $|\Im t|<d$ by the physical forward cone transported to this chamber through the onto attachment. Thus vanishing at late times gives vanishing for every time. Approximation by configurations with distinct first spatial coordinates and separated continuity give the same for arbitrary separated configurations. This is exactly Table.criterion in YM/Euclid/Null.lean. The slab and heat arguments use only the fixed phase, with no assumption on higher-point fusion.

Now let $q$ be the uncentered grade-four stress trace class. It cannot be a scalar multiple of the unit in $S.\mathrm{Field}\,4$. Otherwise it would be scalar in the designated phase by Selection.Certificate.retains in YM/Phase/Mixture.lean. Its centered two-point function there would vanish identically, contradicting the positive short-distance coefficient in Tests.shortDistance and Tests.positive. In every phase the phase-centered class $q-\langle q\rangle_x{\bf1}$ is therefore nonzero, by **the same equality of null spaces**. The one-slot fact, trace adjoint, and the reflected Gram identity give $C_x(t)>0$ for every $t>0$. This step does not transfer the designated ultraviolet asymptotic to other phases.

By (1) each phase now has a nonzero measure in the open timelike cone. Choose a smooth Fourier bump compactly supported there and giving positive squared trace norm in that phase by TraceSpectrum.core. The test has zero integral, so the uncentered trace gives precisely the same vector. Its norm squared depends continuously on the phase by Completed.depends. A finite subcover gives finitely many such tests with the maximum squared norm bounded below. Choose a single smooth momentum cutoff compactly supported in the open timelike cone dominating their absolute values. It proves (2), with rescaling to have supremum at most one. Inverse Fourier transformation gives the claimed common Schwartz test. Its support in momentum gives vacuum orthogonality and the stated band for the actual PVM by TraceSpectrum.core.

In particular a solution of the [one-phase test](WILSON_PHASE_TRANSFER.md) on this accepted extraction could use its successful character **also for the excitation**. It need not instead select a second character from a positive averaged heat loss. The threshold of any such gap is bounded above by $R$. The common **trace** conclusion uses the initial non-scalar witness. Section 6 gives a different nontriviality argument for any Final of a simple group.

## 5. Why this does not exclude low invariant masses

One can check compatibility of the infrared constraint with the exact leading short-distance and high-energy two-point normalizations. This comparison concerns positive two-point measures and tensor conservation only.

Let $A>0$ be the designated Euclidean coefficient and let $s=p^2$ as above. Use the scalar measure on the forward timelike cone
$$
    d\mu_{\rm model}
     =\frac{A}{1536\pi}\frac{s^2}{\log^2(e+\sqrt{s})}\,d^4p .
$$
It has positive weight arbitrarily close to $s=0$. Multiplying the measure by the rank-one matrix $B_{ab}B_{cd}$ with $B$ from (4) gives a locally finite positive covariant conserved tensor two-point matrix whose double metric trace is the given measure. The potential denominators at $s=0$ cancel. Its large-momentum rescaling by $\log^2\lambda/\lambda^8$ gives the limiting density $A s^2/(1536\pi)$ on the cone in the convention of YM/TraceExtension/Endpoint.lean, HighEnergy.compact and HighEnergy.schwartz. In fact the scaled factor is $s^2\log^2\lambda/\log^2(e+\lambda\sqrt s)$. For $s\ge1/\lambda$ it is bounded by $4s^2$, while below that it is at most $\lambda^{-2}\log^2\lambda$. Dominated convergence also works against $e^{-E}$ there, and $\int_{\rm cone} e^{-E}s^2\,d^4p=1536\pi$ by radial integration. Hence $t^8\log^2(1/t)C_{\rm model}(t)\to A$.

Even the sixth inverse moment power is sharp at this level. Add $s\,d^4p/\log^2(1/s)$ on $0<s<e^{-1}$ inside the forward cone. After tensor completion as above the worst singularity on a compact nonzero boosted shell is $1/(s\log^2(1/s))$, still integrable. The added term has bounded scalar density and does not affect either leading ultraviolet limit. For any $\epsilon>0$ the inverse energy moment of order $6+\epsilon$ diverges, by restricting $|k|$ between $\sqrt s$ and $2\sqrt s$ and integrating $s^{-1-\epsilon/2}/\log^2(1/s)$ near zero. These examples do not implement the charge commutator on all words, and are not counterexamples to the Wilson theory.

The accepted ultraviolet coefficient fixes a short-distance normalization. A nonzero root of one separated smeared correlation, or the independent block-kernel penalty, does not set a spectral lower threshold. The remaining obstruction is to exclude small **positive** invariant masses for a total family of states. The absence of lightlike spectral weight of the stress trace alone also does not exclude massless states orthogonal to that trace.

## 6. Shorter nontriviality argument for any simple-group Final

There is also a route to a nonvacuum state that uses no trace-test hypothesis at all. It does not identify that state with the stress trace.

First the grade-four comparator has dimension at least two. Indeed in YM/TraceExtension/Pith/Probe.lean, **sails_val** on the comparator gives the two-point function of **stepField** at distance $t>0$ as
$$
                         \frac{3\dim\mathfrak g}{\pi^4 t^8}.
$$
The coefficient is positive by the nonabelian clause of Gauge.Simple, as used there in sail_b. The values at $t=1,2$ differ. A multiple of the grade-four unit has constant two-point function by Maxwell.table_regular in YM/Euclid/Comparator.lean and the quotient evaluation rule. The unit is nonzero by Table.alive. Thus these classes are independent. Climb.Bel in YM/Climb/Cells.lean is Spin.comparator, definitionally Maxwell.freeTable of the register grid by YM/Spin/Sheets.lean.

Now F.phase.transport.comparator gives a complex linear equivalence at this grade by Maxwell.Ranks. It follows that $S.\mathrm{Field}\,4$ contains a $v$ outside the span of **its own** unit. No preservation of units under the chosen equivalence is necessary. For each phase table $T$ the class
$$
      b=v-\mathrm{euclideanVEV}(S,T,v)\, S.\mathrm{unit}\,4
$$
is nonzero and its pinned label is nonzero by Table.pin_inj in YM/Euclid/Union.lean. By TraceExtension.vev_boundary in YM/TraceExtension/WilsonTrace.lean, the vacuum expectation of the field at this label vanishes for every Schwartz test. Use the chosen phase hierarchy, respects, contour and realization as in §1. Faithfulness in the realization (Fields.notLost in YM/Fields/System.lean) supplies a test with nonzero field operator on the common domain. If the entire physical Hilbert space were spanned by the vacuum, every domain vector would be a scalar multiple of that vector and the field operator would be zero by its zero vacuum expectation. This contradiction gives a nonzero vacuum-orthogonal vector by orthogonal subtraction. The inference uses one-dimensionality only inside the contradiction. Faithfulness alone does not claim a nonzero field on the vacuum.

By EveryPhase.all_plant and the forward cone, the vector has positive spectral mass in $0<E<\infty$, hence in a bounded interval $0<\delta'<E\le R'$ by countable exhaustion. Thus a gapped reselected Final from one_phase_gap for a simple group has an excitation in **that same actor** even without supplying the strict unselected heat loss premise of excited_phase. The [packet extraction](external/yang_mills/EnergyWindow.lean) works on that vector. This shorter argument establishes no strict lower edge. The timelike common trace window (2) still uses the original accepted trace test.

