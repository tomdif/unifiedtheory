# From a sparse Wilson trace bound to clustering and the selected mass

31 December 2026 (New York) · Conditional proof for review · [Two times](WILSON_JOINT_SHIFT_MOMENTS.md) · [Four copies](WILSON_THERMAL_COLUMNS.md) · [Selection and boundary](WILSON_SELECTED_HOLE.md) · [Swarm status](WILSON_SWARM_STATUS.md) · [Checks](scripts/check_wilson_continuum_audit.py) · [Record](data/wilson_continuum_audit.json) · [Lean](UnifiedTheory/Audit/WilsonContinuumAudit.lean)

## 1. One sequence can suffice, with a moving test size

Use the original periodic $SU(2)$ Wilson four-cubes on the retained extraction, first taking the mesh limit at fixed physical period $P$ and then $P\to\infty$. Write $D$ for ticks per physical unit, $L=PD$ and $Z(t,c)$ for the partition function of time length $t$ and spatial triple $c$. In **every comparison** use the actual bare coefficient of that reference cube at $(P,D)$. All electric sectors are included. As in the [joint moment calculation](WILSON_JOINT_SHIFT_MOMENTS.md#1-four-finite-implications), $U_N(c)=\operatorname{Tr}Q_c^N-1$ with $Q_c$ the transfer on the spatial triple $c$ divided by its Perron root. Define
$$
   \delta_{P,D}=1-\frac{Z(2L,(L,L,L))}{Z(L,(L,L,L))^2},
   \qquad
   \Psi=\limsup_P\limsup_D\frac{-\log\delta_{P,D}}{P}.              \tag{1}
$$
Use $-\log0=+\infty$. The denominator uses the original measurement lattice. The longer lattice only measures purity. No observables or source fields are transported to the longer lattice.

For a second test let $\Lambda_{P,D}$ be the maximum of zero and all values $gD/N$ with

* even $8192\le N\le L/4$,
* $U_N((2N,2N,2N))\le u$ at the reference coefficient,
* $(u,g)$ one of the certified [joint moment rows](WILSON_JOINT_SHIFT_MOMENTS.md#1-four-finite-implications).

Write $\Gamma=\limsup_P\limsup_D\Lambda_{P,D}$. Both the row and the auxiliary $N$ can change with the cutoff and the period.

**Claim.** Under §2 and the finite comparisons used in the rows,
$$
                    m_{\rm selected}\ \ge\ \Psi\ \ge\ \Gamma .      \tag{2}
$$
The first inequality holds independently of the rows. If $\Psi>0$, the unselected reflected correlations of strict primary words cluster exponentially and all phases agree on separated words. In particular one may use successful meshes arbitrarily far along the retained mesh sequence at each of arbitrarily large retained periods. The physical side $N/D$ need only stay bounded above on these witnesses. For example, arbitrarily late witnesses with $N\le RD$ and $u=.10330$ give $.02726/R$, and $u=.097382$ gives $.41542/R$ with the same quantifiers.

The proof uses a fourth moment on a single placement, plus second moments in both directions. This permits a direct route on unbounded fine fields without the M20 approximation by bounded sampled fields, a common limiting procedure for all the walks, momentum tightness, or convergence of the lattice pairings at reflected spatial ties. The claim still requires control on **sizes** at those ties.

**Additional rows.** The [coupled corner proof](WILSON_COUPLED_CORNERS.md#7-what-this-gives-on-one-physical-extraction) gives eight more admissible rows, with the original extraction and inputs of §2. Its long-clock bound replaces (1) of the joint moment calculation when using these rows.

## 2. Inputs on one extraction

Use the usual Wilson transfer and its cut, adjoint and translation rules. The finite matrix estimates in §3 allow insertion norms that grow arbitrarily with the cutoff. The following additional inputs specify the continuum assertion.

1. Use true primary words $A$ with strictly ordered positive times and distinct projections within each coordinate, with fixed positive time margins. Take lattice approximants with a bounded physical slab width and free ticks at either end. Require ordered point limits for the words and for their reflected pairings translated by a fixed nonnegative integer time and a generic spatial displacement. Here generic means that the projections of the combined positions are all distinct. A sequence of such displacements tending to zero suffices for each word and delay. Use the same approximants in these tests, rounding the extra translation in fine ticks. The limiting unselected hierarchy $S$ is continuous on separated configurations. These assumptions are covered by the [generic compact convergence used for the thermal test](WILSON_THERMAL_HOLE.md#3-direct-convergence-of-a-joint-spectral-test). No uniform convergence as the spatial displacement tends to zero is required.
2. For each fixed input word assume the two quantities $C_+,C_-$ of (4) below and the four-copy value $M$ of (5) have finite ordered upper bounds. They concern only separated positions, with spatial ties permitted. It suffices to choose a single free spacing $u=D$ in (5) at all large periods. These are special cases of the [separated-copy bounds](WILSON_THERMAL_HOLE.md#2-a-uniform-column-estimate-from-time-repetitions), using the input on replicated cells and the slide and chessboard comparisons there. The second moment in the reverse direction uses the reversed conjugate word. This is a substantive hypothesis. Section 5 shows why generic transfer positivity alone cannot replace it.
3. Use the [phase resolution and continuation data](WILSON_SELECTED_HOLE.md#2-from-the-mixture-to-every-character) of this very hierarchy. In particular $S$ averages the separated values of translation-invariant, reflection-positive phases $S_\xi$, with continuous evaluations and a full-support measure. For the selected phase use the OS time semigroup, the ordered holomorphic contour with joint tempered boundary, the Wightman realization on the dense cyclic span, positive energy, Lorentz covariance and uniqueness of the invariant vacuum as in that proof. For the pointwise clustering estimate (8) on internally generic words one needs only items 1 and 2.

Here ordered limits can mean vanishing iterated upper limit of the absolute error from the final value. All $\limsup$ tests refer to the **retained** sequences giving those estimates. Success at arbitrarily fine mesh indices elsewhere does not force the same limiting hierarchy. Likewise success on a simultaneous diagonal $P,D\to\infty$ alone needs point limits and bounds on that diagonal.

## 3. A finite bound at every delay from one four-copy placement

Suppress $P,D$. Write $Q$ for the spatial transfer divided by its Perron root and $1=\lambda_0>\lambda_1\ge\cdots>0$ for its positive spectrum with multiplicity. Let $z=\operatorname{Tr}Q^L$, $p_i=\lambda_i^L/z$, $\varepsilon=1-p_0$. Scalar normalizations per time step cancel from (1). Thus
$$
 \varepsilon\le\delta=1-\sum_i p_i^2\le2\varepsilon,\qquad
             \lambda_1^L\le z-1=\varepsilon/(1-\varepsilon).        \tag{3}
$$
Indeed $p_0^2\le\sum p_i^2\le p_0$. Use $\lambda_1=0$ if there are no positive excited eigenvalues.

Use a slab of width $w$ ticks containing the word, with $4w<L$, and let $F$ denote its insertion operator in the same units as $Q^w$. The padding removes null-space issues. Write $d=L-2w$, and put
$$
  C_+=z^{-1}\operatorname{Tr}(Q^d F^*F),\qquad
  C_-=z^{-1}\operatorname{Tr}(Q^d FF^*),\qquad
  a=z^{-1}\operatorname{Tr}(Q^{L-w}F).                             \tag{4}
$$
For one $0\le u\le L-4w$ take $B=F^*F$ and
$$
             M=z^{-1}\operatorname{Tr}(B Q^u B Q^{L-4w-u}).         \tag{5}
$$
In a joint transfer and spatial translation eigenbasis let $Y_t$ be the contribution of the excited initial columns at delay $t$ ticks,
$$
       Y_t=z^{-1}\sum_{j>0,i}|F_{ij}|^2\lambda_i^t\lambda_j^{d-t}.
$$
The [thermal column comparison](WILSON_THERMAL_COLUMNS.md#2-which-states-can-contribute) gives $Y_0^2\le\varepsilon M$. In detail, $Y_0=\sum_{j>0}p_j\lambda_j^{-2w}B_{jj}$. The thermal second moment of $\lambda_j^{-2w}B_{jj}$ is the diagonal part of (5), whose terms are nonnegative. Apply Cauchy–Schwarz.

For **every** $0\le t\le d/2$, including delays with physical length increasing with the box,
$$
   Y_t^2\le Y_0(Y_0+C_-),\qquad
   Y_t\le Y_0^{1-t/d} C_-^{t/d}\quad (t>0).                         \tag{6}
$$
For the first bound, the squared weight obeys
$$
 (\lambda_i^t\lambda_j^{d-t})^2
    =\lambda_j^d\,\lambda_i^{2t}\lambda_j^{d-2t}
    \le\lambda_j^d(\lambda_i^d+\lambda_j^d).
$$
Consider separately $\lambda_i\ge\lambda_j$ and its complement. Apply Cauchy–Schwarz to the weighted sum with weights $|F_{ij}|^2/z$ on $j>0$. For the second bound use Hölder between times zero and $d$, and $Y_d\le C_-$. The first formula is enough for convergence, while the second preserves more of the finite-volume suppression. Neither needs another fourth moment at the later delay.

For any spatial grid displacement $x$ let $V_x$ be the translation and write
$$
  C(x,t)=z^{-1}\operatorname{Tr}(Q^{d-t}F^* Q^t V_x F V_x^{-1}).
$$
The following estimate is uniform in $x$,
$$
 \boxed{\displaystyle
    |C(x,t)-|a|^2|
      \le \lambda_1^t C_+ + Y_t+\varepsilon C_+
                          +2\sqrt{\varepsilon C_+Y_0}.}             \tag{7}
$$
Use $0^0=1$ at delay zero. The translation phases have modulus one. Excited columns cost at most $Y_t$ even when their signed energy differences are negative. The Perron column off the diagonal costs at most $\lambda_1^t C_+$. The remaining value is $X=p_0|F_{00}|^2\le C_+$. Cauchy–Schwarz on the diagonal terms gives $|a|^2\le C_+$ and $|a-p_0F_{00}|^2\le\varepsilon Y_0$. Hence $|X-|a|^2|\le\varepsilon X+2\sqrt{\varepsilon C_+Y_0}$, as required. The argument also covers countably many positive eigenvalues by truncation of the nonnegative sums.

## 4. From the two upper limits to every strict word

First suppose $0<r<\Gamma$. At arbitrarily large retained $P$ there are arbitrarily fine retained meshes with a successful row and $gD/N>r$. Then $L/N>rP/g$. For all such sufficiently large periods the [long-clock bound (1)](WILSON_JOINT_SHIFT_MOMENTS.md#1-four-finite-implications) holds at $t=L$ on spatial sides $L$. In particular $L\ge2^{16}\cdot4N$ eventually, uniformly over the finite row list. Hence
$$
                 \delta\le2(z-1)\le 2e^{-gL/N}\le2e^{-rP}.
$$
Taking the two upper limits in (1) proves $\Psi\ge\Gamma$. This step uses the numerical propagation only at the full reference clock.

Now take any $0<r<\Psi$. At arbitrarily large retained $P$ and arbitrarily fine retained meshes there, $\delta\le e^{-rP}$. Consequently (3) gives $\varepsilon\le e^{-rP}$ and $\lambda_1^L\le2e^{-rP}$. On a fixed word $A$ choose $K_A<\infty$ larger than its eventual $C_+$ bound. For fixed integer delay $n\ge1$, $t=nD$ satisfies $t\le d/2$ eventually. The first term of (7) is at most $K_A 2^{n/P} e^{-rn}$, and all other terms tend to zero by (5)–(6) and §2. For each fixed generic displacement $x$ one may impose the point-limit errors and copy bounds while choosing these meshes, since at each such $P$ the successful meshes occur arbitrarily late. Passing to the common point limits yields
$$
       |S((\Theta A)\tau_{(x,n)}A)-|S(A)|^2|\le K_A e^{-rn}.
$$
The constant is independent of $x,n$. Take generic displacements tending to zero **after** the two limits, using continuity at the separated continuum positions. Thus
$$
            |S((\Theta A)\tau_n A)-|S(A)|^2|\le K_Ae^{-rn}.          \tag{8}
$$
The same proof only needs $\varepsilon M\to0$ on the successful meshes for the word in question, with $C_\pm$ bounded there. For example, growth of $M$ at any strictly smaller exponential rate than $r$ is allowed.

For a phase $\xi$, reflection positivity applied to the translate of $A$ by $n/2$ and the empty word gives $S_\xi((\Theta A)\tau_n A)\ge|S_\xi(A)|^2$. By the barycenter identity,
$$
 \int |S_\xi(A)-S(A)|^2\,d\pi(\xi)
             \le S((\Theta A)\tau_n A)-|S(A)|^2 .
$$
Send $n$ to infinity. Continuity in $\xi$ and full support give $S_\xi(A)=S(A)$ at every character, including a character of zero individual measure. Any separated word can first be translated into positive time and approximated by words with distinct projections in every coordinate. Separated continuity and the permutation rule therefore give equality on **all separated word values**. This conclusion concerns those evaluations, without identifying the underlying character labels.

In the selected OS space the left side of (8) is now the Laplace moment of the centered vector $A-S(A)\mathbf1$. It is nonnegative. For $0\le h<r$, the spectral mass on $[0,h]$ is bounded by $K_A e^{-(r-h)n}$ and hence vanishes. This conclusion passes to arbitrary strict placements by continuity of the separated Gram kernel and boundedness of the spectral projection. No uniform $K_A$ across approximating words is necessary. The bound on the whole centered strict span is thus $\|e^{-tH_{\rm OS}}\|\le e^{-rt}$ there, by the spectral theorem. Let $r\uparrow\Psi$. The same statement holds in the unselected strict space because its Gram kernels agree. This explains the clustering statement, including cross pairings by Cauchy–Schwarz.

For the physical spectrum use the [selected contour and joint boundary argument](WILSON_SELECTED_HOLE.md#3-identifying-the-real-time-spectral-test). In brief, a filter with positive-sign Fourier transform compactly supported in $(0,r)$ kills every OS pairing across an internal positive time gap. The contour realizes these pairings on the imaginary section. Continuation in the gap and the damped Fourier representation in the cited argument pass the filter identity to the joint Wightman boundary. On the dense cyclic span this kills the corresponding physical spectral projection. The forward spectrum, covariance under boosts and uniqueness of the translation-invariant vacuum then give the selected mass floor $r$. This invokes the stated continuation data and does not identify two Hilbert space completions by assumption. Taking the supremum over $r$ proves (2), including the vacuous lower bound zero.

### An obstruction at shrinking physical sizes

Suppose one fixed strict primary word has centered reflected continuum values $c_0,c_1$ at delays zero and one, with $0<c_1\le c_0<\infty$. Then
$$
               \Gamma\le\Psi\le \log(c_0/c_1).                     \tag{9}
$$
For $\Psi>0$ this follows from the centered OS norm bound at time one, also ruling out $\Psi=+\infty$. For $\Psi=0$ it is immediate. In particular for every $\eta>0$, eventually in $P$ and then in $D$, **every** successful row must satisfy
$$
                N/D\ \ge\ g/(\log(c_0/c_1)+\eta).
$$
Thus a nonzero centered strict signal rules out cofinally successful tests at vanishing physical sizes. Neither $c_0$ nor $c_1$ requires a lattice limit at an exactly reflected diagonal if the separated continuum values are known.

## 5. A check on the copy hypothesis

A three-state positive contraction illustrates the risk of dropping the moment assumption. It is a transfer example, outside the Wilson construction. Take $Q=\operatorname{diag}(1,\rho,\rho\xi)$ with $0<\rho<\xi<1$ and ticks in physical units. For a fixed width $w$, put $F_{21}=\rho^w/\sqrt{p_1}$ and all other entries zero, indexing from zero. Then
$$
  C_+=1,\quad C_-=\xi^{L-2w},\quad a=0,\quad C(0,t)=\xi^t,
  \qquad M=1/p_1,\quad \varepsilon M=1+\xi^L.
$$
Thus the absolute energy gap is $-\log\rho$, and the defect decays at that rate, but the signed transition contributes the smaller energy $-\log\xi$. Both second moments are bounded. The fourth moment detects exactly the offending growth. This explains the role of (5).

## 6. Verification and outstanding work

~~~sh
python3 -B -W error scripts/check_wilson_continuum_audit.py | diff -u data/wilson_continuum_audit.json -
python3 -B -W error scripts/check_wilson_continuum_audit.py --lean
~~~

The exact rational tests check 96 four-copy comparisons, 312 delayed column bounds, 1,456 translated pairings and 128 rare-transition delays. The Lean module checks ten finite inequalities. The transfer argument, generic point passage and phase comparison above are mathematical proofs for review. The [joint moment rows](WILSON_JOINT_SHIFT_MOMENTS.md) and [reconstruction data](WILSON_SELECTED_HOLE.md) are separate inputs. In particular the argument neither verifies the upstream continuum construction nor proves $\Psi>0$ on the Wilson trajectory. A genuine positive value at the retained coefficients is the remaining dynamical input for (2).
