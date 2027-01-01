# A zero-momentum test at one aspect for shifted seams

28 December 2026 · Conditional proof for review · [Squared trace argument](WILSON_SCREW_SQUARES.md) · [Transport](WILSON_SCREW_TRANSPORT.md) · [Fixed rational shifts](WILSON_SCREW_LABELS.md)

## 1. Sufficient spectral input

Retain the ordinary hypotheses and the first line of (2) in [the squared trace criterion](WILSON_SCREW_SQUARES.md#1-a-scalar-test-with-no-spread-assumption). At the single aspect $s_+=3B/4$ take a **dense subset** of rational displacements $\theta$ in the transverse torus. For every such displacement require
$$
                \eta_2^\theta(s_+)\le -Q .                         \tag{1}
$$
Here $\eta_2^\theta$ is the upper mesh limit of the second **absolute** exponent per clock in the neutral, zero-momentum sector on the screw torus. The subtractions are the same ordinary bulk and planar terms as in that criterion, and spatial translation invariance means invariance under all unit translations of this quotient. Only one state is allowed above the cutoff. A gap of $2Q$ in that sector from the screw Perron state suffices by the ordinary upper bound $h(s_+)=o(Q)$. The mesh limit is taken separately at each fixed rational displacement. There is no uniform-in-denominator convergence requirement.

Then the second line of (2) there follows, giving the neutral gap conclusion. This supplies a criterion using energy inputs only at zero momentum and aspects $O(Q^3)$, with a countable extra set of shifts. There is no proof of the required spectral input for Wilson here. By contrast the [ordinary exchange argument](WILSON_EXCHANGE_CLOCKS.md) uses no shifted inputs and much longer aspects.

## 2. Proof

By [screw transport](WILSON_SCREW_TRANSPORT.md), (1) implies $\eta_2^\theta(s)\le-Q/6$ at $s_-,s_0,s_+$, using $a=s_*$ in that comparison. Indeed $d\ge1/5$ and $h(s_*)=o(Q)$. By [the integer lift](WILSON_SCREW_LABELS.md), at each of these fixed rational geometries every self-inverse nontrivial translation character leaves any bounded range of absolute exponents. Consequently, in the inversion trace only the vacuum can exceed $-Q/7$ eventually on each such mesh sequence. This statement allows the vacuum itself to be below the cutoff. Use absolute upper bounds and do not divide by the vacuum term.

Write $\lambda_\theta$ for the absolute log exponent of this Perron state on the current mesh, and use $\theta=2a$. At $t=B,2B$, in the original time reading
$$
        |L(t,s;a)-e^{t\lambda_\theta}|
        \le e^{-tQ/14} Z_\theta(t/2,s)
        \le e^{-tQ/14} \exp(D(s,t/2)+o(1)).
$$
Take compatible even clocks, with the $o(1)$ for the fixed ratios along refinement. The inequality uses the earlier ordinary power on the skew quotient, bounded by removing the translation in the exchanged reading. The absolute values of $L(B,s;a)$ and $e^{B\lambda_\theta}$ are at most $\exp(D(s,B)+o(1))$ by the same reasoning. Since both log bounds are $o(QB)$ as $Q$ grows, we get, uniformly in the **resulting upper limits** for sufficiently large $Q$,
$$
         \limsup_{\rm mesh}|L(B,s;a)^2-L(2B,s;a)|
                               \le e^{-QB/20}.                     \tag{2}
$$
The Perron term cancels exactly. This step uses the inversion at the two clocks on the very same skew spatial torus.

For clarity, lift the dense set by taking **all** rational choices of $a$ with $2a=\theta$. Their union is dense since doubling on the torus is open. On any common further extraction the two functions $L$ converge on their grids to continuous functions of $a$, uniformly on the grids by [the ordinary folded estimate (5)](WILSON_SCREW_SQUARES.md#2-a-sum-of-squares-with-nonnegative-summands). This continuity uses the ordinary rectangles of lengths $2B,4B$, even for the shifted traces. All the fixed rational shifts are represented exactly eventually. Thus (2) holds everywhere for the limiting functions by density. Integrating and using $v=o(QB)$ gives
$$
       \limsup_{\rm mesh}\mathcal D_v W
           \le(e^v+2+e^{-v})e^{-QB/20}\le e^{-QB/64}.
$$
The assertion holds on all further extractions, proving the claim.

## 3. A finite obstruction on any failed extraction

If the non-spectral inputs and the ordinary energy assumptions hold but the required scalar test fails, some fixed rational $a$ and one of the three lengths have a limiting defect larger than $e^{-QB/20}$ in absolute value. Indeed otherwise use the same continuity argument. On that subsequence the neutral zero-momentum spectrum at the corresponding $s_+$ must have at least two exponents above $-Q$ in upper limit by §2 and transport. By continuity of the **defect**, one can choose the rational shift from an open set. This does not assert continuity of the individual skew energies in the displacement. The open set may depend on the failed extraction and there is no bound here on its diameter.

