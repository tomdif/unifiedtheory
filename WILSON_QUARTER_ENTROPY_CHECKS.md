# Finite checks on four-cut entropy and earlier clocks

27 December 2026 (New York) · [Script](scripts/wilson_quarter_entropy_checks.py) · [Record](data/wilson_quarter_entropy_checks.json) · [Lean](UnifiedTheory/Audit/WilsonQuarterEntropyChecks.lean) · [Axiom report commands](scripts/CheckWilsonQuarterEntropyChecks.lean)

## Coverage

For 45 positive-entry symmetric transfers in dimensions 2 through 6, the script constructs known integer eigenvectors and checks the full eigensystem by integer multiplication. It uses each matrix in 4-, 6- and 8-cut rings. Among the 135 laws, 24 use a transfer with a null space and 123 have nonuniform one-cut marginals.

The script uses rational arithmetic for the actual law and for the moments at integer orders. If $Q$ is the integer single-step matrix, $C=Q^{r-1}$, $z=\operatorname{Tr} Q^r$, $m=r/2$, then the likelihood moment of order $b$ with the paired reference is
$$
        z^{m(b-1)-b}\operatorname{Tr}[(T B)^m],\qquad
        T_{ij}=Q_{ij}^b,\quad B_{ij}=Q_{ij}/C_{ij}^{b-1}.
$$
The entrywise expressions follow from distributing the $b$ factors of each edge and dividing on the matched edges by the $b-1$ factors of the pair law. On a smaller set the script checks these matrix formulas by enumerating 3,560 individual circle cells. The order-zero and order-one totals are both one.

* [Entropy](WILSON_QUARTER_ENTROPY.md). The opposite information lies between the log trace and thermal entropy. The paired upper bound and the fully independent version are checked separately.
* [Log tails](WILSON_THERMAL_LOG_TAILS.md). Of 540 spectral splits at powers of ten, 117 have a nonempty tail. On those splits the script verifies the clipped Schatten bound and the resulting edge tail comparison. It also checks the first raw moment of the edge ratio. The history iteration is not tested by these finite matrices.
* [Earlier clocks](WILSON_QUARTER_RENYI.md). There are 405 comparisons at orders 2, 3 and 4. The half-clock inequalities at four and six cuts also pass as exact rational comparisons without logarithms.
* [Second-moment criterion](WILSON_QUARTER_CLOCK.md). The starting slack $G(7.2)-\log(1.023)/2$ is above $.00017805$. The positive terms in the drift bracket at $7.2$ sum to less than $7.171932$. The amplification bounds and the six-cut purity threshold are checked separately.

The numerical comparisons use 192- and 288-bit Arb arithmetic, including a consistency check on the displayed floors multiplied by $10^{12}$. Run from the project root:

~~~sh
python3 -B scripts/wilson_quarter_entropy_checks.py
~~~

The 15 Lean declarations include application of the three-lines theorem, the nonpositive right derivative at boundary contact, the two entropy implications given the trace inputs, and scalar steps of the tail and clock arguments. The kernels, boundary norms, derivative formulas, rectangular extraction and Wilson estimates remain analytic. These controls do not verify a small likelihood moment in the theory of interest.
