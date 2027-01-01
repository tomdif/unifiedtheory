# Signed electric-sector checks

27 December 2026 (New York) · [Reproduction script](scripts/wilson_quotient_checks.py) · [Counts](data/wilson_quotient_checks.json) · [Lean statements](UnifiedTheory/Audit/WilsonQuotientChecks.lean) · [Axiom checks](scripts/CheckWilsonQuotientChecks.lean)

The finite tests concern [projection and signed kernels](WILSON_QUOTIENT_LAG.md), [a small exponential tilt](WILSON_ONE_NEUTRAL_LAG.md) and [a simulation with independent random seeds](WILSON_NEUTRAL_AGREEMENT.md). They do not measure the missing Wilson covariance bound.

Use nine strictly positive transfer kernels on $X\times(\mathbb Z/2)^3$ with $|X|=2,3,4$. Build each from eight positive definite integer blocks $B_g$ by summing against the characters of the difference of group coordinates. With counting measure the Fourier blocks are $8 B_g$. In the first family the charged blocks almost copy the neutral one up to conjugation by diagonal signs. Other cases use an exactly diagonal charged block and random Gram matrices plus identity. At three sites a special block is
$$
          \begin{pmatrix}8&-1&2\\-1&8&2\\2&2&20\end{pmatrix}.
$$
Its leading minors are positive, and the $(1,2)$ entries of its second and fourth powers have opposite signs. The script checks positivity of the full kernel entries and the normalization at period 16 by also powering the full matrix.

At lags 2 and 4 enumerate the 6,576 symmetric pair signs across these examples and verify the covariance comparison with the neutral sector. Test the likelihood fluctuation bound with $I$ and with the appropriate part of the split $T^-=(I+c B_g^2)^{-1}$, $T^+=I-T^-$. The three values of $c$ are $10^{-5},1/10,3$. The 864 tests use exact rational matrix entries and the enumerated supremum. The 2,088 cross products include 144 vanishing short entries and 24 changes of sign. No division by a charged entry is used. The scalar checks include 400 rational choices $z=1/(2600j)$ in the agreement bound and 192- and 288-bit Arb checks of the exponential estimates.

~~~sh
python3 -B scripts/wilson_quotient_checks.py
~~~

Lean 4.28.0 checked 16 finite and scalar statements with dependencies contained in `[propext, Classical.choice, Quot.sound]`. These include the cross product, absolute-value and summation constants, finite score centering, tilt and iteration costs, a quaternion identity, sign and rounding implications and two disagreement inequalities. For direct tests of the frames see [the loop calculation](WILSON_LOOP_FRAME_CHECKS.md). The Lean file does not formalize the spectral extraction, infinite sums, analytic interpolation or field reconstruction.
