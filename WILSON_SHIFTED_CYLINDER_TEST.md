# Scalar tests for the ordinary and selected spatial cuts

29 December 2026 · Conditional deduction · [Selected screw theorem](WILSON_SELECTED_SCREW.md) · [Periodic rows](WILSON_PERIODIC_ROW_FREQUENCIES.md) · [Finite paths](WILSON_CYLINDER_RANKS.md)

Use the hypotheses, lengths and common meshes of the selected screw theorem. Write $D$ for ticks per chosen width (not the log partition here), $b$ for the actual Wilson plaquette coefficient on that mesh. All scalar operators below use the original four-dimensional Wilson law, unit round speeds and no blocking. For a spatial section and a spatial symmetry sector $\mathcal S$ of that theorem define
$$
  C_{\mathcal S}(u)=\liminf_{m\to\infty}
   \#\{\text{positive scalar eigenvalues below }
                3b(\cosh(u/D)-1)\text{ on the }m\text{-tick time circle}\}.
$$
Use the spatial restrictions $\mathcal S$, gauge invariance, time translations, time reflection and time-center invariance. The spatial screw, if present, stays **fixed** while increasing the time period. The liminf at fixed cutoff can be replaced by a liminf on any unbounded subsequence.

It suffices to have all of the following for sufficiently fine meshes, in addition to the ordinary compactness, translation, pressure and parameter assumptions of the [selected criterion](WILSON_SELECTED_SCREW.md#1-one-choice-with-room-for-additional-levels).

* On the ordinary cut of length $B$ require $C_0(100\delta)=0$ for neutral zero spatial momentum. On the ordinary invariant grid require $C_I(Q)=0$, including spatial site reflections and transverse exchange.
* Choose a shift $a$ according to (2) of that criterion. On the doubled cut of length $2nT$ with displacement $2a$ require
$$
                 C_{\rm inv}(2k^3 Q)\le k-1.
$$
Here the spatial restrictions are neutrality, zero momentum and even parity under simultaneous inversion. In particular the scalar test for this cut is at zero momentum in **all four** directions.

Indeed (1) of [the periodic comparison](WILSON_PERIODIC_ROW_FREQUENCIES.md#1-time-frequency-zero-is-enough-for-the-count) gives the two required ordinary gaps and availability of a shift. On the selected doubled cut the top absolute exponent after ordinary subtractions is $o(Q)$ **from above**, uniformly in the shift. At the clock equal to the doubled period, interchange the two long directions and drop the translation in the closing of the ordinary transfer. Divide the resulting square log bound by that clock. Thus each level with absolute exponent greater than $-k^3 Q$ is within $2k^3 Q$ of the top for sufficiently large parameters and fine meshes. The same periodic comparison leaves at most $k-1$ such excited levels in the indicated sector, proving (3) of the selected criterion.

There is also a finite path version. Replace each scalar count by the corresponding positive count in the [stationary path law](WILSON_CYLINDER_RANKS.md#1-a-finite-comparison-with-multiplicity) with $N\ge2$ cuts, time reversal and the specified spatial symmetries. Replace the threshold for $u$ by
$$
          3b\left(\cosh(u/D)-1+\frac{\sinh(u/D)}{N-1}\right).
$$
Take e.g. $N=1+\lceil D/u\rceil$. The order for fixed $u$ as $D$ increases is $b u^2/D^2$. This option uses exact stationary boundary weights.

Both options leave substantive lower bounds on scalar eigenvalues open. For the periodic test the auxiliary time intervals need not stay bounded in physical units. For the path test the true boundary law is a constraint. The resulting neutral conclusion would still need the continuum construction and local limit arguments.

