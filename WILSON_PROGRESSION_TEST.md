# A test on progressions of neutral labels

28 December 2026 · Conditional reduction · [Transport to the reference cube](WILSON_CUBIC_LABEL_COST.md) · [Observations](WILSON_TIMED_VISIBILITY.md) · [Sufficient conditions for recovery](WILSON_OBSERVATION_RECOVERY.md)

## 1. One cube, one necessary consequence of failure

Use (4) of the first link and its hypotheses. Include the short-clock assumption for the observation claims. Fix $d\ge8$, set $\delta=Q^{-d}$ and let $B,a,A$ be precisely as in [the two-length comparison](WILSON_TWO_LENGTH_FOLD.md#1-sufficient-conditions). Consider its three gap tests with one change. At $B$ require only the **neutral zero-momentum** gap $G_0(B)\ge200\delta$. Keep the tests at $2a,2A$ and the invariant grid unchanged. This list contains no moving level. Its lengths are polynomial in $Q$ for fixed $d$.

If the omitted line estimate fails at arbitrarily large $Q$, (6) of the first link supplies a progression
$$
       2j\mathbf p\qquad(1\le j\le J_*=\lfloor Q^{d/8}\rfloor)
$$
of neutral levels on the **unit** spatial cube, all through energy $C_*(Q/\ell)^8$, with $\ell=1+\log Q$. The only nonzero component of $\mathbf p$ lies along the tested short axis $x$. At least one label in the progression has magnitude at least $J_*$. This condition by itself can be used with an estimate on the translation spectrum.

There is also an implication for observables that does not require an upper bound on the full list of momenta. Fix $a_0\ge 8$ with $5a_0<d/8$. For every $j\ge J_*/2$ in the list, take **any** unit vector through energy $Q^{a_0}$ in its label and any through the same energy with zero $x$ index. We may allow the first vector to range over their joint span. Then, for large $Q$,
$$
 \max_{\substack{9\le m\le Q^{a_0}\\m\ {\rm odd}}}
   \limsup_n\ \sup_{f,g}\ V_m(f,g)
       \le \exp[-c_1 Q^{d/8-a_0}] .                               \tag{1}
$$
Here $V_m$ is the total variation norm (3) of the second link with the indicated vectors. At finite mesh use the stabilized labels and the energy cut on that mesh, taking supremum zero on an empty class. We can restrict to neutral vectors. For large $Q$ the candidate levels are strictly under the cut even when $a_0=8$. Equation (1) follows directly from the block version of (1) of the second link with $R=J_*$ and $L=Q^{a_0}$, since $Q^{4a_0}=o(J_*/Q^{a_0})$. The constant is independent of the progression. First take mesh limits for each fixed finite list.

Thus one sufficient additional input is the following **open** estimate. For some fixed $a_0\ge8$, take any fixed $d>40a_0$. For every such progression through $C_*(Q/\ell)^8$ on every relevant further extraction and all large $Q$, at least one of these observation norms in the upper half is at least $\exp(-Q^{a_0})$ in upper mesh limit. It is enough to test this for all fixed $C_*$, or the constant supplied by the first link. The comparison vectors may be chosen freely at zero $x$ index. This input contradicts (1), giving back the line estimate. Therefore the rest of the two-length proof gives a positive physical neutral gap on all sufficiently large even spatial cubes of sufficiently fine meshes. Its [local consequence](WILSON_NEUTRAL_TUBES.md#5-neutral-trace-large-cubes-and-local-observables) has the same additional compatibility and field requirements as before.

For example, it suffices that every sufficiently large energy cutoff $L$ and every neutral label through $L$ in the reference cube admit a pair as in (4) of the second link between that label and zero $x$ index, with $m,D_0$ and both energies at most $(1+L)^b$ for **some** fixed $b\ge1$. This would also give a polynomial bound on each such index. There is no requirement that a chosen vector have a large vacuum matrix element or be a particular eigenvector in a degenerate eigenspace.

## 2. Intermediate lengths

Alternatively use the tests of [the two-clock proof](WILSON_EXCHANGE_CLOCKS.md#1-a-shorter-test-with-one-strongly-tested-symmetry-class), with the sole change
$$
 J=\min\{j:n_j\ge Q^\gamma\},\quad B=2^{n_J},
                       \qquad 0<\gamma<4 .
$$
Keep $S_0$, the recurrence for $n_j$, the formula for $T$ and all the indicated tests. The largest aspect has logarithm $O(Q^\gamma)$. A sufficient additional input, with $M_0(L)$ the maximum absolute component of a **neutral** momentum through energy $L$ on the unit cube, is
$$
              \log(2+M_0(L))=o\big(L^{\gamma/8}
                                      (\log(2+L))^\gamma\big).       \tag{2}
$$
Indeed, if (4) of the two-clock proof failed, the zero-momentum test at $B$ excludes a zero label at cost $2^{26}P/B$. The variable-length case of (6) of the first link gives $M_0(C_*(Q/\ell)^8)\ge\lfloor B^{1/10}\rfloor$, contradicting (2). The rest of that proof from its §3 on uses $B/S_0\to\infty$, $P(1+\log(BQ))=o(QB)$ and the prescribed gaps. All hold here. If different further extractions are necessary, (2) must hold uniformly along them, or one can use the finite contradiction on each required list separately.

For $\gamma=1$, this needs only $o(L^{1/8}\log L)$ on the reference list. The same conclusion follows from the corresponding observation test on any one upper-half label of each forced progression, allowing either spatial coordinate with nonzero component. For instance one may allow $m$, the two energies and $D_0$ all up to $\exp(\epsilon Q^\gamma)$ for $0<5\epsilon<(\log2)/10$ in (4) of the second link. This would still contradict (6) of the first link. The second formulation can be used without estimating $M_0$ on labels outside these progressions.

The available [smoothness estimate](WILSON_SMOOTH_SHIFTS.md) with power $3/4$ does not imply (2) for this range. The large choice of $d$ in §1 is useful for the logical implication, and entails very poor quantitative sizes. Neither the observations nor the remaining zero-momentum tests have been bounded below along an actual refining Wilson sequence here.

