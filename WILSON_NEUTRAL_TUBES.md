# A square tube test requiring only the electric-neutral gap

24 December 2026 AST · Conditional proof for review · [Finite spectrum comparison](WILSON_FINITE_AREA.md) · [Root potential](WILSON_ROOT_POTENTIAL.md) · [Neutral amplification](../yang_mills_mass_gap/circle/plaquette_gap_20261211/physical/neutral/rigidity.md)

## 1. The test

Use the isotropic four-dimensional $SU(2)$ Wilson extraction of [the earlier tube criterion](WILSON_TUBE_HALF.md) and the ordinary center projections. Extract the neutral traces simultaneously as described below. Let $\gamma^0(X)$ be the first gap **within the sector invariant under all three spatial center flips**. A repeated largest neutral eigenvalue counts as zero gap. No lower bound is imposed on the seven charged sectors. All neutral momenta, spins and reflection parities are included.

There is a finite $K$ depending on the reference pressure bound such that at **one sufficiently large physical width** $r$ the following suffices for a uniform positive neutral gap on large spatial cubes and a bound on the ordinary normalized half-period trace,
$$
 \boxed{\displaystyle
  \gamma^0(r,r,sr)\ge K\,r^{-1/2}(1+\log r)^{5/4}
       \qquad(1/4\le s\le K\,r^{3/2}(1+\log r)^{-1/4}).}             \tag{1}
$$
For any fixed $0\le\alpha<1/2$ it suffices instead to use $K_\alpha r^{-\alpha}$ on $1/4\le s\le K_\alpha r^{1+\alpha}(1+\log r)$. The conclusion holds on all sufficiently fine original meshes of the extraction with common positive constants. It gives exponential decay for bounded local gauge-invariant cylinder signals in the large-volume limit, under the hypotheses of [the local argument](../yang_mills_mass_gap/circle/plaquette_gap_20261211/physical/neutral/local.md). It gives no lower bound for arbitrary charged nonlocal states.

Here and below all comparisons assume the pressure and spectral hypotheses of the linked work. The dynamical inequality (1) and the construction and identification of continuum fields remain open.

Write $U^0(t;X)$ and $U(t;X)$ for the neutral and full excited traces relative to the vacuum. Put
$$
 P=1+\log(1+U(r/8;r,r,r)),\quad B=C_B(1+P/Q)[1+\log(1+P/Q)],
                 \qquad t_*=1+2P/Q.
$$
A more direct version assumes $Q\ge Q_*$ and
$$
  P\le c_*Q^4/(1+\log Q)^5,\qquad
           r\gamma^0(r,r,sr)\ge Q\quad(1/4\le s\le11B).             \tag{2}
$$
Here $C_B,Q_*$ are sufficiently large, $c_*$ sufficiently small, and the lower reference threshold is below $r/32$. The intermediate conclusion is
$$
            U^0(rt_*;2rt_*,2rt_*,2rt_*)\le e^{-cQ}.               \tag{3}
$$
One could also use the neutral earlier log trace in $P$ with an added $\log8$.

## 2. Projection, extraction and continuation

We recall [the twist identities N1–4](../yang_mills_mass_gap/circle/plaquette_gap_20261211/physical/neutral/center.md). The neutral partition in a chosen clock is the average over the eight twists through that clock. It lies between $1/8$ and one times the ordinary partition and has the same highest transfer value. In another clock, one of the averaged bits is a unitary closing flip, whose average with identity projects onto the invariant space for that flip. The other two bits specify static spatial twists. Thus the same neutral partition read transversely is one quarter times the sum of four positive power sums. All normalizing log terms are linear in each clock.

Use the same common bulk subtraction in the two traces. The ordinary log bounds on compact rectangles transfer immediately to the neutral log. Separate convexity on each grid and secants on a slightly larger rectangle give simultaneous compact extraction as in [the terminal argument](WILSON_SYM27_TERMINAL_TEST.md#3-a-compact-family-of-limiting-pressure-functions). At each fixed triple the time reading retains unit multiplicities by the earlier-clock tail estimate. The transverse reading retains the factor $1/4$ by extracting the combined list before that division. The time vacuum exponents agree either by equality before the limit or by the log difference bounded by $\log8$ at every clock. This describes any common refinement of an ordinary extraction and includes convergence at nearby rounded lengths.

Measure lengths in units $r$ and multiply energies by $r$ and pressures by $r^4$ until §5. At spatial lengths $(1,1,s)$ and clock $v$ write
$$
     D(s,v)= F(1,1,s,v)-sv\,p_2(1,1),\qquad
     h(s)=s[p_3(1,1,s)-p_2(1,1)]
$$
for the ordinary log trace after planar subtraction and its top exponent. Write $Z^0(v,s)$ for the **partition** with this subtraction and projection in $v$. From the positive transverse reading,
$$
           |Z^0(v,z)|\le Z^0(v,\Re z)\le \exp D(\Re z,v)
                                              \quad(v\text{ real}).
$$
Consequently the regularized determinant of [GBR1188–92](../yang_mills_mass_gap/circle/plaquette_gap_20261211/physical/swarm/transfer/swap_branch.md) works for this projected family. In its defining sum the powers are the clocks $j\tau$ in the projected direction, so the determinant uses the **integer** time multiplicities. Its real interior bound follows from the neutral spectrum and the transverse absolute bound. In particular $|\lambda(z)|\le e^{\tau h(\Re z)}$ for the reciprocal roots. The real tail and signed root arguments require exactly this control and real root data. They do not require symmetry of the projected trace. We use symmetry only for the **ordinary** two-clock integral in the next section.

## 3. A long-aspect estimate tolerating eight low levels

The [real estimates in the square proof](WILSON_SQUARE_GAP.md#2-the-logarithmic-cost-on-a-long-rectangle) preceding its use of a gap give
$$
 h(1/8)\le2P,\qquad 0\le s h(s)\le P/4\quad(s\ge1/8),\qquad
        D(s,s)\le 2P+(P/2)\log s\quad(s\ge1).
$$
The monotonicity of $D(s,v)/(sv)$ therefore gives $D(Bx,B/2)\le C P(1+\log B)$ on $1\le x\le3$. Put $D_*=BQ$. By increasing $C_B$, for any fixed $\varepsilon_1>0$ these estimates imply
$$
          B h(B/2)\le \varepsilon_1 D_*,\qquad
          D(Bx,B/2)\le\varepsilon_1 D_*\qquad(1\le x\le3).          \tag{4}
$$
Indeed $P(1+\log B)/(BQ)\le C(1+\log C_B)/C_B$.

Let $a_1(x)\ge a_2(x)\ge\cdots$ be $B$ times the ordinary exponents at $Bx$ after planar subtraction, with $a_1(x)=B h(Bx)$. At $x=1$ at most eight levels are within $\kappa D_*$ of the top, where $\kappa=1-8/\pi^2$. More precisely the ninth lies at or below $a_1(1)-\kappa D_*$. At the regulator use [N4](../yang_mills_mass_gap/circle/plaquette_gap_20261211/physical/neutral/center.md#2-at-most-one-very-low-state-in-each-electric-sector) at one tick. The modulus of a real vector in one electric character is neutral, and averaging the modulus around a real orthonormal pair gives the stated factor. After division by tick length the lower rate passes to the extracted logarithmic gaps, since the neutral gap is at least $Q$ in the scaled lengths. Equivalently first use any fixed smaller threshold and then take it up to $Q$. This also treats an infinite neutral gap.

The following proof of the tail only needs that ninth-level estimate at **one** spatial triple. Fix $J\ge 2$ large, and let $b_0=\kappa/4$. In the eight disjoint intervals
$$
                (b_0 J^{-j}, b_0 J^{1-j}]\qquad(1\le j\le8)
$$
at least one contains no value $-a_i(1)/D_*$. Indeed the top is nonnegative and the ninth and subsequent exponents are below $-b_0 D_*$ by (4) for small $\varepsilon_1$. Write $(\lambda,J\lambda]$ for an empty interval. Take $\varepsilon_1\le b_0 J^{-8}/100$. The $m$ retained exponents with $a_i(1)\ge-\lambda D_*$ satisfy $1\le m\le8$. Every discarded one is below $-J\lambda D_*$. Use the individual-level comparison [GBR1186](../yang_mills_mass_gap/circle/plaquette_gap_20261211/physical/swarm/transfer/swap_branch.md#3-passage-to-individual-slopes) with left endpoint $B/2$ on the full trace. With $H_*=B h(B/2)$ it gives
$$
    (H_*-a_i(1))/5\le H_*-a_i(x)\le5(H_*-a_i(1))
                                             \qquad(1\le x\le3).
$$
The list may be finite, in which case this is applied only to existing entries. The ordinary rank stays fixed by the same comparison. Thus, uniformly on this interval,
$$
  |a_i(x)|\le6\lambda D_* \ (i\le m),\qquad
                a_i(x)\le-J\lambda D_*/6\ (i>m).
$$
For $t\in[1,3]$ the total discarded weight is at most
$$
       \exp\{D(Bx,B/2)-J\lambda D_*/12\}
                                      \le \exp(-J\lambda D_*/16)
$$
by (4). The full partition is symmetric in $Bx,Bt$. The two sums truncated at $m$ hence agree within twice this error. Choose $J$ first, so large that $J/16$ exceeds $6$ times the maximum of the eight constants $C$ in [the finite area lemma](WILSON_FINITE_AREA.md) on $[1,3]$, with strict slack. Then choose $\varepsilon_1,C_B$ as above. The lemma applies with $L=6\lambda D_*$, which grows at least proportionally to $D_*$. Nonnegativity and nonincrease of $a_1$ give an absolute $c_0>0$ with
$$
       \boxed{\displaystyle 0\le B h(s)\le e^{-c_0 QB}
                                          \qquad(B\le s\le3B).}    \tag{5}
$$
Simply bounding each of the extra seven terms by one in vacuum units would lose this exponential.

## 4. Back to a fixed aspect

Use $g=\beta Q$ with fixed $0<\beta\le\min(1,c_0)$ in the comparison of [the near-square-root test](WILSON_TUBE_HALF.md#2-proof). To give the details, put $M=1+16P/g^2$ and fix $n,\epsilon$ as in [the root potential estimate](WILSON_ROOT_POTENTIAL.md). By (5) we have $h(B)<\epsilon g$ for large $Q$. If $h(1/4)>\epsilon g$ take $s_0\in[1/4,B]$ with equality at $s_0$ and put
$$
        H(x)=h(s_0+x/g)/g,\qquad A=g/8,\qquad T=gB .
$$
Then $M\ge1+H(-A)/A$, the **neutral** gap is at least one up to $10T$, and (5) gives $H\le e^{-T/4}$ on $[T,2T]$. Apply the root potential estimate to the determinant of §2. This gives
$$
             g/8\le C\sqrt M(1+\log M)^{5/2}
                  \le C'\big[(1+\log Q)^{5/2}
                                   +\sqrt{c_*}\, Q/\beta\big]
$$
for large $Q$. Choose $c_*$ small depending on $\beta$ and then $Q_*$ large. This is impossible. The [real tail argument](WILSON_VACUUM_TAIL.md) from $1/4$ applied to the same determinant gives $h(1/2)\le C g e^{-c g}$. The ordinary pressure comparison (A76) twice, as in [§3 of the square proof](WILSON_SQUARE_GAP.md#3-from-large-aspect-to-a-fixed-aspect), gives
$$
                     p_3(1,1,1)\le(32/9)h(1/2)\le e^{-c'Q}.
$$
The full pressure is controlled even though the determinant used to isolate its leading exponent has no charged states.

## 5. Neutral trace, large cubes and local observables

At clock $t_*$ on the unit cube the neutral excited sum is bounded by $e^{P-Q(t_*-1/8)}\le e^{-Qt_*/2}$ by the earlier ordinary trace and neutral gap. Grow the three spatial sides to $2t_*$ at that clock. In each spatial variable the projected log after **bulk** subtraction is convex by the transverse reading of §2 and bounded above by the ordinary log for all larger values of that variable. Its derivative is at most the limiting slope of the ordinary log by taking a forward secant to infinity. That slope is bounded above by the product of the other three lengths times $p_3(1,1,1)$ since every length is at least one. At the starting cube add the absolute vacuum contribution $t_*p_3(1,1,1)$. At the end the vacuum subtraction can only decrease the log. Hence
$$
       \log(1+U^0(t_*;2t_*,2t_*,2t_*))
               \le e^{-Qt_*/2}+8t_*^4 p_3(1,1,1).
$$
Since $t_*\le 1+2Q^3$ this proves (3) on returning to physical units.

For a fine original mesh let $l$ be the nearest integer clock to $rt_*$ and take spatial sides **twice that integer**. By extraction at the one fixed geometry the normalized neutral excited trace is eventually at most $2e^{-cQ}$. Take $Q_*$ large enough that this is below the absolute threshold in [N10](../yang_mills_mass_gap/circle/plaquette_gap_20261211/physical/neutral/rigidity.md). That result uses ordinary or magnetically summed tests to handle possible electric degeneracy. It gives one of [N5](../yang_mills_mass_gap/circle/plaquette_gap_20261211/physical/neutral/center.md#3-two-sufficient-finite-tests) at a clock between $l$ and $A_0 l$ for a fixed finite $A_0$. Consequently N6 gives, on every spatial cube of side at least $4A_0rt_*$ in physical units, for all sufficiently fine meshes,
$$
         \gamma^0\ \ge\ |\log(0.49)|/(2A_0rt_*),\qquad
         \operatorname{Tr} T_{\rm norm}^{\lceil L_{\rm ticks}/2\rceil}
                                   \le8(1+70\cdot10^{-4}).
$$
Here $T_{\rm norm}$ is the full transfer in Perron units and $L_{\rm ticks}$ is the spatial period in ticks. These estimates pass to fixed real cubes above that threshold. This use of N10 avoids any assertion that the neutral trace has a symmetric spatial amplification law. [N7–9](../yang_mills_mass_gap/circle/plaquette_gap_20261211/physical/neutral/local.md) give the stated local consequence. The statements concern contractible bounded local signals with the regulator and support hypotheses there.

Finally the [earlier trace bound](WILSON_BULK_TRACE.md) gives $P\le1+(35/4)C_0 r^2$. Substituting $Q=K_0\sqrt r(1+\log r)^{5/4}$ or $Q=K_0 r^{1-\alpha}$ gives (1) and its variants exactly as in [the full test](WILSON_TUBE_HALF.md). No regularity of the charged eigenvalues in the spatial shape was required beyond the ordinary ordered-level comparison. The proof is conditional on the linked analytic and amplification results and does not prove the neutral Wilson lower bound (1).
