# Fixed thresholds on equal-sided Wilson cubes

27 December 2026 (New York) · Conditional proof for review · [Power of the short separation](WILSON_SHORT_CUT_SIGNS.md) · [Entropy along the diagonal](WILSON_EXACT_CUBE_CRITERION.md) · [Single geometry](WILSON_TWO_CUT_PAIRS.md)

## 1. Tests

Assume the common-coefficient rectangular extraction, transfer identities, diagonal Fisher estimate and field reconstruction hypotheses of [the earlier exact-cube proof](WILSON_EXACT_CUBE_CRITERION.md#1-what-would-suffice). Use all sectors. In particular the auxiliary cubes at each mesh carry the **same Wilson coefficient as the large reference**. The reference field assumptions are those in [the physical passage](WILSON_ONE_CUBE_SEED.md#5-scope-of-a-physical-conclusion). Use mesh limits first at each fixed auxiliary physical size, then the prescribed large reference limits. The spectral comparisons apply on any resulting common extraction. The conditions below concern the ordinary periodic measure, with no change to the action.

Use $s^4$ cubes with $16\mid s$, $s/D\to P$. Let $g$ be even and
$$
             1\le g\le s/4,\qquad
               \limsup_{\rm mesh} g/s\le P^{-1/100} .
$$
It is possible, for example, to take a physical separation approaching $P^{99/100}$ at all sufficiently large sizes. Use the following **two open hypotheses** for all sufficiently large $P$, or on a dense set of such $P$.

* The lower limit of $D_{s/4}$, the opposite covariance supremum of symmetric real readings bounded by one on pairs of cuts separated by a quarter period, is at most $10^{-18}$.
* The lower limit of $S_g$, the largest covariance of a single sign with itself at separation $g$, is at most $.99$.

The definitions and gauge conventions are in [the sign calculation](WILSON_SHORT_CUT_SIGNS.md). The sign condition only tests near-perfect agreement. Neither test is assumed to tend to zero. The constants are explicit sufficient values and we have not optimized them.

Then on that extraction the half-time purity on the spatial $P$ cube is above $.9369$ for all sufficiently large $P$. Choose **one fixed such physical side** $P_*$ before going back to the reference volumes. Under the field assumptions the selected mass above zero is at least $1/(30P_*)$. When several extractions are required for that inference, take the assumptions with uniform reference bounds, starting scale, separation envelope and thresholds. The proof gives a common finite choice with slack in this case.

## 2. A small power suffices

Write $z_P(t)$ for the Perron-normalized trace at physical time $t$ on the spatial $P$ cube on the extraction and $Y_P(t)=\log z_P(t)$. The thermal probabilities at time $P$ are $p_i$, in decreasing order starting at $i=0$. Write $W_i=-\log p_i$, $H(P)=\mathbb E_p W$ and $X_i=W_i-Y_P(P)=P E_i$ where $E_i$ is the energy above the Perron level. Keep the largest probability as $p_0$ even in a limiting tie.

Take $\theta=\log P$ and choose $\theta_0$ sufficiently large. Use
$$
     B_j=1+\sup_{\theta_0-\log4\le y\le\theta_0+j} H(e^y).
$$
By [(3) of the diagonal comparison](WILSON_EXACT_CUBE_CRITERION.md#2-bounding-the-entropy-along-the-diagonal), the **first test alone** gives
$$
         B_j\le 4 B_0\exp(4\cdot1.2\cdot10^6\cdot10^{-9} j).
$$
Indeed take the constant envelope $D=10^{-18}$ and $d_i=10^{-9}$ in that argument up to any finite $j$. The summability requirement of the earlier criterion is unnecessary in its finite Gronwall bound. Thus $H(P)=O(P^{.0048})$. The [earlier-clock comparison](WILSON_CUBE_CURVATURE.md#2-the-entropy-bound) gives
$$
          Y_P(P/2)\le 8\sup_{P/2\le q\le P}H(q)=O(P^{.0048}).
$$
Now [the shorter sign test (1)](WILSON_SHORT_CUT_SIGNS.md#1-a-positive-kernel-inequality) gives
$$
       1-p_0\le .99+\sqrt{2 P^{-.01}Y_P(P/2)} .
$$
The root tends to zero, so $p_0\ge.005$ eventually. This conclusion would not follow at separation a fixed fraction of the period by this argument. In the dense case the inequality passes by continuity of the trace functions, and the clipped spectral inequalities and ordered probabilities below pass by [the same continuity argument](WILSON_BALANCED_ENTROPY.md#1-fix-the-scale-of-the-bounded-test-throughout-a-log-interval). The lower limits of the two statistical tests need not be attained at identical submeshes because each implication is separately spectral.

## 3. From a fixed vacuum fraction to a nearly pure state

At a single sufficiently large side use
$$
        B=1+\sup_{P/4\le q\le P}H(q),\qquad
        L=1024\sqrt{65 B}\le8256\sqrt B .
$$
Let $m$ solve $\mathbb E_p T=0$ with $T_i=\tanh((m-W_i)/L)$. By [the balanced estimate](WILSON_BALANCED_ENTROPY.md) and the [two-eigenvector sign estimate](WILSON_LAG_VARIANCE.md#4-returning-to-the-energies-and-the-vacuum), the first test gives
$$
        \mathbb E_p T^2\le21\cdot10^{-18},\qquad
        |H(P)-m|\le 5\cdot10^{-5}B,\qquad p_1\le4\cdot10^{-18}.
$$
Use zero for an absent second level. From $p_0\ge.005$ it follows that
$$
     |T_0|\le\sqrt{21\cdot10^{-18}/.005}<7\cdot10^{-8},\qquad
     |m-W_0|\le 2 L |T_0|<.0012\sqrt B .
$$
The second step uses the inverse hyperbolic tangent on $[-1/2,1/2]$. In particular
$$
                         H(P)\le5.3+.002 B .                        \tag{1}
$$
Here $W_0\le\log 200<5.3$ and $B\ge1$. Taking running suprema including the initial fourfold interval gives boundedness, since a new maximum $H_*$ would obey $H_*\le5.3+.002(1+H_*)$. More explicitly the supremum over any compact initial segment is either in the starting interval or satisfies this estimate. Taking the upper limit in (1) gives $\limsup H\le 5.302/.998$. Thus $B\le7$ eventually. This last step is uniform with bounded initial data by applying (1) on successive size factors four. If $U_j$ is the supremum on one such interval, $U_j\le 5.302+.002\max(U_j,U_{j-1})$.

At $B\le7$ we have $|m-W_0|<.004$. For every excited index $i$,
$$
     X_i\ge \log(.005/(4\cdot10^{-18}))>30,\qquad
        |T_i|\ge \tanh(29/(8256\sqrt7))>.001 .
$$
Consequently the total excited probability $u=1-p_0$ is at most $2.1\cdot10^{-11}$. Also $Y_P(P/2)\le56$. For $u>0$, Jensen on the excited part gives
$$
        \mathbb E_p X\le 2u\log(\mathbb E_p e^{X/2}/u)
                   \le 2u(56+\log(1/u)).
$$
The zero case is immediate. The bound $2u(57+\log(1/u))$ increases up to the stated cap on $u$. Adding $Y_P(P)=-\log(1-u)\le2u$ yields $H(P)<10^{-7}$. Applying the earlier-clock comparison one more time gives $Y_P(P/2)<8\cdot10^{-7}$ eventually. It follows that
$$
        \frac{z_P(P)}{z_P(P/2)^2}\ge e^{-2Y_P(P/2)}>.9369 .
$$
Take a fixed size $P_*$ with this strict slack, and apply [the finite purity theorem](WILSON_ENTROPY_SEED.md#1-results) with $2n=s$. Its signed transfer bound and the stated field passage give the claimed rate. There is no evaluation of $P_*$ or of the two Wilson tests here.
