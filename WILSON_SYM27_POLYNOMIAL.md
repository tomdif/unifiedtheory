# Weak-coupling reduction of the Wilson integral on polynomial volumes

23 December 2026 · Research proof for review · [Finite-order recursion](WILSON_SYM27_FINITE_ORDER.md) · [Marked integral comparison](WILSON_SYM27_EXCISIONS.md) · [Stationary transport](WILSON_SYM27_ONE_LOOP.md) · [Transfer criterion](WILSON_SMALL_EXIT.md)

## 1. Statement and scale

This is a consequence of the analytic arguments in the preceding notes, including the all-depth classical construction, the transport of zero-marginal sources, the weighted comparison with marks, and the fixed-order real expansion. None of these large analytic inputs is formalized here. We distinguish an estimate on the original Wilson integral from statements about its auxiliary fields.

Use $SU(2)$ and probability Haar on periodic four-dimensional rectangular lattices. Use Wilson price $S_W=\sum_p(1-\operatorname{Re}U_p)$, so
$$
                       Z_0=\int e^{-b S_W(U)}\,dU .
$$
Restoring the usual Wilson constant multiplies $Z_0$ by $\exp(6b M_0)$ for $M_0$ sites. Let $M_i=16^{-i}M_0$ and $m_i=2^{-i}m_0$ denote the number of sites and minimum period after $i$ successive doublings of the spacing. All periods must admit the indicated halvings. Use fixed finite $\alpha\ge4$ and the order-$P$ prescription of [the recursion](WILSON_SYM27_FINITE_ORDER.md), with $b_0=b$ and $b_{i+1}=b_i+\lambda_i(b_i)$. At step $i$ take independent normalized radial pins of strength $\alpha b_i$ around the polar sym27 link averages. In particular their strengths are set in advance.

Let $K_0=1$ and use the field-independent factors
$$
 K_{i+1}=K_i\, w(\alpha b_i)^{-4M_{i+1}}
         (2\pi^2)^{-49M_{i+1}}(2\pi/b_i)^{147M_{i+1}/2}
                         \exp[-M_{i+1} c_i(b_i)].                     \tag{1}
$$
Take a sufficiently small fixed $\delta>0$, let $\mathcal R_\delta$ require every face amplitude $(1-\operatorname{Re}V_p)^{1/2}\le\delta$, and define the final regular integral
$$
        Z_k^{\rm reg}=\int_{\mathcal R_\delta}
                  \exp[-b_k A_k(V)-D_k(V;b_k)]\,dV .                  \tag{2}
$$
Here $A_k$ is the classical stationary action, and $D_k$ consists of bounded regular interactions of orders $1,b_k^{-1},\ldots,b_k^{-(P-1)}$ with zero marginal coefficient. They are determined by the stationary solutions, tree-slice Hessians and a finite list of Gaussian contractions at each step. In general $A_k$ itself is not the Wilson plaquette action.

Fix any finite $d>0$, any $q>0$ and an integer $P>d+q$. For $b\to\infty$, consider
$$
       M_0\le b^d,\qquad
       \frac{m_k}{\log b}\longrightarrow\infty,\qquad
                             M_k\log b=o(b).                         \tag{3}
$$
For example take final sides comparable to $(\log b)^2$ and initial sides $2^k$ times these, with $2^k$ of any fixed polynomial order. Then
$$
 \boxed{\displaystyle
       |\log Z_0-\log K_k-\log Z_k^{\rm reg}|=o(b^{-q}).}              \tag{4}
$$
For the **ordinary** sequence of noisy sym27 fields, starting with the original Wilson distribution, the total variation distance of the final field from the normalized law of (2) is also $o(b^{-q})$. Moreover for a sufficiently small fixed threshold chosen as in the proof the probability of any mask in the coupled modified history, or any step leaving its prescribed small displacement tube, is at most $e^{-c b}$ for large $b$. The latter assertion concerns the modified history, which agrees with the ordinary history up to first marking.

Thus the expansion reaches a growing number of steps and arbitrary prescribed polynomial volumes at fixed precision order chosen accordingly. The required $P$ and the constants can depend on $d,q$. Neither (3) nor (4) treats $m_0\sim\exp(c b)$, and the scope is weak-coupling boxes. In particular the result gives no positive lower bound on a continuum mass.

## 2. Upper envelopes

Use the normalized marked transitions of [the cut comparison](WILSON_SYM27_EXCISIONS.md#2-room-between-the-thresholds), with the choices made for the finite list of orders. The starting measure has density $e^{-b S_W}$ and the deterministic initial marks. Let $\nu_i(U,\Gamma)$ denote its unnormalized density after $i$ transitions with respect to probability Haar and counting measure. It vanishes off the admissible states. Each transition preserves the total integral exactly. Write
$$
      L_i(U,\Gamma)=b_i\mathcal B_i(U,\Gamma)+D_i^{\rm ext}(U;b_i).
$$
The extension agrees on the regular set and has absolute value at most $C_P M_i$ for the correction alone. The leading comparison $\mathcal B_i$ is [the action with the taper](WILSON_SYM27_BLENDED.md#3-the-action-and-the-change-of-clearing-test). In particular it is bounded below by $c(S_W+|\Gamma|)$ and at initialization it is at most the actual Wilson price.

First allow arbitrary $k$ such that $m_k$ and all $b_i$ are sufficiently large. Define
$$
           E_j=C_P\sum_{i<j} M_{i+1}(b_i^{-P}+e^{-s_P m_{i+1}}).       \tag{5}
$$
For suitable fixed constants,
$$
                \nu_j(U,\Gamma)\le K_j e^{E_j-L_j(U,\Gamma)}.         \tag{6}
$$
Indeed the assertion at zero is immediate. Insert (6) into the actual positive integral over the input at step $i$, at fixed input marks and output. Use [the cut estimate (2)](WILSON_SYM27_EXCISIONS.md#1-the-comparison) and [the matching of corrections (1)](WILSON_SYM27_FINITE_ORDER.md#1-what-is-retained). The coefficient change multiplies $\mathcal B_{i+1}$ by exactly $b_{i+1}$ after absorbing the matching error. The constants give (1). The error $C_P|\Gamma'|$ is absorbed in the $c b_i|\Gamma'|$ reserve. Summing over input marks costs at most $(1+e^{-c' b_i})^{16 M_{i+1}}$. Absorb its log in (5). This proves the induction. The constants are one-step bounds on a fixed domain of the coefficient estimates, not products of constants per site.

A particular transition can also be required to have a nonempty incoming mask, a nonempty outgoing mask, or a free coordinate of length at least a fixed sufficiently small $r>0$. In the latter case use that radius for the exceptional set in the cut estimate, reducing it if necessary. In each case the estimate leaves a multiplicative gain $\exp(-c_1 b_i)$, by retaining half the suppression in that proof before doing the sums over the input marks and the exceptional coordinates. On subsequent transitions this scalar gain passes through (6) unchanged. For the union of such events at any step the multiplier is at most $3\sum_{i<j} e^{-c_1 b_i}$ at time $j$. A reduction of $r$ only changes fixed constants. These are bounds on subdensities, before division by $Z_0$.


## 3. A lower envelope on the final regular domain

For sufficiently small $\delta,r>0$, starting with any $V\in\mathcal R_\delta$, every backward choice of tree fluctuations $|X_h|<r$ at each step about the ordinary one-step interpolation gives a history in the branch with no marks. Both constants can be chosen independently of $k$.

Here are details. Use the fixed length $a$ of [the stationary contraction](WILSON_SYM27_CLASSICAL.md#1-statement). With zero deviations, the backward composition across any full group reduces the maximum face amplitude by at least a factor two on a common small domain. At intermediate phases of that group it increases it by at most a fixed factor. One may use groups aligned to the original construction and at most two incomplete end groups. The pin amplitudes are bounded by another constant times the prescribed maximum in a group, by the word bounds and the vanishing at zero curvature. In a fixed full or partial group, changing all free link displacements by at most $r$ changes each of these bounds by at most $C_a r$. Indeed in the small regular neighborhood the interpolation has bounded derivative row sums in link coordinates, by the pullback and differentiated words, also for the individual pin centers. Compare one step at a time to the exact history, with consistent rooted gauges. The finite number of steps and the common domain allow the comparison to remain inside the neighborhood by decreasing $\delta,r$. The maximum at group boundaries thus satisfies the recurrence $x_{\rm earlier}\le x_{\rm later}/2+C_a r$ across every full group. Choose $\delta,r$ small so that the resulting bounds, including the two end groups and all internal phases, are below the actual initialization and output threshold $\tau$ and pin threshold $\tau_*$. Every decision is then the ordinary unmarked one.

Restrict the history integral to these backward tubes. At each fixed later field in this restricted integral the preceding one-step tube is allowed in full. This is why no one-step invariance of the small-curvature domain is needed. Integrate out the earliest levels successively. Just as in (6), use (3) of the marked integral comparison and (1) of the finite-order recursion, now without any mark errors. Gauge fixing leaves the normalized internal gauge integral one at each step. The displacement norms and the tube restrictions are invariant under the remaining site gauges, since the stationary branch in the cell gauge is equivariant at the roots. At any allowed later field with the remaining backward choices held fixed this gives the lower factor through all previously integrated steps. At level $k$ the result on $\mathcal R_\delta$ is
$$
           \nu_k(V,\varnothing)
              \ \ge\ K_k e^{-E_k-b_k A_k(V)-D_k(V;b_k)}.             \tag{7}
$$
All constants in (5) can be enlarged to cover both bounds. In particular $Z_0\ge K_k e^{-E_k} Z_k^{\rm reg}$.

## 4. Final integration

In (3), $k=O_d(\log b)$. The uniform boundedness of $\lambda_i$ for sufficiently large $b_i$ gives $b_i=b+O_P(k)$ by induction. Therefore
$$
 E_k\le C_P\big(M_0 b^{-P}+ M_k e^{-c_P m_k}\big)=o(b^{-q}).           \tag{8}
$$
Use the geometric series for $M_i$, and for the winding terms sum $16^h e^{-s_P 2^h m_k}$ over $h\ge0$. The constants are independent of $k$ for fixed $P$. By probability Haar caps on all final links of radius a sufficiently small multiple of $b_k^{-1/2}$,
$$
                         Z_k^{\rm reg}\ge e^{-C_P M_k\log b}.          \tag{9}
$$
All face amplitudes there are $O(b_k^{-1/2})$, the upper bound in (2) of [the weighted comparison](WILSON_SYM27_BLENDED.md#1-a-one-step-inequality-with-constants-independent-of-the-scale) applies, and the correction has absolute value at most $C_P M_k$.

Outside $\mathcal R_\delta\times\{\varnothing\}$, every admissible terminal state has $S_W(V)+|\Gamma|\ge\min(\delta^2,1)$. By the lower bound on $\mathcal B_k$, probability Haar, and at most $2^{M_k}$ masks, its entire integrated upper bound in (6) is at most
$$
                       K_k e^{E_k+C_P M_k-c_\delta b_k}.
$$
Divide by the lower bound (7)–(9) and use $M_k\log b=o(b)$. The outside contribution is exponentially small. On the regular empty-mask set the pointwise upper and lower bounds differ by at most $e^{2E_k}$. This proves (4) and the claimed total variation estimate for the marked final field with the marks forgotten. For $k=0$ the same comparison follows directly from (9) and the bare Wilson price.

For an event at an earlier transition use the improved subdensity bound after (6) and repeat the same split of the final integral. Since $k=O_d(\log b)$ its probability is at most $e^{-c b}$ for large $b$, with adjusted constant. Couple the ordinary noisy sym27 process to the marked process with the same initial links and the same left-multiplying radial pin errors. Until a mark occurs the two processes agree. The preceding estimate proves the total variation assertion for the ordinary process. This coupling does **not** give a pointwise approximation of the ordinary density on every rough output.

## 5. Shapes and interpretation

For example compare an original $N^3\times s$ and $N^3\times v s$, with fixed integer $v\ge2$, using the same $b$ and number of steps, both obeying (3). Since each term of $\log K_k$ is proportional to the volume at that step and uses volume-independent inputs, the constants cancel **exactly**. Thus
$$
 v\log Z_b(N,s)-\log Z_b(N,vs)
       =v\log Z_k^{\rm reg}(N,s)-\log Z_k^{\rm reg}(N,vs)+o(b^{-q}).   \tag{10}
$$
The right side is evaluated on the corresponding final sides divided by $2^k$. This statement does not presume a positive one-step transfer for the approximate action. It compares the two partition integrals themselves.

One can also choose $m_k\ge C_{P,q}\log b$ with a sufficiently large fixed coefficient in place of the diverging ratio in (3), by (8). The volume condition on $M_k$ ensures that the remaining rough tail is small by a direct comparison. Arbitrary initial side lengths not admitting the required common halvings are not covered by the construction.

The running prescription has
$$
           b_k=b-\frac{11\log2}{3\pi^2}\,k+O(1)+O_P(k/b)
$$
in this range, using the determinant coefficient calculation. In particular the resulting terminal integral still has $b_k\to\infty$. The reduction by itself cannot carry the coupling down to the strong-coupling bounds in [the progress file](WILSON_MASS_GAP_PROGRESS.md). The ratio $M_0 b^{-P}$ in (8) already prevents passing to physical sizes of order $\exp(c b)$ at fixed $P$. Further control of the remainder, a nonperturbative argument for the intermediate and infrared regime, and reconstruction of the continuum theory are still needed.

