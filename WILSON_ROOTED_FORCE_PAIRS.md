# Which paired Wilson forces survive gauge averaging?

28 December 2026 · Analytic argument for review · [Force subtraction](WILSON_PAIRED_FORCE_ROTATION.md) · [Gaussian comparison](WILSON_COLLECTIVE_ROTATION.md) · [Capacity floor](WILSON_GAUGE_CAPACITY_FLOOR.md)

## 1. The Gaussian coefficients in fixed frames fail on the Wilson field

Take the ambient tori, color vectors $c_i$, total squared mass $C$, $\mathcal A\to0$ and smoothed vectors $f_i$ of [the paired-force test](WILSON_PAIRED_FORCE_ROTATION.md#3-a-concrete-residual-test), with $\sqrt\beta=O(R)$. Let $Z^{\rm fix}$ be exactly the Wilson velocity specified in [its linearization](WILSON_PAIRED_FORCE_ROTATION.md#4-contact-with-the-linear-theory), using deterministic matrices in the left multiplication frames on distinct links and the **identity** quaternion frames on the diagonal. For any unit root axis $e$,
$$
  \boxed{\displaystyle
   \liminf\frac{\log\beta}{C}\sum_i
              \mathbb E |f_i|^2 d_i(e,Z^{\rm fix})^2\ge 4\pi^2 .}   \tag{1}
$$
Thus agreement through first order at the identity and a favorable Gaussian estimate can coexist with failure of the desired $O(C/\beta)$ residual bound by a diverging factor.

Here is the projection argument. Fix $i$ and hold its root gauge equal to one. For an assignment $h$ of all other gauges, write $U^h$ for the transformed links and $h_*$ for the isometry of velocity spaces sending $v_l$ to $h_y v_l h_z^{-1}$ on $l=(y,z)$. Then
$$
     d_i(e,Z(U^h);U^h)^2=d_i(e,h_*^{-1} Z(U^h);U)^2 .
$$
This follows by transforming all vertex parameters in the least squares problem. The semicolon denotes the connection used there. At fixed $U$, the squared distance to the affine set of gauge velocities is convex in $Z$. Since the Wilson law and $|f_i|^2$ are invariant, averaging $h_*^{-1}Z(U^h)$ with independent Haar gauges can only **decrease** the integrated residual.

For distinct links of the same orientation their tails $y_k,y_l$ differ. In the left multiplication frames the force transforms by the adjoint at its tail. Thus the pulled-back off-diagonal block contains
$$
               \operatorname{Ad}_{h_{y_l}^{-1}} M_{lk}
                                      \operatorname{Ad}_{h_{y_k}}.
$$
At least one of these independent adjoint factors has zero mean. Blocks of different orientations are zero for this choice of coefficients. The diagonal term also averages to zero. Negate the gauge at one nonroot endpoint. Both the link and its staple sum change sign, so the ambient quaternion velocity in [formula (6)](WILSON_PAIRED_FORCE_ROTATION.md#2-diagonal-terms-without-a-pole-denominator) stays unchanged, including its real part. Pullback then changes the sign of the velocity. Thus the projection is identically zero.

The residual for zero correction is at least $\mathcal C_i(U)$ as defined in [the capacity floor](WILSON_GAUGE_CAPACITY_FLOOR.md#1-capacity-lower-bound). Its probability bound holds for the selecting law proportional to $|c_i|^2$ since the unweighted update sum is $o(C)$. It holds also proportional to $|f_i|^2$ by
$\sum_i\|f_i-c_i\|^2\le C\mathcal A$ and Cauchy–Schwarz on the difference of squared densities. Their total masses are asymptotically equal. Integrating the lower bound on the high-probability event proves (1).

## 2. A family that survives and has the same differential

For an ordered link $k$, choose a path from the root to its tail with quaternion product $P_k$. In each distinct pair $k,l$ the two paths must avoid **both** links. The paths may depend on the unordered pair. Such paths exist. Take any path and replace traversals of either forbidden edge by the other three edges of a plaquette through it avoiding the other forbidden edge. There are six such faces before avoidance and a different edge rules out at most one on these large tori. Use the same path choices for the two orders of the pair.

Keep left multiplication frames and set
$$
  M_{lk}=\mathbf1_{\mathrm{axis}(k)=\mathrm{axis}(l)}
             \tfrac12(\phi_l+\phi_k)\, g_{kl}\,
       \operatorname{Ad}_{P_l^{-1}}\operatorname{ad}_e
                                             \operatorname{Ad}_{P_k}. \tag{2}
$$
On the diagonal use a path $P_l$ to the tail avoiding $l$ and the pole frame $q_l=U_l m_l^{-1}$. Take
$$
                  a_l=\phi_l g_{ll}\operatorname{Ad}_{P_l^{-1}}e .   \tag{3}
$$
At a zero staple sum the diagonal velocity vanishes. These choices obey all the exterior requirements and the skew condition with $H=2$. In particular [the signed Wilson estimate (7)](WILSON_PAIRED_FORCE_ROTATION.md#2-diagonal-terms-without-a-pole-denominator) holds independently of path lengths and even for averages over the path choices. The matrices transform correctly at the two tails, since $P_k(U^h)=h_0 P_k(U)h_{y_k}^{-1}$. With $h_0=1$ the entire pulled-back velocity is now unchanged. With arbitrary root gauge it is unchanged if the axis is also rotated by $\operatorname{Ad}_{h_0}$ in the transformed formula.

At identity the paths equal one and their derivatives in (2) multiply zero force. In (3) write the staple sum as $(s_0,s)$. The imaginary part of $U_l m_l^{-1}$ has differential $u_l-ds/6$ at identity, where $ds$ is the imaginary differential of the sum. In these coordinates the velocity is $|\Sigma_l|R_{a_l}$, so its differential in the original coordinates has imaginary part $\phi_l g_{ll}[e,6u_l-ds]$ and vanishing real part. Derivatives of the return frame multiply the zero velocity. This proves exactly the same [first-order formula (11)](WILSON_PAIRED_FORCE_ROTATION.md#4-contact-with-the-linear-theory), now at **every pure gauge** after transporting the input and output frames. The Gaussian residual calculation therefore tests the linearization of this family too. It gives no estimate on long products of actual Wilson links.

## 3. A range requirement for all the allowed force corrections

There is also an obstruction independent of the choice of frames. Suppose all terms of [the paired-force formula](WILSON_PAIRED_FORCE_ROTATION.md#1-an-exact-family-of-subtractions) involving any input or output link with tail farther than $m$ from the root vanish, where $m\ge1$ and
$$
                           m^6\log\beta=o(\beta).
$$
Allow arbitrary permitted dependence on exterior links and bounded $H$. Then (1) holds with that $Z$ in place of $Z^{\rm fix}$.

Indeed, set $j_k=|D_k S|$. For the one-link sphere, integration of the divergence of $e^{-\beta S}\nabla_k S$ gives
$$
                    \beta P_k j_k^2=P_k\Delta_k S\le18               \tag{4}
$$
using the nonpositive-sign round Laplace operator, since the linear function in the price has eigenvalue $-3$ and amplitude at most six. This is uniform in the exterior. Under the selecting law of $|c_i|^2$ one consequently has
$$
                    \sum_{k:\, |y_k|\le m} w_k j_k^2
                                           =O_{\rm prob}(m^6/\beta). \tag{5}
$$
Here is why no moment bound on the selecting density is needed. Partition the links into at most 19 classes without a shared plaquette in any class by greedy coloring of the cofacial graph of degree at most 18. For a class $\mathcal K$ replace each $c_i$ by its conditional expectation over that class in the squared density. The cost in summed squared differences is at most $\sum_{i,k\in\mathcal K}\|Q_k c_i\|^2=o(C)$ by conditional independence and commuting projections. This changes the selecting probability by $o(1)$ in total variation. In the replaced density integrate first on this class and use (4) on each of its terms in (5). The sum of weights in the ball is $O(m^6)$, so Markov proves tightness for the class. Return to the original density separately for each class and take the finite union bound. The same estimate holds for $|f_i|^2$ by the earlier total variation argument.

Pointwise the absolute norm of each diagonal velocity is at most $2H g_{ll}j_l$ by the exterior product formula, and the distinct-link terms are bounded by $H g_{kl}j_k$. The [weighted kernel bound](WILSON_GREEN_KERNEL_BOUNDS.md#1-operator-cost-with-arbitrary-rotations-of-individual-blocks) therefore gives
$$
      \|W^{-1/2} Z\|^2
                   \le C_0 H^2 \sum_{k:\,|y_k|\le m} w_k j_k^2 .
$$
The right side is $o_{\rm prob}(1/\log\beta)$. The ordinary distance to the affine set is 1-Lipschitz in this same norm. Apply the capacity floor as in §1 and integrate to get (1). In particular keeping a fixed neighborhood of the root in the force sum cannot establish the residual test, even if the coefficients in that neighborhood see the entire exterior.

The projected choice (2)–(3) at long range avoids the two automatic eliminations proved here. The [subsequent obstruction](WILSON_SINGLE_PATH_OBSTRUCTION.md) rules out this choice with deterministic shortest base paths and the indicated local detours. A [different correction](WILSON_MATCHED_TRANSPORT.md) has a [local rotation result](WILSON_SELECTED_CURL_ROTATION.md) with its global residual still open.
