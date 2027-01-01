# A single intermediate resolution for the local variance comparison

28 December 2026 · Conditional transport lemma for review · [Full law](WILSON_TORUS_SLAB_PINS.md) · [Two-way map](WILSON_REVERSIBLE_POSTERIOR_MAP.md) · [Periodic application](WILSON_TORUS_BOX_DISSIPATION.md)

## 1. Test on a marginal

Use the joint record of [the slab estimates](WILSON_TORUS_SLAB_PINS.md), additionally assuming the [raw-site two-way comparison](WILSON_REVERSIBLE_POSTERIOR_MAP.md). Fix $n\ge 2$ and an arbitrary translated window with the following sets of indices and regions, written in its own coordinates:
$$
 \begin{aligned}
     V&=\{0,\ldots,n-1\}^4,& W&=\{-1,\ldots,n\}^4,\\
     B_i&=Q_r(Li),& B_i^+&=Q_{r+2\delta}(Li),\\
     A&=\bigcup_{i\in W} B_i,& T&=\bigcup_{i\in V} B_i^+,\\
     C_0&=[-2L,(n+1)L]^4,& C&=[-3L,(n+2)L]^4 .
 \end{aligned}
$$
Take $P>10(n+5)L$. These sets are interpreted on the periodic cube. The unions $A,T$ are solid cubes since the centers form a full product grid and $r=3L/4$. Thus $T\subset A$ with distance at least $L-2\delta$ to $A^c$. The union of the $B_i^+$, $i\in W$, has distance at least $.23L$ to the exterior of $C_0$.

Fix a sufficiently high $h$ with $k<h<N$. The test record $Z$ is **just $\mathcal Z_h$ on $C$**, in its actual marginal from the full sampled law. Use $J_C$ for $J$ restricted to $C$. As before $V_Z^{J_C}(S,u)$ is the mean squared prediction error from the exterior in this record and $Y_{J_C}$. Suppose $0<\gamma\le1$ and
$$
    \sum_{i\in W} V_Z^{J_C}(B_i,u)
                  \ge\gamma V_Z^{J_C}(A,u)-\epsilon
             \qquad \text{on all real } |u(Z)|\le1.                \tag{1}
$$
Then for every real $|f(\mathcal Z_N)|\le1$,
$$
 \boxed{\displaystyle
    \sum_{i\in W}\|D_i f\|^2
       \ge \gamma V_{\mathcal Z_N}^{J}(T,f)
                   -\epsilon-4(|W|+\gamma)\eta_h,\qquad
    \eta_h=C_\delta(1+P)^4 e^{-c_\delta D_h/b_h^{80}}.}             \tag{2}
$$
The extra layer of centers in the hypothesis is important. The desired update boxes enlarge under the comparison in one direction, while the region on the right needs room for a comparison in the other direction. We allow the full torus factor for simplicity.

## 2. Keeping the lower observations

Draw $\mathcal Z_h$ with its actual law and $\omega$ the independent full list from [experiment A](WILSON_REVERSIBLE_POSTERIOR_MAP.md#1-two-experiments). Leave $\mathcal Z_h$ intact. Simulate the records above $h$ by that map from $U_h,\omega$, obtaining $\widehat{\mathcal Z}_N$. In the true experiment B retain the actual $\mathcal Z_N$ and recover the uniforms by the local kernels there. In comparing these two joint laws we may retain the whole lower history as well as the raw higher record and uniforms. It is drawn by the very same forward kernel conditional on $U_h$ independently of the upper history in both experiments. Thus the total variation error is at most $\eta_h$. Each simulated entry reads within $\delta$ of its location. Each recovered uniform uses actual entries within $\delta$ and fresh randomness. The $Y_J$ observations are literally retained in these joint experiments.

Take first $f$ on $\mathcal Z_N$ in $C_0$ and let $f'=f(\widehat{\mathcal Z}_N)$. This is a reading of $Z$ and independent uniforms. In the auxiliary input law of $(Z,\omega)$, (1) still holds for $f'$, with exterior prediction now using also all uniforms outside the specified region. Indeed average $f'$ over the uniforms in $A$. The conditional projections commute with this averaging, because the extra pins read only $Z$. Apply (1) to the average with other uniforms held fixed, using only the $Z$ updates on the left. On the difference use only the uniforms in each $B_i$ on the left. Product variance gives at least the squared norm of the difference since these sets cover $A$. This is its full energy on the right, as in [the independent extension](WILSON_BOX_PREDICTION_SANDWICH.md#4-removing-all-the-uniforms-from-a-test).

## 3. Both exterior predictors and the rest of the torus

For a left term insert the true best predictor for $B_i^+$ on the simulated record. It needs only the entries outside $B_i^+$ in $C_0$ and the pins there, since every relevant conditional factor has diameter less than $\delta$. Thus it reads only $Z$ off $B_i$, the allowed uniforms and $Y_{J_C}$. Its loss bounds the auxiliary energy above by $\|D_i f\|^2+4\eta_h$. For the right term insert the auxiliary predictor, using the entries of $Z$ off $A$, all $Y_{J_C}$ and the recovered uniforms off $A$, in the true experiment. This is a randomized predictor from the true exterior of $T$ and the permitted pins because of the extra layer. Hence the true right energy is at most the auxiliary one plus $4\eta_h$. Both estimates use versions of the predictors bounded everywhere by one. The factor four bounds the range of the squared loss. This proves (2) on $C_0$.

Finally put $U=\bigcup_{i\in W}B_i^+$ and condition on the record in $C_0\setminus U$. The records in $U$ and outside $C_0$ are conditionally independent by the factor diameter bound. Generate the latter by one common uniform independent of the patch, conditional on $C_0\setminus U$. At each fixed uniform this turns a global $f$ into a bounded reading on $C_0$. The exterior so generated is unchanged throughout the updates, including $T$. All pins beyond $C_0$ are already in each true exterior. Conditional integration over the refreshed variables therefore gives the same residuals as for the original reading at the substituted exterior, almost surely. Integrate the inequality over the uniform. This proves (2) globally.

There was no use of locality of the marginal density on $\mathcal Z_h$. In particular replacing (1) by the test on a separate torus with its own boundary law is not justified.
