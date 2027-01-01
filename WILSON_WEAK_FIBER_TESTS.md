# Critical Wilson tests that depend on the link being tested

30 December 2026 (New York) · Proposed argument for review · [Geometric barrier](WILSON_WEAK_JUMP_BARRIER.md) · [Selected chart](WILSON_SELECTED_CHART_DISTANCE.md) · [Direct mixed costs](WILSON_SELECTED_MIXED_COST.md)

## 1. A conditional replacement for the oscillation hypothesis

Use the [critical Wilson assumptions and notation](WILSON_SPARSE_WILSON_TESTS.md#1-a-criterion-for-avoiding-the-marks), including the torus, block sizes, core, list of marks and exceptional count bound (1) there. In particular $b=B^2$, $t_B=B^{1/100000}$, $S=\exp(t_B)$, $K=\lfloor S^{80000}\rfloor$, $R\ge S^{200000}$, $\log(16V/E)=O(b)$, $E=\sum_i\|a_i\|_2^2>0$ and $a_i=Q_i h$ for real invariant $|h|\le1$. Here $P_i$ is conditional expectation in link $i$ and $Q_i=1-P_i$. Write $x_i$ for the midpoint and $\delta_{ij}=\min(|x_j-x_i|,R)$. The [critical rows](WILSON_CRITICAL_LINK_MOMENTS.md) give
$$
       N=\sum_{(i,j)\in\mathcal P}\delta_{ij}^2\|Q_j a_i\|^2=o(E)
$$
on ordered distinct noncofacial pairs, including consecutive collinear pairs.

We allow a more general choice of lengths so that the same argument also works on polynomial boxes. Keep the critical hypotheses, growth $\log(16V/E)=O(b)$ and periods greater than $4R+8$. In place of the particular $K,R$ relation above, use any $K\to\infty$ with $\log K=o(b)$ and $K=o(R)$. Let $d\to\infty$ and $d\le D_y\le K$. Take $d$ as the evaluation radius in the potential. Require $\sum_y D_y q_y^2=o(K)$ with a deterministic uniform bound off an event of probability $\le e^{-C_1 b}$ for each prescribed block. Replace the two Lipschitz conditions on $(D_y q_y)_y$ by the following.

* Its full product round Lipschitz constant is at most $\Lambda_B$ with $\sqrt{\log(2K)}\,\Lambda_B=o(B)$.
* For each input link $j$, on exteriors with $|\Sigma_j|\le 1$, it is constant in $U_j$ except on an exterior event of probability at most $\exp(-C_1 b)$. Here $\Sigma_j$ is the six-staple sum and $C_1$ exceeds $\limsup b^{-1}\log(16V/E)$ by a positive margin.

Then with the same core maxima $m_i$ and [first conditional color](WILSON_CRITICAL_LINK_COLOR.md) $c_i$,
$$
                  \boxed{\sum_i\mathbb E\,m_i(a_i^2+|c_i|^2)=o(E).}       \tag{1}
$$
In the stretched setting above we may take $d=(\log B)^2$ and $\Lambda_B=B^{.998}$. This allows a large change under an arbitrary single-link replacement. The key step is to center the **product** of the test with the residual, keeping the same configuration in spatial differences.

## 2. The moments used in the proof

Take $v(x)=\sum_P\zeta_P V_P(x)$ and $J(x)=\sum_P\zeta_P J_P(x)$ from [the spatial construction](WILSON_SPARSE_WILSON_TESTS.md#2-the-spatial-vector) before replacing any coordinate. Use $v_i=v(x_i)$ component by component. The [potential estimates (7)](WILSON_SCREENED_RIESZ_FIELD.md#3-many-lengths-in-a-single-test) give $|v_i|\le CK$, $|v_i-v_j|\le C\delta_{ij}$ pointwise, and full configuration Lipschitz constants at most
$$
              L=C\sqrt{\log(2K)}\Lambda_B,\qquad \sigma=L/B=o(1)
$$
for each component of $v,J$ and each $m_i$. For the maximum use $q_y\in[0,1]$ and $D_y\ge1$. All are constant along the stipulated weak fibers. At any one evaluation only one block is needed.

For any such scalar component $F$ (also multiplied by bounded deterministic coefficients), on the nonexceptional fibers,
$$
       P_j[(Q_j F)^2]\le C\sigma^2,\qquad
       P_j[(Q_j F)^4]\le C\sigma^2 P_j[(Q_j F)^2].                        \tag{2}
$$
Indeed on strong fibers the [tilted sphere inequality](WILSON_LINK_RESOLVENT_COMPARISON.md#2-sharp-tilted-spin-estimate) gives $\operatorname{Var}_j F\le b^{-1}P_j[|D_jF|^2]$. Apply it again to $(Q_j F)^2$ and add the square of its mean. Weak fibers cost zero. Lipschitz functions on a finite product of spheres admit the gradient bounds almost everywhere and the inequalities by smooth approximation. Weak constancy can be used directly on each fiber.

For $(i,j)\in\mathcal P$ put $z=Q_j a_i=Q_i a_j$ and $u_i=P_j a_i$. For $F_i=v_i$ we claim
$$
 \sum_{\mathcal P}\mathbb E\,u_i^2 (Q_j F_i)^2=o(E),\qquad
 \sum_{\mathcal P}\mathbb E\,u_i^2 (Q_j F_i)^4=o(E).                 \tag{3}
$$
The same bounds hold for deterministic bounded multiples. On good fibers use the gradient bound for the variance and the fact that $u_i$ omits $j$. For the second moment the total is bounded by
$$
       \frac Cb\sum_{\mathcal P}\mathbb E(a_i^2+z^2)|D_j F_i|^2
                         \le C\sigma^2(E+N).
$$
Here $u_i=a_i-z$ and the squared derivatives sum at one field. Use (2) for the fourth moment. Only $O(K^4)$ inputs per output can contribute to (3). Bad fibers cost $O(V K^8 e^{-C_1 b})=o(E)$ even with the crude fourth power since $\log K=o(b)$ and $|u_i|\le2$. Throughout, the same exceptional estimate applies to a fixed number of bounded-degree neighbors, including after conditional averaging over a second link by the tower property. No bound on $V^2/E$ is necessary.

## 3. A norm estimate for centered products

Take the smooth odd test $\psi_{zi}$ supported in the inner quarter of the ball from [the growing moment proof](WILSON_GROWING_MOMENT_TEST.md#3-a-squared-norm-with-a-growing-multiplier). Here $z$ as a subscript denotes a lattice center. Fix that center temporarily, set $F_i=\psi_{zi}v_i$ and define
$$
    b_i=Q_i(F_i a_i),\qquad e_i=Q_i(F_i^2 a_i),\qquad
    D_{ij}=\langle b_i,b_j\rangle
             -\tfrac12(\langle e_i,a_j\rangle+\langle e_j,a_i\rangle).
$$
We will show
$$
                    \sum_z\Big\|\sum_i b_i\Big\|^2=O(R^4 E).          \tag{4}
$$
In the next identities abbreviate $F_i=F,F_j=G$. Always $|F-G|\le C\delta_{ij}$ because $K/R$ is bounded. Each pair occurs for at most $C R^4$ centers.

For a noncofacial pair write $a_i=u_i+z',\ a_j=u_j+z'$ with $z'=Q_j a_i$, and put $p=Q_j F,\ q'=Q_iG,\ l=u_i p,\ k=u_j q'$. Set $X=F z'+l,\ Y=G z'+k$. In $F a_i-X=u_i P_j F$ the entire right side omits $j$, and the analogous difference for $G a_j$ omits $i$. Commuting projections gives
$$
 \begin{aligned}
 \langle b_i,b_j\rangle
  &=\langle Q_iQ_j X,Q_iQ_j Y\rangle=\mathbb E XY-\mathcal C_{ij},\\
 \mathcal C_{ij}
  &=\langle P_i X,P_i Y\rangle+\langle P_j X,P_j Y\rangle
                        -\langle P_iP_j X,P_iP_j Y\rangle .
 \end{aligned}
$$
This correction can be nonzero even for a product law. In particular $P_j z'=0$ does not imply $P_j(Fz')=0$.

For pairs farther apart than $10K$, $F$ omits $j$ and $G$ omits $i$. Then $l=k=0$, $P_j X=P_i Y=0$ and $\mathcal C_{ij}=0$ exactly. On the remaining pairs, for $h'\in\{i,j\}$,
$$
     \|P_{h'}(Fz')\|^2\le C\sigma^2\|z'\|^2+C K^2 e^{-C_1 b}
$$
by subtracting $P_{h'}F$ against the centered $z'$ and using conditional Cauchy–Schwarz with (2). The same holds for $G$. The projections of $l,k$ cost at most their own norms. Thus the sum of the absolute corrections is $o(R^4 E)$ by (3) and $\sum_{\mathcal P}\|z'\|^2\le C N$. The exceptional contribution after summing the centers is at most $C R^4 V K^6 e^{-C_1 b}$. This separate treatment at large distances avoids a second volume factor.

Also $\langle e_i,a_j\rangle=\mathbb E F^2 a_i z'$, and the part involving $u_i$ equals $\mathbb E(2F l-u_i p^2)z'$ since $(P_j F)^2 u_i$ omits $j$. Hence
$$
 D_{ij}+\mathcal C_{ij}=\mathbb E\left[-\tfrac12(F-G)^2(z')^2+
        (G-F)z'(l-k)+lk+\tfrac12 z'(u_i p^2+u_j(q')^2)\right].     \tag{5}
$$
Summing absolute costs uses $N$, (3) and Cauchy–Schwarz, with a factor $C R^4$ for centers. In (3) the multipliers $\psi_{zi}$ simply factor out of $p$ and $q'$. The fourth moment in (3) is needed in the last term.

On the diagonal $D_{ii}=-\|P_i(F a_i)\|^2$. For cofacial pairs set $m=P_i F,\ p_i=P_i(F a_i)$ and $p_j=P_j(G a_j)$. Direct expansion gives
$$
 \begin{aligned}
 D_{ij}={}&-\tfrac12\mathbb E (F-G)^2 a_i a_j+\mathbb E p_i p_j
              +L_{ij}+L_{ji},\\
 L_{ij}={}&\tfrac12\mathbb E (F-m)^2 a_i P_i a_j
                              -\mathbb E p_i(G-m)a_j .               \tag{6}
 \end{aligned}
$$
Indeed $P_i a_i=0$ cancels the square of $m$ and the linear terms in $m$ cancel each other. We have $\|p_i\|^2\le C\sigma^2\|a_i\|^2+O(K^2 e^{-C_1 b})$. For the first term of $L_{ij}$ use conditional fourth moments of $F-m$ and conditional Cauchy–Schwarz on $a_i$. For the second, $P_i[(G-m)^2]\le C$ on the good fibers by the bounded spatial difference and (2). Use that $p_i$ omits $i$. The resulting total for these pairs and the diagonal is $O(R^4 E)$ by bounded degree.

It remains to bound the part containing $e_i$. This can be done with $K=o(R)$ by using the same pair estimates a second time. Write
$$
 \sum_z e_i=R^4 Q_i(\theta_i v_i^2 a_i),\qquad
 \theta_i=R^{-4}\sum_z\psi_{zi}^2=\int \psi^2+O(1/R)
$$
uniformly in $i$, by Riemann summation on the shifted unit grids. Fix $C_0$ so large that $F_i^{[0]}=\theta_i v_i^2/(C_0 K)$ is bounded by $K$ in absolute value, and iterate
$$
 F_i^{[n+1]}=(F_i^{[n]})^2/(2K),\qquad
 T_n=\sum_i Q_i(F_i^{[n]} a_i),\quad M_*=\sup_{n\ge0}\|T_n\| .
$$
The supremum is finite at every fixed lattice by the uniform bound $K$ and the triangle inequality. All the lists have the same locality and weak-fiber property as $v_i$, full configuration Lipschitz bound $C L$ and spatial difference bound $C\delta_{ij}$. For the initial list use $|\theta_i-\theta_j|\le C/R$ and $K/R\le1$. For every subsequent list use that $x\mapsto x^2/(2K)$ maps $[-K,K]$ into itself with Lipschitz constant one.

For each of these lists, with the center multiplier omitted, the summed absolute cost of $D_{ij}$ is $O(E)$ uniformly in $n$. Indeed (2)–(3) use only the Lipschitz and fiber bounds and the support in one block. The projection correction still vanishes on pairs farther than $10K$. Equations (5)–(6) use the spatial difference bound and these same moment estimates. There is now no center count. By the definition of $D_{ij}$, with $H=\sum_i Q_i$,
$$
   \|T_n\|^2\le 2K\langle T_{n+1},Hh\rangle+C E,\qquad
   M_*^2\le 2K M_* \sqrt{q E}/R+C E .
$$
It follows that $M_*=O(\sqrt E)$. Thus $\|\sum_i Q_i(\theta_i v_i^2 a_i)\|\le C K\sqrt E$ and pairing with $Hh$ costs at most $C K\sqrt q\, E/R=o(E)$. Restoring the $R^4$ and adding the bounds on $D_{ij}$ proves (4).

## 4. Recovering the stress test

Pair (4) with $(A_z-Z_z)h$ and use centering in $i$ for $Z_z h$, as in [the ball calculation](WILSON_GROWING_MOMENT_TEST.md#4-testing-the-ball). The two costs are $o(R^5 E)$ and $O(K R^4 E)$. After division by $R^5$ this gives
$$
       \sum_{ij} K_{ij}\langle Q_i(v_i a_i),a_j\rangle=o(E),
       \qquad K_{ij}=R^{-3}\sum_z\psi_{zi}p_{zj}.
$$
The diagonal vanishes. For $|d_{ij}|<R/2$ use $K_{ij}=d_{ij}\cdot\int\psi\nabla p+O(|d_{ij}|/R)$, and otherwise $|K_{ij}|\le CR$. On noncofacial pairs the inner product is
$$
             \mathbb E\big[v_i(z')^2+u_i(Q_j v_i)z'\big].
$$
The far pairs and the coefficient errors therefore cost $O(KN/R)+o(E)$ by (3). Combine the two orders at the leading coefficient on the other pairs. The first term costs $C N$ by $|v_i-v_j|\le C\delta_{ij}$, and the second costs $o(E)$ by (3) and Cauchy–Schwarz with $N$. On cofacial pairs removing $P_i(v_i a_i)$ costs $o(E)$ by the estimate after (6). The four choices of odd test now give
$$
              \sum_{i,j\sim i}\mathbb E\, d_{ij}\cdot(v_j-v_i)a_i a_j=o(E).
                                                                         \tag{7}
$$

In passing to [the stress formula](WILSON_CRITICAL_STRESS_TENSOR.md#2-a-cofacial-pair), the old uniform oscillation assumption on $J$ needs justification. Its spatial regularity is unchanged. For good pair exteriors there the centered correlation norm is at most $1/2$. For each entry $X$ of $J$ the conditional variance given the pair exterior is at most twice the sum of the two conditional mean squared resampling residuals under that pair law. Indeed on centered functions the sum of the two single-variable projections has norm at most $1+1/2$, by the correlation bound applied to the addition map from the two subspaces. Thus $X$ can be replaced by its pair mean in the color calculation with $o(E)$ total error. More explicitly, first replace the two residuals by the exterior coefficients times the normalized conditional triples as in that proof, using boundedness of $X$. The triples have uniformly bounded fourth moments by the cap integral and the variance normalization on good pairs. Conditional Cauchy–Schwarz bounds the error by the squared exterior coefficient masses times $C\sqrt{\operatorname{Var}_{ij} X}$. Off the exceptional fibers this variance bound uses (2). For the exceptional contribution the exterior coefficients are bounded by an absolute constant by conditional Bessel and $|h|\le1$. After Cauchy–Schwarz in the sum the cost is at most $C\sqrt{E V e^{-C_1 b}}=o(E)$. Restoring $X$ in a product of exterior coefficients is exact in expectation. The diagonal row cancellation in that proof only requires removing $\mathbb E X a_i P_i a_j$, which uses the same bound on $P_i(Xa_i)$ as in (6).

We can therefore integrate the spatial derivative in (7) and apply the sign in [the potential construction](WILSON_SCREENED_RIESZ_FIELD.md#3-many-lengths-in-a-single-test). The derivative of the block cutoff costs $o(E)$ by the count assumption, and replacing the spatial derivative inside a unit segment by its value at the endpoint costs $O(E/d)$. The resulting nonnegative sum of $\zeta_P H_P\operatorname{tr}G$ bounds $\sum_i\mathbb E m_i|c_i|^2$ up to a fixed factor as in [the sparse test](WILSON_SPARSE_WILSON_TESTS.md#4-testing-the-sign). For $a_i$ use $a_i=c_i\cdot\xi_i+o_{L^2}(\sqrt E)$ in the direct sum. Replacing $m_i$ by $P_i m_i$ in the square costs $o(E)$ by (2), conditional fourth moments of $\xi_i$ and $|c_i|\le1$. The fourth moments are uniform at all tilts by continuity on bounded intervals and the large-tilt cap estimate. Conditional orthogonality gives (1).

The proof uses the prior critical row and color arguments. It does not establish that a physical sequence satisfies the critical hypotheses.
