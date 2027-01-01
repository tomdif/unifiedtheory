# Shared temporal walls in the Wilson observation experiment

31 December 2026 (New York) · Conditional proof for review · [Patch criterion](WILSON_POSTERIOR_PATCHES.md) · [Response](WILSON_POSTERIOR_RESPONSE.md) · [Window](WILSON_POSTERIOR_WINDOW.md) · [Checks](scripts/check_wilson_posterior_walls.py) · [Record](data/wilson_posterior_walls.json)

## 1. A dimension-free integrated estimate

Use the [ordinary Wilson experiment](WILSON_POSTERIOR_RESPONSE.md#1-what-the-response-measures), time $N$, spatial periods $2N$, $S=(2N)^3$, all sectors, $8\mid N$, $m=N/2$, $b\asymp\log N$. Keep the coefficient $b$ fixed throughout each experiment. Write $X_j$ for the spatial cut at time $j$, $A_j$ for the entire step from $X_j$ to $X_{j+1}$ including its temporal links, and $Z_j$ for the sum of the two cuts in the lower temporal frame. Set
$$
 O_s=\sqrt s\, Z_0+G_0,\qquad P_s=\sqrt s\, Z_m+G_m
$$
with independent standard real Gaussian noises, independent of the ring. These are two measurements of the **same** field. For $N/4\le l\le m-1$ use the shared pair of walls $B_l=(X_{-l},X_{1+l})$ and the centered predictors
$$
 U_l(s)=\mathbb E[Z_0\mid O_s,B_l]-\mathbb E[Z_0\mid O_s],
 \qquad V(s)=\mathbb E[Z_0\mid O_s,P_s]-\mathbb E[Z_0\mid O_s].
$$
All $12S$ coordinates use the same two walls. The covariance in the [patch estimate](WILSON_POSTERIOR_PATCHES.md#2-what-is-measured-on-a-patch) after projection onto these common walls has conditional trace $\mathbb E[\|U_l(s)\|^2\mid O_s]$ whenever the walls are exterior to every patch.

Write $Q$ for the transfer in Perron units, $Y(t)=\log\operatorname{Tr}Q^t$ and $\Delta=Y(N/4)-Y(N)$. The following estimates require no gap. For $N/4\le l\le j\le m-1$,
$$
 \boxed{\begin{aligned}
  \int_0^b\mathbb E\|U_l(s)\|^2 ds &\le 4Y(l)-2Y(N),\\
  \int_0^b\mathbb E\|U_l(s)-U_j(s)\|^2 ds
                       &\le 32\Delta\, (j-l)/N .
 \end{aligned}}                                                     \tag{1}
$$
The second inequality discards the whole signal inside the common predictor at the farther pair of walls. If $Y(N/4)=O(1)$, the total is $O(1)$ uniformly in the mesh and moving the shared walls by $o(N)$ ticks changes the predictors by $o(1)$ in integrated mean square. Under spatial symmetry the same bounds for a deterministic orthogonal projection of rank $d$ have the additional factor $d/(12S)$.

Here is a limitation on subtraction. Put $I_*=I(X_0;X_m)$ in nats. Under $Y(N/4)=O(1)$ the integrals on $[0,b]$ satisfy
$$
 \boxed{\begin{aligned}
 \int\mathbb E\|U_{m-1}(s)\|^2ds &= 2I_*+O(\Delta/N),\\
 \int\mathbb E\|V(s)\|^2ds &= I_*+O(\Delta/N),\\
 \int\mathbb E\|U_{m-1}(s)-V(s)\|^2ds &= I_*+O(\Delta/N).
 \end{aligned}}                                                     \tag{2}
$$
Under the additional [window assumptions](WILSON_POSTERIOR_WINDOW.md#1-a-power-bound-on-the-response), including $128\mid N$, the same statements with $o(1)$ errors hold on
$$
       [s_-,s_+]=[\tfrac12 N^{-.734},\, b-(b/2)\sqrt{\log N/S}].
$$
Thus subtracting the prediction from the noisy opposite step still leaves half the integrated squared signal, up to vanishing additive error. All three quantities include the response to the full set of links.

By the [opposite-cut information bounds](WILSON_ANTIPODAL_INFORMATION.md#1-two-sided-estimates),
$$
     Y(N)\le I_*\le Y(N)-NY'(N)\le 2Y(N/2)-Y(N).
$$
The first inequality also follows by Jensen on the affinity $\langle v,Q^m v\rangle/\sqrt{z(N)}\le1/\sqrt{z(N)}$ and the last by convexity. A mesh upper limit of $.09830$ on either of the last two integrals of (2) suffices for eventual $z(N)-1\le .10330$ since $\log(1.10330)>.09830$. No estimate at this allowance follows from (1).

## 2. Gaussian information and conditional projections

For any record $B$ independent of the observation noise given the field, write $U_B(s)$ for the predictor defined as above with $B$ in place of $B_l$. Then
$$
      2 I(O_t;B)=\int_0^t\mathbb E\|U_B(s)\|^2\,ds,\qquad
        I(O_t;P_t)=\int_0^t\mathbb E\|V(s)\|^2\,ds .                \tag{3}
$$
For the first formula write $p_s(h)$ for the density of the output relative to standard Gaussian measure $d\gamma$. The Gaussian likelihood gives $2s\partial_s p_s=-(\Delta_h-h\cdot\nabla_h)p_s$ and $\nabla_h\log p_s=\sqrt s\,\mathbb E[Z_0\mid h]$. Thus the derivative of $\int p_s\log p_s\,d\gamma$ is $\mathbb E\|\mathbb E[Z_0\mid O_s]\|^2/2$ by Gaussian integration by parts. Apply this conditionally on $B$ and subtract the unconditional identity. At fixed mesh all input vectors are bounded, giving the needed exponential times polynomial majorants as in the [response identity](WILSON_POSTERIOR_RESPONSE.md#2-a-fixed-prior-identity). For the second formula apply the entropy derivative to the joint vector $(Z_0,Z_m)$ and subtract the two marginal derivatives. The two resulting squared predictor gains have equal expectation by the time shift by $m$. Both mutual informations vanish at zero.

Given $B_l$, the central strip containing $A_0$ and the opposite strip containing $A_m$ are independent. The same factorization makes $B_j$ conditionally independent of $(Z_0,O_s)$ given $B_l$ for $j\ge l$. Consequently
$$
       \mathbb E[U_l(s)\mid O_s,B_j]=U_j(s),\qquad
       \mathbb E[U_l(s)\mid O_s,P_s]=V(s).
$$
The norms of the differences integrate to differences of squared norms. In particular the second left side of (1) is exactly $2I(O_b;B_l\mid B_j)$. The conditional information is bounded by $I(A_0;B_l\mid B_j)$. Also $B_{m-1}=(X_{m+1},X_m)$, so its gain equals that of $A_m$ since the temporal links inside the opposite step add no information given its two cuts.

The deterministic projection statement in §1 follows before integration. The predictions and their differences transform as $Z_0$ under vertex gauges at time zero if the observation is rotated too. A central sign at a vertex in just one of two distinct edges kills off-edge moments. Independent left multiplication by a uniform quaternion makes each same-edge second moment scalar on its four coordinates. Spatial translations and permutations make all these scalars equal.

## 3. The cost of moving both walls

Use the [ring arc means and conditional information identities (D251)](../yang_mills_mass_gap/circle/plaquette_gap_20261211/physical/thermo/loss.md#1-exact-formulas-on-the-actual-ring)
$$
  H_t=\mathbb E\log Q^t(X_0,X_t),\qquad d_t=H_t-H_{t+1}\quad(1\le t<N).
$$
The sequence $d_t$ is nonincreasing. Indeed $d_t-d_{t+1}=I(X_0;X_t\mid X_{-1},X_{t+1})$ by cancellation of ring densities, with just one distinct conditioning cut for $t=N-2$. Also $d_{N-1}\ge0$ by the [relative entropy comparison (6)](WILSON_INTERIOR_CONTINUATION.md#3-entropy-of-the-marked-pair-relative-to-a-one-step-measure). For $T=N/8$, Jensen applied to $Q^T/Q^{N-T}$ at lag $T$ gives
$$
 H_T-H_{N-T}\le Y(2T)-Y(N)=\Delta,\qquad
             0\le d_l\le 8\Delta/N \quad(N/4\le l<N).
$$
For the last inequality sum the first $N/8$ differences starting at $T$. Further, diagonal Cauchy–Schwarz and Jensen in the ordinary cut marginal give
$$
       H_t-H_N\le Y(t)-Y(N).
$$

Cancel the unobserved arcs in the joint law of $A_0,B_l$ against its marginals. The two unobserved lengths are $l,l$, and the complementary arcs in the marginals have lengths $N-1,2l+1$. Hence
$$
        I(A_0;B_l)=Y(N)+2H_l-H_{N-1}-H_{2l+1}
                     \le 2Y(l)-Y(N).
$$
The difference at $l,j$ is at most $2(H_l-H_j)\le16(j-l)\Delta/N$. Use (3) and the conditional projection above to prove (1). At the opposite step cancellation also gives
$$
 \begin{aligned}
 I_*&=Y(N)+2H_m-2H_N,\\
 0\le I(A_0;A_m)-I_* &=2(d_{m-1}-d_{N-1})\le16\Delta/N.          \tag{4}
 \end{aligned}
$$
Thus working with full marked steps instead of their starting cuts costs only $O(1/N)$ information at fixed pressure bound.

## 4. Exact comparison at full strength by splitting the transfer

At $s=b$ we can reverse the roles of the cut and its observation. Append independent-noise observations $C_j$ of $Z_j$ at strength $b$ on **every** step. The law of all observations is invariant under independent vertex gauge transformations on their respective lower cuts. Indeed a gauge transformation of the field acts on the transported sum only by its lower frame, and the noises are isotropic. Apply fresh independent gauge rotations to each $C_j$. This leaves their joint law unchanged. The cut process also retains its law.

Write the raw kinetic step as $M(x)M(y)e^{b x\cdot y}$ with the spatial factors and normalization in $M$. Multiplication by the observation likelihood relative to standard Gaussian measure at $h$ cancels $e^{b x\cdot y}$ and leaves
$$
  M(x)M(y)e^{-3Sb}\exp(\sqrt b\, h\cdot(x+y)).
$$
The temporal links rotate the upper endpoint by vertex Haar measure. After the fresh rotation of the observation the two endpoint rotations are independent Haar. Thus the enlarged ring has the two alternating factors $A(h,x)A(h,y)$ at each step, with
$$
      A(h,x)=M(x)e^{-3Sb/2}\int \exp(\sqrt b\, h\cdot x^g)\,dg .
$$
The reference measures are cut Haar and standard Gaussian. In particular $Q=A^*A$. On the observations the new ring transfer is $A A^*$, with identical nonzero spectrum. The estimates of §3 apply here too. At a fixed mesh $A$ is bounded above and below by $\exp(\pm C(1+|h|))$ with an enlarged constant. This ensures Hilbert–Schmidt integrability, strictly positive kernels and finite logarithmic integrals for all the powers used there.

Given all the rotated observations, the cuts are conditionally independent, each with density proportional to its two adjacent factors. Data processing and (4) for this second transfer therefore give
$$
 I_*\le I((C_{-1},C_0);(C_{m-1},C_m))
                 \le I(C_0;C_m)+16\Delta/N.
$$
For the opposite direction return to the original experiment. There
$$
 I(C_0;C_m)=I(O_b;P_b)\le I(O_b;A_m)\le I(A_0;A_m)
                                     \le I_*+16\Delta/N .
$$
Only the observation marginal in the first equality is taken from the rotated experiment. The two chains prove (2) by (3) and conditional projection. No regularity of an effective observation potential or spectral gap enters.

## 5. Endpoint information loss for the full opposite step

Here and below assume $Y(N/4)=O(1)$. We give details since accurate prediction of a bounded statistic alone need not control information about a large record.

**Uniform information tails.** The joint law of $A_0,A_m$ is dominated by $K R_0\otimes R_m$ for probabilities $R_j$ and a bounded constant $K$. This is the [two-slab product comparison](WILSON_WALL_INFORMATION.md#2-a-product-comparison-valid-on-arbitrary-retained-histories). Indeed bound each missing kernel $Q^{m-1}(x,y)$ by the geometric mean of its two diagonal values. Multiply each Perron-normalized step measure by the two resulting square roots. Each mass is at most $z(m-1)$ by contraction of $Q$, so $K\le z(m-1)^2/z(N)$. These reference measures are gauge invariant. The domination persists under separate observation channels. For any such joint law $P$ write $p=dP/d(P_1\otimes P_2)$. Then
$$
       P(\log p>r)\le 2\sqrt K e^{-r/2},\qquad
       P(\log p<-r)\le e^{-r}\qquad(r\ge0).                       \tag{5}
$$
For the first bound at least one marginal density relative to its reference is below $\sqrt K e^{-r/2}$. For the second integrate against the product of the marginals. Thus replacing $p\log p$ by $p$ times the logarithm clipped to $[-M,M]$ costs $O(e^{-M/2})$ in the information integral by integrating tails. The clipped function is Lipschitz with constant at most $M+1$. In particular an $L^1$ difference $\delta$ between two such densities against a common product base costs $O(\delta\log(e/\delta))$ in information for small $\delta$.

**Recovering the square root of the conditional density.** Put $\epsilon(t)=\mathbb E\|\Psi(X_0)-\mathbb E[\Psi(X_0)\mid O_t]\|^2$, using the unit row $\Psi$ of the [response experiment](WILSON_POSTERIOR_RESPONSE.md). The opposite cut $X_m$ given $X_0$ has density $\Psi(X_0)^2$ relative to $\nu$, the cut marginal. Denote by $p_1$ its density given $(A_0,O_t)$, and by $p_0$ its density given $O_t$. Use $\|\cdot\|_1$ in $\nu$. The observation adds nothing given $A_0$. By (4), Pinsker and Jensen,
$$
      \mathbb E\|p_1-\Psi(X_0)^2\|_1
                \le \sqrt{2I(A_0;X_m\mid X_0)}=O(N^{-1/2}).
$$
For $g=\mathbb E[\Psi(X_0)\mid O_t]$ the unit norm of $\Psi$ gives
$\mathbb E\|\Psi(X_0)^2-g^2\|_1\le 2\sqrt{\epsilon(t)}$.
Since $p_0$ is the conditional average of $p_1$ given $O_t$,
$$
   \mathbb E\|p_1-p_0\|_1\le 2\mathbb E\|p_1-g^2\|_1
                 \le C(N^{-1/2}+\sqrt{\epsilon(t)})=: \delta_t .
$$
Apply (5) to both likelihoods on the base $\mathcal L(A_0,O_t)\otimes\nu$, lifting the smaller record without changing its information integral. We get $I(A_0;X_m\mid O_t)\le C\delta_t\log(e/\delta_t)$ when $\delta_t$ is small. The rest of the opposite step costs at most $I(A_0;A_m\mid X_m)\le 16\Delta/N$ even after conditioning on $O_t$, by the chain rule and conditional independence of the noise. Thus
$$
              I(A_0;A_m\mid O_t)\le C\delta_t\log(e/\delta_t).      \tag{6}
$$
The same estimate holds with the two marked steps exchanged. Replacing $A_0$ by $O_t$ in $I(A_0;A_m)$ costs the left side of (6), and then replacing $A_m$ by $P_t$ costs at most its reflected counterpart by conditional data processing.

At $t=s_+$ the [endpoint estimate (8a)](WILSON_POSTERIOR_RESPONSE.md#4-recovering-the-bounded-feature-under-the-ordinary-law) gives $\epsilon(t)=O(N^{-(1-\sqrt3/2)^2})$, sufficient for $o(1)$ losses.

## 6. Removing the initial interval for an entire record

Use the stronger hypotheses of the [initial window](WILSON_POSTERIOR_WINDOW.md#1-a-power-bound-on-the-response), and let $\eta=N^{-.0001875+o(1)}$ be its upper bound on explained variance for arbitrary gauge-invariant features of norm at most one. We prove $I(O_{s_-};A_m)=o(1)$. The same argument works for any $B_l$ above, using the two-slab product comparison with the two free gaps of length $l$ and $K\le z(l)^2/z(N)$.

Write $A=A_0$, $B=A_m$ and $P_{AB}\le K R_A\otimes R_B$ as above. Use $w_A=dP_A/dR_A$ and the $L^2(R_B)$-valued feature $F(A)=dP(B\mid A)/dR_B$. Its squared norm is at most $K/w_A$ since its integral is one. Both $w_A$ and $F$ are invariant under gauge transformations of the original field. The latter assertion follows because the conditional law of the remote record involves the first step only through the endpoints in separately gauge-invariant gap kernels. Restrict $F$ to $w_A\ge\delta$ and apply the window bound to this feature divided by $\sqrt{K/\delta}$. The omitted event has probability at most $\delta$. Hence
$$
 \left\|P_{O_{s_-},B}-P_{O_{s_-}}\otimes P_B\right\|_1
     \le 2\delta+\sqrt{K\eta/\delta}.
$$
Here the left side is the full $L^1$ distance, using the conditional density relative to $R_B$ and averaging over the observation. The estimate on the discarded part uses its $L^1$ norm of one at each field. Taking $\delta=\eta^{1/3}$ and using (5) against the constant likelihood one proves the claim. By data processing it also applies to $I(O_{s_-};P_{s_-})$. This proves (2) on the interior interval with vanishing errors.

Equation (2) bounds the total information at fixed reference. The bound can exceed the trace allowance. The missing estimate concerns its magnitude on the actual Wilson measure.

## 7. Replay

~~~sh
OPENBLAS_NUM_THREADS=1 VECLIB_MAXIMUM_THREADS=1 python3 -B -W error scripts/check_wilson_posterior_walls.py | diff -u data/wilson_posterior_walls.json -
~~~

The script tests finite positive transfers, the arc identities, Gaussian information derivatives by quadrature, and the threshold inequality by exact rational arithmetic. These tests do not estimate the Wilson information.
