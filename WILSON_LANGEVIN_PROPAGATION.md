# Diffusion on an intermediate Wilson field with only averaged spatial locality

27 December 2026 (New York) · Finite comparison for review · [Projection counterpart](WILSON_HEAT_PROPAGATION.md) · [Hodge calculation](WILSON_SCALAR_FLOW.md#2-a-weighted-resolvent-estimate-without-a-one-form-gap) · [Interface criterion](WILSON_LANGEVIN_INTERFACES.md)

## 1. Hypotheses and bound

Let $\nu$ be the law of the blocked field $Y$ on an $r^4$ cube at level $h$ of [the strip comparison](WILSON_BLOCKED_LOOP_READINGS.md), $N>h$. Put $n=4r^4$, $M=(S^3)^n$ with the unit product metric, $d\nu=e^{-V}d\sigma$ for product probability Haar $\sigma$. We need only the following two properties, here stated also for general mixtures. Constants can depend on the base and calendar bounds. Use $b=1+B+\log D_h\le C\log(2r)$.

1. Given the predictors $Q_i$, the $Y_i$ are independent with densities proportional to $\exp(\kappa_i Q_i\cdot Y_i)$, $0\le\kappa_i\le C b$. One may include random concentrations in the conditioning. No independence is required of the predictors.
2. For distinct links with starting sites at periodic maximum distance $d(i,j)$,
$$
             \mathbb E_\nu\|(\nabla^2 V)_{ij}\|
                      \le C b^C \exp(-c\,d(i,j)/b^{80}).            \tag{1}
$$
In the sampled history the first assertion is the final forward noise. For the second, the mixed derivative is minus the conditional covariance of the two noise scores given $Y$. Apply [the argument for the augmented scores before V16](../yang_mills_mass_gap/circle/plaquette_gap_20261211/physical/transfer/volume.md#3-a-score-covariance-bound-for-the-actual-kernel) with V14 including tags, at the one step $h+1\to h$. These are the actual scores of the noise conditional on the previous links **and tags**. The diagonal derivative also includes the mean single-link log Hessian.

For smooth real $f,g$ with values in $[-1,1]$, depending on two lists of links at circular time distance at least $r/8$, assume
$$
                    |\nabla f|^2,|\nabla g|^2\le C_0 n b^2
                                \quad\text{pointwise}.             \tag{2}
$$
We specify below why this restriction is harmless for the fine tests. Take
$$
 \begin{gathered}
       1\le u\le\log r,\qquad R=\lceil C_1 b^{80}\log(2r)\rceil,
                \qquad A=C_2 b^2 R^6,\\
             \theta=16u/r,\qquad t=2u/(A\theta^2).
 \end{gathered}
$$
Use sufficiently large fixed constants $C_1,C_2$ and sufficiently large $r$ so $\theta R\le1$. Let $S_v$ be the symmetric Markov semigroup with nonnegative scalar generator $L=d^*d$ in $L^2(\nu)$. Then
$$
 \boxed{\displaystyle
 |\operatorname{Cov}_\nu(f,g)|
   \le 8e^{-u}
           +\sqrt{\operatorname{Var}_\nu(S_{t/2} f)
                        \operatorname{Var}_\nu(S_{t/2} g)} .}       \tag{3}
$$
No lower bound on the one-form spectrum or pinned conditional gap enters (3). The time $t$ is in link diffusion units.

## 2. Why an averaged error can be used here

The density is strictly positive and smooth by differentiation of the compact mixture. The log Hessian is the mean component log Hessian plus the conditional covariance matrix of all component scores. Each score has norm at most $Cb$ and the component Hessian is link diagonal with blocks of norm at most $Cb$. Therefore
$$
     \|(\nabla^2 V)_{ij}\|\le C b^2,\qquad
         \operatorname{Ric}+\nabla^2 V\succeq -K I,\quad
                          K=C_3 n b^2\ge1 .                      \tag{4}
$$
The second bound grows with the whole volume. We will use it only over time at most $K^{-1}$.

For $\Gamma(f)=|\nabla f|^2$, the weighted Bochner identity and (4) give
$$
                  \Gamma(S_v f)\le e^{2Kv} S_v\Gamma(f).
$$
Indeed differentiate $S_a\Gamma(S_{v-a}f)$ in $a$ to get twice $S_a$ applied to the sum of squared covariant Hessian and weighted Ricci on the gradient. Multiply by $e^{2Ka}$ and integrate. The variance identity gives
$$
   S_v(f^2)-(S_v f)^2
     =2\int_0^v S_a\Gamma(S_{v-a}f)\,da
     \ge (1-e^{-2Kv})\Gamma(S_v f)/K.
$$
For $v\le1/K$ use (2) in the first estimate. For $v\ge1/K$ use the second estimate over the last $1/K$ units, with the earlier function bounded by one. Uniformly for all $v\ge0$,
$$
                    |\nabla S_v f|^2\le C_4 n b^2,                \tag{5}
$$
and likewise for $g$. The bound also applies to gradients after centering. In particular it costs only a polynomial to multiply a rare Hessian entry by the heat gradients for any length of time.

## 3. A weighted heat identity

Use $h_v=S_v(f-\nu f)$, $\alpha=dh_v$, $w_i=\sinh(\theta d_t(i,U))$ using the circular time distance from the supporting list $U$ of $f$. Write
$$
     W=\sum_i w_i^2\|\alpha_i\|_2^2,\qquad
     \mathcal E=\|\alpha\|_2^2 .
$$
On one-forms let $\mathcal L=dd^*+d^*d$. It is nonnegative and $\mathcal Ld=dL$. In the weighted Weitzenböck formula the connection Laplacian on the product and the Ricci endomorphism commute with the diagonal weights. Only the potential Hessian mixes different factors. Thus
$$
  W'=-2\langle w\alpha,\mathcal L w\alpha\rangle
       -\sum_{ij}(w_i-w_j)^2
          \int\langle\alpha_i,(\nabla^2 V)_{ij}\alpha_j\rangle\,d\nu .
$$
For $d(i,j)\le R$, bound $(w_i-w_j)^2$ by $4\theta^2 R^2(1+w_i^2)$ and the same with $j$, by the hyperbolic addition formula. Use the first part of (4), the arithmetic-geometric mean bound and at most $C R^4$ neighbors in each row. These terms cost $A\theta^2(W+\mathcal E)$. For $d(i,j)>R$ take $C_1$ so large that (1) is at most $r^{-80}$. By (5) their sum in absolute value is at most
$$
       C_5 n^3 b^2 e^{\theta r} r^{-80}\le r^{-40}.
$$
Here $e^{\theta r}\le r^{16}$. In particular there was no pointwise localization assumption for the potential. We obtain $W(0)=0$ and
$$
         W'\le A\theta^2(W+\mathcal E)+r^{-40}.
$$
Integrate the differential inequality and use $2\mathcal E=-\partial_v\|h_v\|_2^2$. At $a=t/2$,
$$
       \int_0^a(W+\mathcal E)\,dv\le
             \tfrac12 e^{A\theta^2 a}(\operatorname{Var} f+r^{-40}a^2)
                                          \le e^u.
$$
The last inequality uses $a\le r^2$. The same bound holds for $g$ with the weights for its own support. At each link the product of the two corresponding $\cosh$ factors is at least $e^{\theta r/8}/4=e^{2u}/4$. Integrate the time derivative of the inner product of the two centered heat evolutions through $a$, and apply Cauchy–Schwarz to the weighted gradients in time, link and field. The difference of the two inner products costs at most $8e^{-u}$. Estimate the terminal inner product by its two norms. This proves (3).

## 4. Arbitrary decisions of the fine fields

Use the true kernels for the four quotient cuts in [the posterior comparison (3)](WILSON_BLOCKED_LOOP_READINGS.md#2-recovering-the-fine-quotient-records). Apply the first two to an arbitrary bounded test of the first two cuts and the other two to its translate. Call the resulting real functions $f,g$. They satisfy (2) even for a discontinuous test chosen afresh on each fine mesh.

Indeed conditional on the finer variables, tags and predictors through the last step, the law of an output strip is its product noise. In the conditional expectation of a bounded function of the fine cut, differentiation in an observed link gives its conditional covariance with that link's noise score. This has norm at most $2Cb$. The same computation works with a bounded function depending parametrically on an independent output of the other simulation. Conditional **quotient** laws can be taken in this smooth version when integrated against bounded functions. The compact symmetry averaging of [the strip proof §3](WILSON_BLOCKED_LOOP_READINGS.md#3-which-symmetries-can-be-erased-on-a-strip) preserves the bound. Alternatively use equality of continuous versions on a full support measure. The functions are invariant under vertex gauges and the global electric seams, and the separation is at least $r/8$.

In particular (3) controls the covariance in the fine test up to an additional $O(r^{-10})$ by the joint TV comparison. The averaging to produce smooth functions does not require continuity of conditional probabilities of the fine measurements as the mesh varies.
