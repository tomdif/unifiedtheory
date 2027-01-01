# A weaker physical test allowing joint changes on two links

28 December 2026 · Conditional proof for review · [Original test](WILSON_BALL_RESPONSE_CRITERION.md) · [Mixed differences](WILSON_BALL_MIXED_DIFFERENCES.md) · [Controls](scripts/wilson_shell_resampling_checks.py)

## 1. A local inequality that would suffice

Use the geometry, remaining assumptions, and single-link and cube variances $E_i,V$ of [the ball test](WILSON_BALL_RESPONSE_CRITERION.md#1-experiment-and-statement). On the **same** patch of touching links $F$ let $p_i$ denote the endpoint average of the quadratic ball as there. Use ordered pairs of distinct links in $F$, excluding pairs on one plaquette and consecutive collinear links. Let $d_{ij}$ be midpoint distance in ticks. Define
$$
       \mathcal N(h)=R^2\sum_{(i,j)} p_i\min(d_{ij}^2,R^2)
                                          \|Q_iQ_jh\|^2 .
$$
Each squared term is a quarter of the [mean square alternating difference](WILSON_BALL_MIXED_DIFFERENCES.md#3-what-the-cost-measures) from two conditional draws on each link. Thus the statistic can be evaluated with the patch and its original collar. No extra physical volume is required.

For some fixed $\alpha>0$ and $0<K<2I=\pi^2/3$, it suffices to prove
$$
 \boxed{\displaystyle
    \sup_{\rm mixtures}
    \{\bar D_0+\alpha\bar V-\tfrac{3}{40}\bar{\mathcal N}
                          -K R^6\max_{i\in F}\bar E_i\}\to0 .}       \tag{1}
$$
Here $D_0$ is the original zero-floor response. Use the same finite public mixtures of real readings bounded in absolute value by one and the same mesh-first limits. One may replace $D_0$ by any larger response $D_\eta$ if available. One may drop $\alpha V$ under [the separate qualitative estimate](WILSON_BALL_RESPONSE_CRITERION.md#5-a-version-with-no-update-floor). The conditional mass bound is still
$$
           m_{\rm selected}\ge \frac1a\sqrt{\frac83(1-K/(2I))}.
$$
At fixed $K$ this test allows the original upper bound to fail by a specified nonnegative cost for joint changes. The cost is zero on a reading that is a sum of functions of individual plaquettes. Whether (1) holds on the physical Wilson sequence is open.

## 2. An explicit constant for the overlap loss

We prove that $\gamma=3/10$ is permitted in [the mixed difference estimate](WILSON_BALL_MIXED_DIFFERENCES.md#1-the-cost-discarded-in-the-overlap-inequality). For the continuum autocorrelation $G(s)=\int p(x)p(x-se_1)\,dx$, we claim
$$
       G(0)-G(s)\ge (1-32/(15\pi)) I\,\min(s^2,1)
                           \qquad (s\ge0).                          \tag{2}
$$
Slice transverse to $e_1$. At coordinate $y\in\mathbb R^3$, $|y|<1$, put $a_y=(1-|y|^2)^{1/2}$. On this line the profile is $(a_y^2-x^2)_+$. Write $b=a_y$. For $0\le s\le2b$ integrating the product on the overlap gives
$$
      G_b(s)=\frac{(2b-s)^3(4b^2+6bs+s^2)}{30}
            =\frac{16b^5}{15}-\frac{4b^3s^2}3+\frac{2b^2s^3}3-\frac{s^5}{30}.
$$
Hence the loss is at least $4b^3s^2/3-2b^2s^3/3$, also valid beyond $2b$ where the right side is nonpositive. The integrals over $y$ of $4b^3/3$ and $2b^2/3$ are $I$ and $16\pi/45$. This proves (2) through $s=1$. Each $G_b$ is nonincreasing by writing the factors as superpositions of indicators of centered intervals and using overlap length. This proves the rest.

The coefficient in (2) exceeds $.31$ using $\pi>3.1$. At nonzero macroscopic separation the discarded discrete overlap $a_{ij}/R^4$ in the mixed difference estimate converges to $G(0)-G(s)$ along convergent rescaled separations, including endpoint averaging and the $1+O(R^{-2})$ directional correction. Beyond support the loss tends to $G(0)=I/2$. At diverging submacroscopic distance the ratio to $IR^2 d_{ij}^2$ tends to one. At bounded distance the limiting ratio for allowed parallel pairs is at least $1/2$, and for perpendicular ones at least $2/3$. Thus uniformly for sufficiently large $R$,
$$
        a_{ij}\ge .31\,I R^2 \min(d_{ij}^2,R^2).
$$
Since $S/R^4\to I$, one may use $3/10$ after normalization.

## 3. From joint changes to a gap estimate

Use $B=R^2\sum Q_i$, $S=\sum_xp(x/R)$, $W=S\langle h,Bh\rangle$, $X_p=\sum_z\|A_z h\|^2$, $D=\sum_z D_{0,z}$ and $M=I/2$. Retain the loss **before** dividing by the energy, so no restriction on the ratio $q$ is needed. Each included pair occurs with summed weight at most $S$ in the local statistics since $p_i\ge0$. Therefore for sufficiently fine mesh
$$
\begin{aligned}
 3W-4D+\tfrac3{10}\sum_z\mathcal N_z(h)
   &\le X_p+\tfrac3{10} R^2 S N_R(h)\\
   &\le R^4\big((M+o(1))\|Bh\|^2+(I+o(1))\langle h,Bh\rangle\big).
\end{aligned}                                                       \tag{3}
$$
The first inequality uses the [spectral remainder](WILSON_BALL_BOUNDARY_LAW.md#2-recovering-the-mixed-form). The second uses §2 and the directional square estimate, absorbing the collinear error in $o(1)\langle h,Bh\rangle$ inside the parentheses.

Apply finite minimax, symmetry and [conditional transport](WILSON_BALL_RESPONSE_CRITERION.md#2-moving-the-test-to-all-translates) to (1). For each mesh the new term is bounded, possibly by a quantity growing with the mesh. The **positive part** of the conditional deficit is still bounded by $1+\alpha$ independently of it, because the new term is subtracted. Each $Q_iQ_j$ commutes with multiplication by functions of the outside collar, so cutting to positive conditional deficit and conditioning on extra exterior information work unchanged. On an ambient torus with $n$ sites this gives
$$
 4D+4\alpha\sum_z V_z(h)-\tfrac3{10}\sum_z\mathcal N_z(h)
                \le K R^4\langle h,Bh\rangle+n\,o(1) .
$$
Insert this in (3). The mixed costs cancel, giving [the original estimate (6)](WILSON_BALL_RESPONSE_CRITERION.md#3-summing-the-translated-operators) with $\alpha$ in the variance term. The original removal of the stationary part and physical transfer now apply.

The [nested bare readings](WILSON_BARE_BALL_PAIRS.md) still force the lower threshold $2I$ in their own regime. For contained centers the total mixed correction is at most $R^2 S N_R(h)=o(W)$ by the critical ratios and (3) with the global loss retained. Thus the relaxation in (1) specifically allows additional interactions beyond the behavior exhibited on those small boxes.

## 4. Both improvements in one experiment

In fact the [fixed floor and coefficient](WILSON_BALL_FLOOR_GAIN.md#3-a-rational-witness-without-a-limiting-floor) can be used **together** with the joint-change allowance. In the original patch geometry a sufficient estimate is
$$
 \boxed{\displaystyle
 \sup_{\rm mixtures}
 \{\bar D_{1/512}+\alpha\bar V-\tfrac3{40}\bar{\mathcal N}
                 -1.017\,(\pi^2/3)R^6\max_i\bar E_i\}\longrightarrow0.} \tag{4}
$$
Under the same other hypotheses this gives $m_{\rm selected}\ge1/(\sqrt{3000}\,a)$. As before $\alpha$ can be any fixed positive number, or zero with the separate qualitative estimate. The input (4) remains open.

For proof take exactly $v=p/2+b\chi f$ in the fixed-floor calculation. Both $p$ and $\chi f$ are nonnegative and even and nonincreasing in the absolute value of each individual coordinate with the others fixed. Their cross correlation is maximized at zero. Indeed reset the displacement to zero one component at a time, applying the interval overlap argument to one-dimensional slices with all transverse variables fixed. Thus the loss of autocorrelation for $v$ at any displacement is at least a quarter that for $p$. This implies $L(v,v)\ge I/4$ by taking the small-displacement limit and using symmetry.

In §2 use the overlap coefficients computed for $v$. At macroscopic distances the preceding loss gives at least a quarter of (2), including along arbitrary displacement directions. At smaller distances the proof with bounded or increasing offsets is unchanged with $L(v,v)$ replacing $I$. Hence the translated bound on $X_v$ has the additional subtraction $(3/40)R^2 S N_R(h)$, where $S$ still uses $p$ and $3/40<.31/4$. The [two-square estimate (4)](WILSON_PROFILE_DUALITY.md#2-two-squares-and-the-overlap-comparison) therefore holds with $\sum_z(D_{C,z}-\tfrac3{40}\mathcal N_z)$ on the left. Apply the same transport and summation, then use the fixed-floor margin. Neither (1) nor (4) is inferred from an empirical average over a sample of readings.

## 5. Restrictions on a possible violation

Assume $\beta=o(R^2)$ on the physical sequence. In both (1) and (4) it suffices to treat interior-gauge-invariant readings. Indeed let $P_G$ average over gauge transformations at the interior vertices. Each $Q_i$ commutes with $P_G$ by invariance of the law and equivariance of the conditional expectation. All terms split orthogonally between $P_G h$ and $(1-P_G)h$ before taking the maximum over links. Thus projection decreases both $\mathcal N$ and every $E_i$, while the loss on $D_\eta+\alpha V$ is at most $(1+\alpha)\|(1-P_G)h\|^2$. For a mixture with positive deficit,
$$
 R^6\max_i\bar E_i\le (1+\alpha)/K,\qquad
 \bar{\mathcal N}\le 40(1+\alpha)/3 .
$$
The [star estimate](WILSON_LINK_RESOLVENT_COMPARISON.md#5-removing-gauge-charges-from-the-physical-test) bounds the mean squared projection loss by $(1+16\beta)|F|\max_i\bar E_i=o(1)$. This proves the restriction. In particular an attempted disproof must survive gauge averaging and the joint-change charge simultaneously.

For comparison the combined test (4) cannot hold uniformly on the [nested bare cubes](WILSON_BARE_BALL_PAIRS.md) under the hypotheses of that example. More generally its coefficient must be at least $4\Phi_C(v)$ there. Use the truncated operators and the outer readings of that proof. By the summed lower estimate in §4, the total of $D_{C,z}-3\mathcal N_z/40$ divided by $R^4\langle h,Bh\rangle$ has lower limit at least $\Phi_C(v)$ since $q\to0$. Omitting noncontained centers costs at most their $D_{C,z}$, bounded in sum by a constant times $R^6$ times the sum of one-link energies in the boundary strip. This is negligible by the same strip calculation. On the contained centers, public mixtures, collar conditioning and symmetric common weights as in [the bare comparison](WILSON_BARE_BALL_PAIRS.md#4-consequences-for-local-tests) give an upper limit at most $K/4$. At fixed outer ratio the number of centers is $O(R^4)$ with a ratio-dependent constant and the normalized additive errors vanish before increasing that ratio. This proves the claim. Since the witness gives $4\Phi_C(v)>1.01716\,\pi^2/3$, coefficient (4) is excluded there even with the joint-change allowance. This is a small-box obstruction only.
