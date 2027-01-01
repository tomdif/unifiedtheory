# Removing the endpoint cost in the Wilson slice comparison

31 December 2026 (New York) · Proof for review · [Progress](WILSON_MASS_GAP_PROGRESS.md) · [Fixed slices](WILSON_FIXED_SLICE_MARGINALS.md) · [Repeated steps](WILSON_REPEATED_STEPS.md) · [New thresholds](WILSON_JOINT_SHIFT_MOMENTS.md) · [Balanced weak step](WILSON_BALANCED_WEAK_STEP.md) · [Checks](scripts/check_wilson_slice_mixtures.py) · [Record](data/wilson_slice_mixtures.json) · [Lean](UnifiedTheory/Audit/WilsonSliceMixtures.lean)

## 1. An exact test with an entropy bound throughout the interval

Take even $N\ge6$, spatial sides $2N$, $S=(2N)^3$, $m=N/2$ and $a=m-1$ in the periodic $SU(2)$ Wilson model. Use the ordinary positive transfer $Q$ in Perron units, all electric sectors and the half-trace convention for the coefficient $b$. Write $z(t)=\operatorname{Tr}Q^t$, $Y(t)=\log z(t)$, $q_i$ for its positive eigenvalues, and
$$
    \mu_t(dx)=Q^t(x,x)\,dx/z(t),\qquad p_i(t)=q_i^t/z(t).
$$
Here $dx$ is probability Haar on a complete spatial slice. The ordinary slice measures below require only ordinary probability laws.

Fix $k\ge2$. On each of the time rings $jN$, $j=1,k$, use coefficient $g$ instead of $b$ for the temporal plaquettes in $d=2$ or $3$ directions on every $m$-th step, as in the [repeated experiment](WILSON_REPEATED_STEPS.md#1-two-means-at-the-same-coefficient). Keep the first direction at $b$ if $d=2$. Select the law of least relative entropy to this modified Wilson law subject to one requirement. The $4j$ cut endpoints of the marked steps must each have the **same marginal** $\nu$ in the segment
$$
             \mathcal C=\{(1-\theta)\mu_N+\theta\mu_{kN}:
                                                0\le\theta\le1\}.
$$
Optimize separately on each ring. Their maximizing values of $\theta$ may differ. There is no constraint on the joint law beyond its individual marginals. Denote the mean varied half-traces by $\widetilde M_j(g)$, suppressing the dependence of the short law on the chosen comparison $k$.

Put $e_N=\sum_i p_i(N)(-\log q_i)$ and $H_N=-\sum_i p_i(N)\log p_i(N)$. For every subinterval $[r,s]\subseteq[0,b]$ we have
$$
 \boxed{\displaystyle
   2dS\left|\int_r^s(\widetilde M_1-\widetilde M_k)\,dg\right|
    \le Y(N-2)+(N-2)e_N
    = H_N+D(p(N)\Vert p(N-2)).}                                   \tag{1}
$$
Here $D$ denotes relative entropy using natural logarithms. At bounded $Y(N/2)$ the right side is $H_N+O(N^{-2})=O(1)$, uniformly in $k$. In particular the signed integral is $O(N^{-3})$.

At full strength there is **no marginal penalty**. For $E_k=Y(N)-Y(kN)/k$,
$$
 \boxed{\displaystyle
      E_k=2dS\int_0^b(\widetilde M_1-\widetilde M_k)\,dg+R_k .}       \tag{2}
$$
Here $R_k=0$ for $d=3$ and $0\le R_k=o(N^{-l})$ for every fixed $l$ at $d=2$, $b\asymp\log N$. This keeps the inverse-volume control of the [fixed-slice calculation](WILSON_FIXED_SLICE_MARGINALS.md) while recovering the same total as the original unrestricted experiment, up to the stated lower-end correction.

For the three-direction mixture the [weak-step estimate](WILSON_SLICE_COVARIANCE.md) removes an initial interval from (2), with four ranges depending on the available inputs.

## 2. Optimization over the segment

Use $A=Q^a$ and $B=B_g=T_g/\ell$, where $T_g$ is the modified one-step transfer and $\ell$ is the ordinary Perron root. In particular $B_b=Q$. At a fixed marginal $\nu$ with continuous positive density $\omega$, let
$$
   L_j(g,\nu)=\inf_u\left\{
     j^{-1}\log\operatorname{Tr}(A V_u B V_u)^{2j}
                            -4\int u\,d\nu\right\},
     \qquad V_u f=e^u f .
$$
The infimum uses continuous real functions and the power is inside the trace. Define $F_j(g)=\max_{\nu\in\mathcal C} L_j(g,\nu)$ and $D_k(g)=F_1(g)-F_k(g)$.

By the [fixed-marginal proof](WILSON_FIXED_SLICE_MARGINALS.md#2-constrained-free-energy-and-the-common-multiplier), $jL_j$ equals the maximum of expected log weight minus relative entropy to product Haar on the cuts. Equivalently one may use the full lattice and include the ordinary Perron normalization. Each cut multiplier is the same on a given ring. The formula as an infimum of continuous affine functions of $\nu$ makes $L_j$ upper semicontinuous, so the maximum on the compact segment is attained. The admissible set of full field probabilities is convex. Strict concavity of negative relative entropy gives a unique optimizing law, even when the segment degenerates.

For fixed $\nu$ power-sum monotonicity gives $L_1(g,\nu)\ge L_k(g,\nu)$. Maximizing preserves this order, hence $D_k(g)\ge0$. On the full field the feasible set is independent of $g$ and the log weight is affine in $g$. The optimizers vary weakly continuously. In fact the field space is compact, the constraints are weakly closed, entropy is lower semicontinuous and the values are Lipschitz by boundedness of the varied action. Any subsequential weak limit must therefore maximize at the limiting coupling. Uniqueness identifies it. Bounding an increment by the old and new optimizing laws gives
$$
           F_j'(g)=2dS\,\widetilde M_j(g),\qquad
      D_k'(g)=2dS(\widetilde M_1(g)-\widetilde M_k(g)).             \tag{3}
$$
This also covers an optimizer moving onto or off an endpoint of the segment. The individual means are nondecreasing by convexity of $F_j$.

At $b$ both ordinary laws are admissible. Each achieves its unconstrained log partition in Perron units. Thus $D_k(b)=E_k$ exactly. At $g=0$, $d=3$, the changed step has rank one. For each $\nu$ the trace formula for $L_j$ is independent of $j$ after taking the normalized log, so $D_k(0)=0$. For $d=2$ apply the [pointwise chain bounds](WILSON_FIXED_SLICE_MARGINALS.md#5-the-lower-endpoint-and-the-numerical-target) to each fixed $\nu$ before maximizing. With $n=2N$ and $\delta=9b^{3/2}\exp[-(n-2)/(4000b)]$, for $\delta<1$ they give
$$
         0\le D_k(0)\le 2n^2\log\frac{1+\delta}{1-\delta}.
$$
This proves (2) with $R_k=D_k(0)$. The lower cutoff $N^{-3/2}/b$ still costs only $O(1/b)$ in (2) for $d=2$. The [matching estimate](WILSON_SEAM_ENDPOINTS.md#2-four-matchings-when-one-direction-stays-at-full-strength) conditions on the slices on either side of a marked step, so the cut multipliers cancel in its conditional law.

## 3. Keeping the information between two pairs

Take $\nu$ maximizing the **short** objective at $g$. Then
$$
           D_k(g)\le L_1(g,\nu)-L_k(g,\nu).
$$
For a coupling $\xi$ of $\nu$ with itself and an edge kernel $K$ set
$$
 \bar K(x,y)=\frac{K(x,y)}{\sqrt{\omega(x)\omega(y)}},\quad
 J_K(\xi)=\mathbb E_\xi\log\bar K-D(\xi\Vert\nu^{\otimes2}),
 \qquad \Phi_K(\nu)=\max_{\xi}J_K(\xi).
$$
Write $\eta,\sigma$ for the joint laws on a marked $B$ edge and an ordinary $A$ edge in the short optimizer. Symmetry gives the same laws on the two copies of each edge. Split the four cuts into their two disjoint $B$ pairs. The entropy chain rule gives the exact expression
$$
       L_1(g,\nu)=2J_B(\eta)+2\mathbb E_\sigma\log\bar A-I,
$$
where $I$ is the mutual information between the two pairs. One endpoint of each pair forms an $A$ edge. Projection to these endpoints gives $I\ge D(\sigma\Vert\nu^{\otimes2})$. Consequently
$$
 \begin{aligned}
       L_1(g,\nu)&\le2J_B(\eta)+Y(2a)
               -D\left(\sigma\ \middle\Vert\
                        A(x,y)^2\,dx\,dy/z(2a)\right).
 \end{aligned}                                                     \tag{4}
$$
Indeed $\bar A^2\,d\nu\,d\nu=A(x,y)^2\,dx\,dy$, whose total mass is $\operatorname{Tr}Q^{2a}$. Keeping $I$ is what replaces a diagonal estimate at $a$ by a trace at $2a$.

For the long ring use [the open chain argument](WILSON_FIXED_SLICE_MARGINALS.md#3-the-interior-comparison). On a ring of $l k$ periods start with $\nu$ and use the conditionals of $\eta$ and a maximizer of $\Phi_A(\nu)$ on alternating edges, omitting the last ordinary transition. All cuts have law $\nu$. The missing log weight is bounded below at the fixed mesh. Divide the variational bound by $lk$, use $L_k\ge L_{lk}$ at the same $\nu$, and send $l$ to infinity. This proves
$$
        L_k(g,\nu)\ge2J_B(\eta)+2\Phi_A(\nu),\qquad
      0\le D_k(g)\le Y(2a)-2\Phi_A(\nu).                           \tag{5}
$$
One may subtract the divergence in (4) from this upper bound. The maximizing pair used in the chain exists by the positive continuous two-variable argument below.

## 4. A pair inequality and the thermal entropy

For a symmetric continuous strictly positive kernel $K$ that is positive in operator order,
$$
   \Phi_K(\nu)=\inf_u\left\{\log\|V_u K V_u\|_{\rm op}
                                         -2\int u\,d\nu\right\}.   \tag{6}
$$
To prove it, first replace the norm by the quadratic form on the unit vector $\sqrt\omega$. Its value is the integral of $\bar K e^{u(x)+u(y)}$ against $\nu^{\otimes2}$. The entropy variational identity gives an upper bound on $\Phi_K(\nu)$ for each $u$. A minimizing potential enforcing the two marginals exists by the [coordinate minimization proof](WILSON_FIXED_SLICE_MARGINALS.md#2-constrained-free-energy-and-the-common-multiplier) with two variables. Averaging over the exchange of variables gives a common potential. The tilted law is then a coupling attaining equality. Its marginal equation says $V_u K V_u\sqrt\omega=\lambda\sqrt\omega$ with $\lambda$ equal to the quadratic form. Since $\sqrt\omega$ is strictly positive and the kernel strictly positive, this is the Perron eigenvalue. Thus replacing the form by the norm increases each candidate value and preserves equality at that potential. This proves (6).

Let $h_i$ be orthonormal eigenfunctions of $Q$ with eigenvalues $q_i>0$. For any $u$,
$$
     \|V_u Q^a V_u\|_{\rm op}
        \ge q_i^a\left(\int e^u |h_i|^2\,dx\right)^2
        \ge q_i^a\exp\left(2\int u |h_i|^2\,dx\right).
$$
The first inequality follows by testing on $h_i$ and keeping its own spectral term, the second by Jensen. Average the logs with $p_i(t)$, using $\sum_i p_i(t)|h_i|^2\,dx=\mu_t$. With $e_t=\sum_i p_i(t)(-\log q_i)$ this gives
$$
        \log\|V_u Q^a V_u\|_{\rm op}-2\mu_t u\ge -a e_t .
$$
For $t\ge N$, $e_t$ is nonincreasing, since its derivative is minus the variance of $-\log q_i$. Termwise differentiation is justified by finiteness of $z(N/2)$. Both $t=N$ and $t=kN$ therefore give a lower bound $-a e_N$. The expression is affine in the measure at fixed $u$, so the bound survives mixing and taking the infimum,
$$
                       \Phi_A(\nu)\ge -a e_N.                      \tag{7}
$$

Equations (3), (5) and (7) prove the inequality in (1), as $D_k$ ranges between zero and $Y(2a)+2a e_N$. The same argument works with any common closed convex hull of the ordinary measures $\mu_{jN}$, $j\ge1$, using uniform closure of their densities. Indeed the densities converge uniformly to the strictly positive Perron density. The tail after the Perron term in $Q^{jN}(x,x)$ is bounded by $q_1^{(j-1)N}Q^N(x,x)$, where $q_1<1$ is the largest excited eigenvalue. Hence the family is compact with uniform upper and positive lower bounds at the fixed mesh. Its closed convex hull is compact by approximating with finite nets and taking their finite convex hulls. Equation (7) passes to this closure for each $u$.

Using that larger common hull for **all** repeats gives one short law independent of $k$. Each mean lies in $[0,1]$ by the zero-coupling symmetry and monotonicity. The [increasing-function inequality](WILSON_INTEGRATED_RING_RESPONSE.md#2-estimating-the-largest-difference) then gives
$$
     \int_0^b\sup_{k\ge2}|\widetilde M_1-\widetilde M_k|^2\,dg
                 \le \frac{4[Y(N-2)+(N-2)e_N]}{2dS}.               \tag{8}
$$
This simultaneous estimate uses the common hull. The segment in §1 suffices for any specified $k$.

For the error in (1), use $H_N=Y(N)+N e_N$. Direct substitution gives
$$
     D(p(N)\Vert p(N-2))=Y(N-2)-Y(N)-2e_N .
$$
For energy $E=-\log q_i\ge0$ one has $e^{2E}-1-2E\le 2E^2 e^{2E}$ and $E^2\le 2e^{(m-2)E}/(m-2)^2$. Thus $\log x\le x-1$ at $x=z(N-2)/z(N)$ gives the explicit bound
$$
        0\le D(p(N)\Vert p(N-2))\le
                       \frac{4 z(m)}{(m-2)^2 z(N)} .               \tag{9}
$$
Finally $H_N\le 2Y(m)-Y(N)$ by Jensen applied to $\sum_i\sqrt{p_i(N)}$. This proves the claimed orders.

## 5. A sharper quantity from the ordinary opposite slices

Let $\rho=Q^m(x,y)^2\,dx\,dy/z(N)$ be the ordinary joint law of the two opposite cuts and put $\mu=\mu_N$. The pair formula gives an alternative to the entropy estimate,
$$
 \begin{aligned}
     B_N&=\min_{\xi:\,\xi_1=\xi_2=\mu}
        \big[D(\xi\Vert\mu^{\otimes2})+D(\xi\Vert\rho)\big]\\
        &=Y(N)-2\Phi_{Q^m}(\mu),\qquad
                  Y(N)\le B_N\le H_N .
 \end{aligned}                                                     \tag{10}
$$
The equality follows by expanding both divergences. The lower bound uses $u=0$ in (6) and the upper uses (7) with $a=m$. Taking $\xi=\rho$ also bounds $B_N$ above by the mutual information of the two opposite slices.

For $a=m-1$, $Q^a\ge Q^m$ in operator order. By (6), $\Phi_{Q^a}(\mu)\ge\Phi_{Q^m}(\mu)$. At the other endpoint of the segment one may keep $-a e_{kN}$ in (7). As $\Phi_A$ is concave by (6), this gives for the segment of §1
$$
    D_k(g)\le Y(N-2)-Y(N)+
              \max\{B_N,\ Y(N)+(N-2)e_{kN}\}.                       \tag{11}
$$
This is at most the bound in (1). When the short marginal alone is held fixed one may omit the second entry of the maximum, retaining the endpoint penalty of that experiment.

## 6. What remains to be proved

For $d=2$, $k=4$ and $b\asymp\log N$, (2) and the [joint time comparison](WILSON_JOINT_SHIFT_MOMENTS.md#5-certified-propagation-and-thresholds) show that
$$
     \boxed{\displaystyle
        \limsup_{\rm mesh} N^3\int_0^b
          [\widetilde M_1(g)-\widetilde M_4(g)]\,dg\le .003071}      \tag{12}
$$
would give $U_N((2N)^3)\le .10330$ eventually. With the common-coefficient and reconstruction hypotheses there, at $N/D_{\rm mesh}\to P_*>0$ for every sufficiently large fixed reference, this would yield selected mass at least $.02726/P_*$. The earlier $.002903$ allowance now gives $.41542/P_*$ under the same hypotheses.

The entropy bound supplies a scale, with no small numerical constant. Even among positive two-state transfers the [exchange-symmetric example](WILSON_INTEGRATED_RING_RESPONSE.md#4-why-an-inverse-volume-difference-can-still-be-too-large) has identical uniform marginals for all periods and strengths. Thus the segment leaves the law unchanged, and the scaled four-repeat integral tends to $(\log(1+e^{-1})-\tfrac14\log(1+e^{-4}))/32>.003071$. A proof of (12) needs more information about Wilson dynamics. Neither the required Wilson estimate nor continuum existence follows from this calculation.

## 7. Verification

~~~sh
OPENBLAS_NUM_THREADS=1 VECLIB_MAXIMUM_THREADS=1 python3 -B -W error scripts/check_wilson_slice_mixtures.py | diff -u data/wilson_slice_mixtures.json -
OPENBLAS_NUM_THREADS=1 VECLIB_MAXIMUM_THREADS=1 python3 -B -W error scripts/check_wilson_slice_mixtures.py --lean
~~~

The matrix replay tests 252 contrasts, 214 derivatives by finite differences and 36 full endpoints. In all 36 settings the fixed-short penalty exceeds $10^{-7}$ and the segment error is below $10^{-9}$. There are 127 interior optimizers in the sweep. These are floating-point checks on small matrices. The Lean file checks fourteen finite deductions. The compact optimization, entropy, transfer and limit arguments are written proofs for review.
