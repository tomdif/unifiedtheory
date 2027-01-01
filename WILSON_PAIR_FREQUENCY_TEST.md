# A single residual at two pairs of time cuts

27 December 2026 (New York) · Conditional proof for review · [Antipodal translation](WILSON_PAIR_TRANSLATION.md) · [One-energy event test](WILSON_ONE_PROBABILITY_AVERAGE.md) · [Rotation argument](WILSON_ONE_ENERGY_GAP.md)

## 1. A test using conditional expectations at just one spacing

Use the assumptions of the two linked estimates. On the original Wilson cube choose one fixed integer $t\ge1$ and put
$$
   Z_s=(X_s,X_{s+P/2}),\qquad
   Q g(Z_0)=\mathbb E[g(Z_t)\mid Z_0],\qquad L=I-2Q^2 .
$$
Here $X_s$ is a full spatial cut in physical time. The second prediction in $Q^2$ uses the **same** conditional kernel, not the actual conditional law at time $2t$. All these operators are on $L^2$ of the stationary pair. They are self-adjoint contractions and $-I\le L\le I$.

Fix any open rectangular box $B$ compactly in positive time. For an event $A$ supported in $B$ put
$$
              v_A=\Pr(A\mid Z_0),\qquad p(A)=\Pr(\Theta A,A)
                                          =\|v_A\|_2^2 .
$$
The following single inequality suffices for the full selected gap $(\log 2)/(2t)$. For some $C<\infty$, $\epsilon>0$, require
$$
 \boxed{\displaystyle
    \limsup_{P\to\infty}\limsup_{D\to\infty}
       \sup_{A,\ \|g\|_2=1}
          \left\{|\mathbb E[\mathbf1_A\,g(Z_0)]|^2
                         - C p(A)\|Lg\|_2^{1+\epsilon}\right\}=0 .} \tag{1}
$$
Real $g$ suffice. One may take $\epsilon\le1$. Arbitrary additive errors vanishing in the indicated mesh and period limits are allowed. In particular events with very small reflected probability need no uniform relative precision if their contribution already vanishes in the limits. There are no test functions of a second time pair to optimize over. Only the two-pair law and the joint law of one pair with one local box are needed.

The estimate concerns how much a near solution of $2Q^2g=g$ can affect a local event. The elementary bound is $p(A)$ by Cauchy–Schwarz. A uniform lower bound on $\|Lg\|_2$ for all unit vectors suffices, but (1) permits arbitrarily small residuals if the associated local correlations are weak enough. We do **not** prove (1) for the Wilson system.

## 2. Proof

Let $d\ge0$ denote the actual supremum in (1). For $0<u<1$ project $v_A$ onto $\{|L|\le u\}$ and, if the result is nonzero, normalize it to obtain $g$. All operators preserve real functions. This gives
$$
           \|\mathbf1_{[-u,u]}(L)v_A\|_2^2
                    \le C p(A)u^{1+\epsilon}+d .                  \tag{2}
$$
Put $R=I-L^2=4Q^2(I-Q^2)$. It is a positive semidefinite contraction. On $|L|>u$, $R^n\le e^{-n u^2}$. Therefore
$$
        \langle v_A,R^n v_A\rangle
           \le p(A)\big(C u^{1+\epsilon}+e^{-n u^2}\big)+d .       \tag{3}
$$
By [the pair translation result §4](WILSON_PAIR_TRANSLATION.md#4-consequence-for-polynomials), at every fixed even $n$ the left side agrees with $J_n(A)$ of [the event test](WILSON_ONE_PROBABILITY_AVERAGE.md) at $\ell=2t$, up to an absolute error vanishing uniformly over $A$ in the ordered limits. The powers in the expansion are $Q^{2(n+j)}$. This uses **only fixed degrees** before taking those limits. Set $u=\log(n)/\sqrt n$. For all sufficiently large $n$ the coefficient of $p(A)$ in (3) is smaller than $n^{-1/2}\exp(-(\log n)^{1/3})$. The event theorem applies, proving the claim.

This also proves a stable alternative using only the polynomial of the contraction, without (1). For an unbounded set of even $n$ it suffices to have
$$
       \limsup_P\limsup_D\sup_A
           \left(\|R^{n/2} v_A\|_2^2-q_n p(A)\right)\le d_n         \tag{4}
$$
with $q_n,d_n$ of the event test. If $Q,\widetilde Q$ are self-adjoint contractions on a common space, the corresponding positive contractions obey
$$
 \|L-\widetilde L\|\le4\|Q-\widetilde Q\|,\quad
 \|R-\widetilde R\|\le8\|Q-\widetilde Q\|,\quad
 \|R^n-\widetilde R^n\|\le8n\|Q-\widetilde Q\|.
$$
These estimates follow by telescoping, without commutation. Approximating the high-dimensional conditional operator in norm is a separate issue. This observation only addresses amplification by the polynomial.

## 3. A quantitative consequence if the selected gap is smaller

The threshold in (1) is close to necessary at the level of exponents. Suppose the selected theory has a nonvacuum excitation spectrum below $M=(\log 2)/(2t)$. Then there is a constant $C_*>0$ such that for **each** sufficiently small $u>0$, and eventually in the ordered limits, there is a real unit vector $g$ in the spectral subspace $|L|\le u$ and an event $A$ in $B$ with
$$
 \begin{split}
    p(A)&\ge\exp[-C_* (\log(1/u))^{27/19}],\\
    |\mathbb E[\mathbf1_A\,g(Z_0)]|^2
        &\ge p(A)\,u\,\exp[-C_* (\log(1/u))^{6/19}].              \tag{5}
 \end{split}
$$
In particular $\|Lg\|_2\le u$. The witnessing event and vector may vary at every cutoff. The statement is for fixed $u$ before the mesh and period limits, with no joint rate in $u$. We give a direct proof so that neither the probability floor nor the powers in (5) depend on a logical converse to a sufficient test.

Choose an interior point word $V$ with $\rho_V(M)>0$, using [the common-zero theorem](WILSON_ONE_ENERGY_GAP.md). As in [the event test §3](WILSON_ONE_PROBABILITY_AVERAGE.md#3-choice-of-grid-and-recovery-of-true-primaries), use two slightly displaced copies on level $h$ with all combined spatial projections distinct. Here take the first $h$ with
$$
                   b_h\ge (16\log(1/u))^{1/19} .
$$
Write $V_N^j,V_h^j$ for the true and approximated readings for placement $j=1,2$, and $B^j$ for the corresponding continuum word. With $\phi_u(y)=(1-|y|/u)_+$ we claim
$$
 \begin{split}
  &\limsup_P\limsup_D\big|
     \langle v_{V_h^1},\phi_u(L)v_{V_h^2}\rangle
       -\langle B^1,\phi_u(1-2e^{-2tH}) B^2\rangle
                         \big|\ \le C e^{-b_h^{19}/4}.             \tag{6}
 \end{split}
$$

To justify (6), fix $u,h$. In the original reflected forms at integer multiples of $t$, use the positive matrix measures in $x=e^{-t\Delta E}$ for the four readings. Along any relevant extraction, pass to further weak limits with all fixed moments converging. The diagonal moments are bounded independently of moment order in these limits. For the true words this follows from the [separated bound](WILSON_THERMAL_HOLE.md) or directly from (1) of [the grid estimate](WILSON_REFLECTED_GRID_ERROR.md) and the sup bound at this fixed $h$. For the approximations it follows from boundedness. The next moment gives uniform integrability of each fixed moment. Thus the limiting measures live on $[0,1]$. Positivity gives the same control on mixed measures by Cauchy–Schwarz. For the true cross term the moments have the required continuum values by generic convergence. For the approximated cross term the moments are also those of $Q$ on their conditional predictors by (2) and §4 of the [pair translation proof](WILSON_PAIR_TRANSLATION.md), scaling by their fixed sup bounds. The cut measures are supported in $[-1,1]$, so agreement of all polynomial moments implies agreement for $\phi_u(1-2x^2)$.

On this limiting matrix measure the norm of each difference of the two readings at the same placement is at most $e^{-b_h^{19}/4}$ by (1) of the grid estimate. The diagonal norms of the true readings at zero are bounded **uniformly in $h$** by the separated-copy bound at fixed margin. Thus the approximations also have uniformly bounded norms. The multiplier is bounded by one, proving (6) by Cauchy–Schwarz. The subsequence argument can be applied to any choice witnessing an upper error, with successively many fixed moments. No moment-to-function approximation is made with growing order before the limits.

Changing variables $y=1-2e^{-2tE}$ shows that the continuum pairing in (6), divided by $u$, tends to $\rho_V(M)/(2t)>0$. Indeed the triangular kernel has integral $u$, the Jacobian at $M$ is $2t$, and the varying mixed densities converge uniformly in a compact neighborhood by [the density seminorm](WILSON_ONE_ENERGY_GAP.md#4-passing-to-the-selected-theory-and-countable-tests). The error in (6) is $O(u^4)$. Thus with $\mathcal P=\mathbf1_{[-u,u]}(L)$ at least one of $\|\mathcal P v_{V_h^j}\|^2$ is at least $c u$ eventually in the ordered limits.

Split that reading into the four nonnegative parts as in the event test. At least one part $0\le F\le R=e^{k b_h^{27}}$ satisfies $\|\mathcal P v_F\|\ge c'\sqrt u$. Use the real unit $g$ proportional to that projection. Then
$$
               c'\sqrt u\le
           \int_0^R|\mathbb E[\mathbf1_{\{F>s\}}g(Z_0)]|\,ds .
$$
Thresholds with $p(F>s)<(c')^2 u/(4R)^2$ contribute at most $c'\sqrt u/4$ by Cauchy–Schwarz. On the remaining thresholds the integral of $\sqrt{p(F>s)}$ is at most $1+\sqrt{(\log R) C_0(|V_h^j|)/2}$ by (3) of the event test. By the absolute product estimate this is at most $e^{C b_h^6}$. Hence some remaining threshold has squared correlation at least $u e^{-C' b_h^6}$ times its reflected probability. The displayed condition on its probability and the upper bound $b_h\le 2(16\log(1/u))^{1/19}$ prove (5).

This argument exhibits the physical obstruction to (1) specifically on the original cut law. A numerical calculation of a few eigenvalues without their overlap with local events does not settle that inequality.


## 4. Finite controls

The [exact replay](scripts/wilson_rotation_threshold.py) and [data](data/wilson_rotation_threshold.json) include three known spectral laws at $\ell=1$, in the variable $x=e^{-E}$. Their densities with respect to $dx$ are $1$, $3(2x-1)^2$ and $-x\log x$. The last is the time-one massless scalar example in the density proof. At $n=1024$ the values of $\sqrt n J_n$ rounded down to six decimals are $.885902,.001295,.306922$. The middle law shows why one single measure without the rotation tests on other words need not have a gap when its density vanishes at the specified energy. The alternating sums are checked against rational beta integrals and their derivatives.

The same replay computes the **actual** $Q_t$ on 24 two-state periodic chains with symmetric transition eigenvalues $1,p$, and the conditional prediction of the time-one spin. It compares powers of $R$ with the corresponding polynomial of $Q_t$ exactly, then compares with the true periodic binomial test, retaining the reverse spectral difference. For $p=9/10$, half-period 48 and $t=2$ the squared error in one application of the prediction law on that vector is below $10^{-6}$, yet at $n=8$ the absolute difference between the two binomial expressions is above $.1$. Thus the ordered use of the polynomial limit matters even in this small example. The script also checks 4,221 radial and regularization instances, 20,736 square-layer identities and the log-kernel bounds on those chains at 256 and 384 bits.

[Twenty Lean deductions](UnifiedTheory/Audit/WilsonRotationThreshold.lean) cover the scalar regularization, tail, endpoint and polynomial arithmetic. The arguments about analysis, phase selection, sampling and the probability law are written proofs. These controls do not establish (1).

