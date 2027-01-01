# From a four-copy integral to a balanced pair of Wilson slices

31 December 2026 (New York) · Proof for review · [Progress](WILSON_MASS_GAP_PROGRESS.md) · [Replica moments](WILSON_REPLICA_MOMENTS.md) · [Wilson application](WILSON_BALANCED_WEAK_STEP.md) · [Matrix checks](scripts/check_wilson_replica_balance.py) · [Record](data/wilson_replica_balance.json) · [Lean](UnifiedTheory/Audit/WilsonReplicaBalance.lean)

## 1. A stability statement for prescribed marginals

An interaction can have a large total entropy cost. We estimate how much dependence it transmits between **separate bounded observations**.

Let $\mu$ be a probability of full support on a compact cut space and $K>0$ a continuous symmetric positive semidefinite kernel of mean one under $\mu^{\otimes2}$. Use $L^2(\mu)$ and the constant projection $\Pi$. For a continuous symmetric kernel $B>0$ and probability $\nu$ with strictly positive continuous density relative to $\mu$, write $\pi_B^\nu$ for the maximizer over couplings of $\nu$ with itself of
$$
   J_B^\nu(\pi)=\mathbb E_\pi\log B-D(\pi\Vert \nu^{\otimes2}).
$$
Here $D$ is relative entropy in nats. Denote the maximum by $\Phi_B^\nu$. The [scaling argument](WILSON_SLICE_MIXTURES.md#4-a-pair-inequality-and-the-thermal-entropy) gives a continuous positive $v$ with $\pi_B^\nu(dx\,dy)=v(x)B(x,y)v(y)\nu(dx)\nu(dy)$. The maximizer is unique. Multiplying the kernel by separate positive factors preserves it.

Consider a sequence of such problems. Assume
$$
     \epsilon=\|K-\Pi\|_{\rm op}\to0,\qquad
       \log\int K^2\,d\mu^{\otimes2}\le C_0 T^2,\quad T\ge1.         \tag{1}
$$
The integral squares the kernel pointwise. Allow $T$ to grow. Let $\nu\le C\mu$ for fixed $C\ge1$. Remove one-variable terms and a scalar from $\log B-\log K$ and denote the remainder by $R$. Suppose there is a continuous $0<G\le1$ with $\mu(1-G)=o(1)$ such that for each probability $\rho\le2C G\mu$ with positive continuous density and **every** coupling $\alpha$ of $\rho$ with itself,
$$
     |(\mathbb E_\alpha-\mathbb E_{\rho^{\otimes2}})R|
            \le h\sqrt{1+D(\alpha\Vert\rho^{\otimes2})},\qquad
            hT=o(1).                                              \tag{2}
$$
Put $\mathcal E(\pi,\nu)=\sup_{|f|,|l|\le1}|\int f(x)l(y)\,d(\pi-\nu^{\otimes2})(x,y)|$. Then uniformly in $\nu$,
$$
    \boxed{\displaystyle
     \mathcal E(\pi_B^\nu,\nu)
        \le O_{C,C_0}\left(\mu(1-G)+\sqrt{\epsilon+hT}\right).}      \tag{3}
$$
When $R=0$ one may take $G=1$ and omit the second assumption in (1). A sufficient condition in that case is just
$$
        \operatorname{Tr} K^4=
          \mathbb E_{\mu^4} K_{12} K_{23} K_{34} K_{41}
                             =1+o(1).                              \tag{4}
$$
Indeed write $\operatorname{Tr}K^4=1+\eta$. In blocks about constants $K$ has scalar entry $1$, off-diagonal vector $v_0$ and compression $D_0$. In $\|K^2\|_{\rm HS}^2$ the top block contributes $(1+\|v_0\|^2)^2$. The other diagonal block is $D_0^2+v_0v_0^*$, contributing at least $\|D_0\|_{\rm op}^4$. Therefore $\epsilon\le\sqrt{\eta/2}+\eta^{1/4}$.

## 2. Removing rows with very small mass

Let $P=\pi_B^\nu$. Start with the joint subprobability $P_0=G(x)G(y)P$. Denote the first marginal of $P_j$ by $\lambda_j$, its mass by $s_j$, and put
$$
    r_j(x)=\int K(x,y)\,\lambda_j(dy),\qquad
    P_{j+1}=\chi(r_j(x))\chi(r_j(y))P_j .
$$
Here $\chi$ is continuous nondecreasing, $1/2$ up to $1/3$ and $1$ from $1/2$ onwards, with linear interpolation. Each $P_j$ is symmetric. Its normalization **is still an optimizing coupling for $B$**, now with marginal $\rho_j=\lambda_j/s_j$. Indeed every update multiplies the original density by a product of separate positive factors, and changing from $\nu$ to $\rho_j$ only changes those factors. Uniqueness follows from the relative entropy identity.

The row functions decrease pointwise. Since $\lambda_j\le\nu\le C\mu$,
$$
  \int |r_j-s_j|^2\,d\mu
      \le \epsilon^2\int (d\lambda_j/d\mu)^2\,d\mu
      \le C\epsilon^2 .
$$
If $s_j\ge3/4$, then $\nu\{r_j<1/2\}\le16 C^2\epsilon^2$. Every removal through step $j+1$ occurs where at least one of the two endpoints lies in this **same** final set. The total loss through all these steps is therefore at most $32 C^2\epsilon^2$. As $1-s_0\le2C\mu(1-G)$, induction gives
$$
       1-s_j\le 2C\mu(1-G)+32C^2\epsilon^2,\qquad s_j\ge3/4          \tag{5}
$$
for all $j$ on sufficiently fine meshes.

Fix an arbitrary $\tau>0$ at a fixed mesh. Let $L=\max(0,-\log\min K)$. By convergence of the decreasing masses choose a finite $j$ such that $(1+L)(s_j-s_{j+1})\le\tau$. Put $\rho=\rho_j$, $P_*=P_j/s_j$ and $r=K\rho=r_j/s_j$. We have $\rho\le2CG\mu$ and
$$
    \rho\{r<1/3\}\le 2(s_j-s_{j+1})/s_j,
$$
since the first endpoint alone loses half the weight there. Also $\|r-1\|_{L^1(\rho)}\le2C\epsilon$ by the operator bound and Cauchy–Schwarz. Use $\log x\ge-3|x-1|$ for $x\ge1/3$ and $\log r\ge-L$ elsewhere. For $Z=\int r\,d\rho$ this gives
$$
       |Z-1|\le 2 C\epsilon,\qquad
       \int\log r\,d\rho\ge-6C\epsilon-3\tau .                     \tag{6}
$$
This argument requires no bound on $L$ across meshes.

## 3. The entropy of the accepted pair

For the moment use $K$ as the interaction and $\rho$ as marginal. By positive semidefiniteness and Cauchy–Schwarz, for every continuous positive multiplier $f$,
$$
    \iint f(x)K(x,y) f(y)\,d\rho(x)d\rho(y)
         \ge (\rho(fr))^2/Z .
$$
Taking the log, subtracting $2\rho(\log f)$ and using Jensen gives
$$
     -14 C\epsilon-6\tau\le 2\rho(\log r)-\log Z
                            \le \Phi_K^\rho\le\log Z.               \tag{7}
$$
The infimum over multipliers is the pair optimum by scaling. The upper bound drops the marginal constraint.

Let $\alpha_0=\pi_K^\rho$, $I_\alpha=D(\alpha\Vert\rho^{\otimes2})$. The entropy inequality applied to $2\log K$ gives
$$
       2\mathbb E_\alpha\log K\le I_\alpha+C_1 T^2,\qquad
       J_K^\rho(\alpha)\le(C_1T^2-I_\alpha)/2                       \tag{8}
$$
by (1) and $\rho\le2C\mu$. Take $0<\tau\le1$. Equation (7) gives $I_{\alpha_0}=O(T^2)$. By (2), the value of $\alpha_0$ for the interaction with the centered remainder added is at least $-O(\epsilon+\tau+hT)$. Its maximizer is $P_*$. Thus
$$
   -O(\epsilon+\tau+hT)
       \le (C_1 T^2-I_{P_*})/2+h\sqrt{1+I_{P_*}} .
$$
It follows that $I_{P_*}=O(T^2)$, by $h\sqrt{1+I}\le h^2+(1+I)/4$. Comparing the two objectives once more gives
$$
   D(P_*\Vert K\rho^{\otimes2}/Z)
       =\log Z-J_K^\rho(P_*)\le O_{C,C_0}(\epsilon+\tau+hT).         \tag{9}
$$
For $R=0$ simply take $P_*=\alpha_0$ in (7) and skip (8).

An $L^1$ distance of two probabilities is at most $\sqrt{2D}$ with relative entropy $D$. Project to the event where the first density exceeds the second and apply Jensen on both parts. Binary relative entropy in its first argument $p$ has second derivative $1/[p(1-p)]\ge4$ and vanishes with its first derivative at agreement. This proves the bound including endpoint cases by limits. Apply it to (9).

Testing $K\rho^{\otimes2}-\rho^{\otimes2}$ against $f(x)l(y)$ as in (3) costs at most $2C\epsilon$ by (1). Normalization costs another $|1-Z|$. Restoring the full pair costs at most $2(1-s_j)$ in $L^1$ and restoring its product of marginals costs at most $4(1-s_j)$. Combine these estimates with (5) and let $\tau\downarrow0$. This proves (3) with no rate condition coupling $\epsilon$ to $T$.

## 4. From a pair to the Wilson rings

Use the [slice mixture experiment](WILSON_SLICE_MIXTURES.md#1-an-exact-test-with-an-entropy-bound-throughout-the-interval). Write $A=Q^a$, $a=N/2-1$, and let $B>0$ be a marked step positive in operator order. Suppose $z(a)=O(1)$ and set $\mu(dx)=Q^N(x,x)dx/z(N)$ with $dx$ slice Haar. For the single-slice marginal $\nu=\omega\,dx$ maximizing the short objective we have $\nu\le C\mu$ with $C=z(N)$. Indeed $\mu_{kN}\le z(N)\mu$ by the diagonal spectral expansion. We prove that
$$
  d=\mathcal E(\pi_B^\nu,\nu)=o(1)
       \quad\Longrightarrow\quad 0\le D_k(g)\le O(d^{1/5}).          \tag{10}
$$
The constant can depend on the ordinary trace bound.

Use the kernels $\bar A,\bar B$ divided by $\sqrt{\omega(x)\omega(y)}$ on $L^2(\nu)$. Balance each separately using positive multipliers $v,w$. Denote by $D=v\bar A v$ and $P=w\bar B w$ the resulting symmetric Markov kernels. Then $\pi_B^\nu=P\nu^{\otimes2}$. Each is positive in operator order and has operator norm one.

We have
$$
      \int v^2\,d\nu\le C z(N-a)/z(N),\qquad
      \int \bar A(x,x)\,d\nu=z(a).                                \tag{11}
$$
For the first statement $D$ is unitarily equivalent to $vQ^av$ on Haar. For every orthonormal eigenfunction $h_i$ of $Q$ with eigenvalue $q_i>0$, this operator dominates $q_i^a|v h_i\rangle\langle v h_i|$. Multiply $q_i^a\int v^2 |h_i|^2dx\le1$ by $q_i^{N-a}/z(N)$, sum and use domination by $C\mu$.

Let $c(x)=\min(1,\sqrt{M/D(x,x)})$ and $D'=c D c$ for $M\ge1$. Then $D'$ is bounded pointwise by $M$ by positive semidefiniteness, and
$$
     -\int\log c\,d\nu\le M^{-1/2}\int\sqrt{D(x,x)}\,d\nu
                           =O(M^{-1/2})
$$
by Cauchy–Schwarz and (11). Use the trial potential $\log(vwc)$ for the short ring. For the long ring use the open-chain lower bound with the optimal ordinary and marked pairs, giving at least $-4\nu(\log v+\log w)$ per period. Thus
$$
       D_k(g)\le\log\operatorname{Tr}(D'P)^2-4\nu(\log c).
$$
Here the square is inside the trace. In its cyclic integral replace each of the two $P$ edges in turn by the product probability edge. Holding the opposite pair fixed, the two remaining factors incident to the replaced edge are separate functions bounded by $M$. Each replacement therefore costs at most $M^2d$. With both replacements the integral is $(\iint D'\,d\nu\,d\nu)^2\le1$. This gives $D_k(g)\le 2M^2d+O(M^{-1/2})$. Use $M=d^{-2/5}$ for $0<d\le1$ and send $M\to\infty$ for $d=0$.

## 5. Verification

~~~sh
OPENBLAS_NUM_THREADS=1 VECLIB_MAXIMUM_THREADS=1 python3 -B -W error scripts/check_wilson_replica_balance.py | diff -u data/wilson_replica_balance.json -
OPENBLAS_NUM_THREADS=1 VECLIB_MAXIMUM_THREADS=1 python3 -B -W error scripts/check_wilson_replica_balance.py --lean
~~~

The script checks 100 positive matrix models, including 80 that need row removal and cases where a row multiplier is $e^{-250}$. It tests preservation of the balancing equation, the log bound, the entropy comparison and two replacements around a four-cycle. The script uses floating point. The Lean file checks thirteen finite deductions. The integral, scaling and limit arguments remain written proofs for review.
