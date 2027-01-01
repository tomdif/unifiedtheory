# From three Wilson slices to decay under alternating updates

30 December 2026 (New York) · Analytic argument for review · [Progress](WILSON_MASS_GAP_PROGRESS.md) · [Original information target](WILSON_CUT_MEMORY_DENSITY.md) · [Short loop measurements](WILSON_THREE_SLICE_LOOPS.md) · [Free field and finite tests](WILSON_THREE_SLICE_GAUSSIAN.md) · [Direct decay from later cuts](WILSON_DIRECT_SLICE_DECAY.md) · [Bounded spatial records](WILSON_SPATIAL_ENTROPY_BOXES.md)

## 1. A static inequality with a spatial error allowance

Work on the homogeneous periodic four-dimensional $SU(2)$ Wilson cube of physical side $P$ and mesh $1/d$. Take $a$ a fixed positive integer, $h=ad$ ticks, $n=P/a$ even and at least four, and $4\mid Pd$. Use the full spatial cuts at spacing $a$. Let $L,A,B$ be **three consecutive cuts** under the original periodic law, without pinning anything else. All informations are in nats. For $0<\lambda<1$, $K\ge1-\lambda$ put
$$
 \begin{split}
 {\cal D}_{\lambda,K}(L,A,B)
  &=\sup_V \big\{I(V;A\mid L)-\lambda I(V;A,B\mid L)
                                      -K I(V;A\mid B,L)\big\}\\
  &=\sup_V \big\{I(V;A\mid L)+K I(V;B\mid L)
                              -(\lambda+K)I(V;A,B\mid L)\big\}.
 \end{split}                                                       \tag{1}
$$
The supremum allows **any** finite message drawn conditionally on the triple, including randomized messages. The bound also applies to standard Borel messages with finite terms by finite quantization and the chain rule, or by increasing finite partitions in the conditional relative entropies. Messages generated using other variables have a conditional law given this triple, which is all (1) sees. The average over $L$ is part of each information.

Use two choices $(\lambda_e,K_e)$ and $(\lambda_o,K_o)$, possibly identical. Define
$$
 \delta=1-\lambda_e-\lambda_o>0,\qquad
  q=1-\delta/K_e\in(0,1),\qquad
  \epsilon=\max_{\alpha=e,o}{\cal D}_{\lambda_\alpha,K_\alpha}(L,A,B).
$$
Let $Q$ be the Perron-normalized transfer and $Z=\log\operatorname{Tr}Q^h$. In the [alternating cut experiment](WILSON_CUT_MEMORY_DENSITY.md#1-a-scalar-target-on-the-unmodified-four-cube), $I_m$ denotes information between the initial even cuts and their values after $m$ complete sweeps. **At every finite cutoff**, for each $m\ge1$,
$$
  \boxed{\displaystyle I_m\le q^{2m-1}\,n Z
             + \frac{4 Z+(n-2)\epsilon}{\delta}.}                   \tag{2}
$$
There is one static law to test. No estimates on the powers of a sampler, its rarest transition, or the worst value of $L$ appear on the right.

For physical conclusions require the same one-reference pressure, cell continuation, sampling, transfer and reconstruction assumptions as in [the original criterion](WILSON_CUT_MEMORY_DENSITY.md#1-a-scalar-target-on-the-unmodified-four-cube). Take $a$ large enough for the reference pressure bound $\limsup_d Z\le C_a P^3$. Use the same family of periods. The additional **open Wilson input** is
$$
            \boxed{\displaystyle
        \limsup_{P\to\infty}\limsup_{d\to\infty}\epsilon/P^3=0 .}   \tag{3}
$$
Then the selected theory would have
$$
            m_{\rm selected}\ge
                       a^{-1}\operatorname{arcosh}(q^{-1/2}).       \tag{4}
$$
For example the same $\lambda=1/3,\ K=5/3$ on both parities gives $q=4/5$. A single pair with $\lambda<1/2$ always suffices. Allowing different constants recovers the sharp threshold in [the Gaussian calculation](WILSON_THREE_SLICE_GAUSSIAN.md#2-the-optimal-coefficients).

With the stronger $\limsup_d\epsilon\le P^{3-\gamma+o(1)}$, $\gamma>0$, equation (2) proves the previously requested logarithmic-time power saving. At $m=\lceil c\log P\rceil$ one may take
$$
       \beta=\min\{2c\log(1/q),1,\gamma\}.                         \tag{5}
$$
The implication from (3) to (4) needs no rate of convergence in (3). The order of limits for that assertion is important.

## 2. The exact allowance for the ends of the ring

Write $W_0,\ldots,W_{n-1}$ for the ordered cuts, $X$ for the even group, $Y$ for the odd group. Each group is independent across its sites conditional on the other group. Put $H=I(W_0;Y)$. By the Markov property a cut has this same information about all other cuts as about its two neighbors. By translation the number is independent of the index.

Write $\mu$ for a single-cut marginal. The relative entropy of the whole joint law relative to $\mu^{\otimes n}$ is no greater than its relative entropy to any product. Using the densities $Q^h(x,x)/\operatorname{Tr} Q^h$ and the positive-kernel Gram bound as in [the pressure calculation](WILSON_CUT_MEMORY_DENSITY.md#2-the-baseline-and-the-missing-loss-of-information), it is at most $nZ-\log\operatorname{Tr}Q^{nh}$. On the other hand, expanding first in $Y$ and then in the conditionally independent $X_i$ gives exactly the relative entropy of $Y$ to its product of marginals plus $(n/2)H$. Therefore
$$
                      H\le2Z,\qquad I(X;Y)\le n Z .                \tag{6}
$$
This prevents an extra factor of the temporal length when paying for the two ends.

For comparison, the generic ceiling from (1) is
$$
       0\le {\cal D}_{\lambda,K}
            \le(1-\lambda) I(A;B\mid L)\le (1-\lambda) H.          \tag{7}
$$
Indeed $d'=I(V;A,B\mid L)\ge a'=I(V;A\mid L)$, and $a'-I(V;A\mid B,L)=I(A;B\mid L)-I(A;B\mid V,L)$. Constants give the lower bound. The spatial pressure bound alone therefore stops at order $P^3$.

## 3. One half-step

Start with a message $U$, a previous opposite group $Y'$, the current input group $X$ and the newly drawn output group $Y$. Assume $U\to Y'\to X\to Y$ with both adjacent pairs the stationary pair in the indicated order. This applies starting just after the **first** half-step, when $U$ can be the exact initial group and $Y'=U$. The current cuts $W$ are the interleaving of $X,Y$, starting with $X$. Rotate the labels by one site when the input parity changes. Set
$$
              x=I(U;X),\qquad y=I(U;Y),\qquad x-y=I(U;X\mid Y).
$$
These are finite by (6). For $1\le i\le n-1$ use
$$
       V_i=(U,W_0,\ldots,W_{i-2}),\qquad
       a_i=I(V_i; W_i\mid W_{i-1}),
$$
with $V_1=U$. The chain rule and nonnegativity give
$$
       x=I(U;W)\le H+\sum_{i=1}^{n-1} a_i,\qquad a_{n-1}\le H.     \tag{8}
$$
In the first inequality $I(U;W_0)\le I(Y';W_0)=H$. For the second, $W_{n-1}$ belongs to the freshly drawn **output**, so $I(U,W_{<n-1};W_{n-1})=I(X;W_{n-1})=H$ by conditional independence.

For $1\le i\le n-2$ define
$$
   d_i=I(V_i;W_i,W_{i+1}\mid W_{i-1}),\qquad
   r_i=I(V_i;W_i\mid W_{i-1},W_{i+1}).
$$
One has exactly
$$
   d_i=a_i+a_{i+1}-I(W_{i-1};W_{i+1}\mid W_i)
              \le a_i+a_{i+1}.                                   \tag{9}
$$
The subtracted information can be nonzero through the other arc of the circle. It follows by using $V_{i+1}=(V_i,W_{i-1})$ in the second term of the chain rule.

Given both neighbors, $W_i$ is independent of the rest of the ring. Hence $r_i=I(U;W_i\mid W_{< i},W_{i+1})$. For odd $i$ this vanishes. For even $i$ enlarge the conditioning set to $Y$ and the preceding inputs. Those extra observations are independent of $W_i$ given the current conditioning set, because it contains both neighbors. Thus the conditional information can only increase. Indeed if $I(W_i;D\mid C)=0$, the change upon adding $D$ is $I(W_i;D\mid C,U)\ge0$. The chain rule on the inputs now gives
$$
               \sum_{\substack{1\le i\le n-2\\ i\ {\rm even}}}r_i
                          \le I(U;X\mid Y)=x-y.                    \tag{10}
$$
Each term is paid once. This is why using the prefix, including the previous cut in the conditioning, is useful.

Use (1) on each of these triples. With $\lambda_i,K_i$ for the parity of $i$, equations (9) and (10) give
$$
             a_i\le \lambda_i(a_i+a_{i+1})+K_i r_i+\epsilon .
$$
Sum in consecutive odd-even pairs, writing $S=\sum_{i=1}^{n-2}a_i$. The shared coefficients cancel in the interior and leave
$$
       \delta S\le\lambda_e(a_{n-1}-a_1)+K_e(x-y)+(n-2)\epsilon.
$$
By (8), $x\le H+S+a_{n-1}$. Since $2\delta+\lambda_e\le2$, we get
$$
        \delta x\le K_e(x-y)+2H+(n-2)\epsilon,
      \qquad y\le qx+\frac{2H+(n-2)\epsilon}{K_e}.                 \tag{11}
$$
The first draw has information at most $nZ$. Iterating (11) for the remaining $2m-1$ draws and using (6) proves (2). It would suffice to test only messages satisfying $I(V;A\mid B,L)=0$ for the odd constraint. The full version in (1) facilitates replacement by measured variables.

## 4. From a vanishing spatial density to a positive energy

Take first $d\to\infty$, then $P\to\infty$ at **fixed** $m$. Write $\overline{\lim}$ for this ordered upper limit. Under (3), equation (2) yields
$$
           \overline{\lim}\ I_m/P^4 \le C_a q^{2m-1}.               \tag{12}
$$
For bounded local $|F|\le1$ in positive time use $G=2^{-p}(1-\tau_{2a})^pF$ for any fixed positive integer $p$. Write $T=EOE$ with $E,O$ the projections onto the even and odd records. Use the [binary observations](WILSON_CUT_MEMORY_DENSITY.md#4-detecting-an-arbitrarily-small-power-saving) with a large spacing $D$ held fixed until after the two limits. More explicitly take $b=2\lceil P/(2D)\rceil$ cells along each axis, occupied only on the inner half of each axis. Place each reading separately within $O_a(1)$ of the allowed cell offset by time translations divisible by $2a$ and spatial translations in integer units.

There are $M\asymp(P/D)^4$ marks. For $D$ sufficiently large depending on the support and $p,a$, the single-cell estimate gives moment bound $(C_{a,p}D^{-p})^{|J|}$ on each subset of marks $J$ in mesh upper limit at large $P$. Indeed $P^3/b^4\to0$ at each fixed $D$, so the normalized pressure multiplier is uniformly bounded. The support and displacement fit for all such $D$. The trimming of empty seams is performed at fixed $P$. The Walsh estimate, conditional entropy of the private signs, reversibility and (12) give
$$
   \overline{\lim}\|T^mG\|^2
                \le C_{a,p}D^{-2p}+C_a' D^4 q^{2m-1}.              \tag{13}
$$
Now take $D$ of order $q^{-m/(p+2)}$ for each sufficiently large fixed $m$. The bound is $C_{a,p}'q^{2mp/(p+2)}$. In any ordered limiting spectral measure of $T$ on $G$, all moments of order $2m$ obey this estimate. Sending $m$ to infinity excludes $(q^{p/(p+2)},1]$ from the support. The same positive-spectrum conclusion holds on $EG$.

Apply [the polynomial return to physical time](WILSON_CUT_MEMORY_DENSITY.md#5-returning-to-physical-time) with endpoint $q^{p/(p+2)}$. At degree $j$ the norm factor is at most $2\exp[-2j\operatorname{arcosh}(q^{-p/(2p+4)})]$ and the required physical separation is $a(2j+6)$. The multiplier $2^{-2p}(1-e^{-2aE})^{2p}$ is strictly positive on every compact positive energy band. Thus the selected lower bound is $a^{-1}\operatorname{arcosh}(q^{-p/(2p+4)})$. Send $p$ to infinity **after** excluding each band, proving (4). No estimate uniform in $p$ or in growing $m$ at finite $P$ is used.

## 5. A Wilson range where the information bound follows directly

There is a separate check in the bounded-coefficient regime of [the project's lattice trace estimates](WILSON_SHIFTED_RESOLVENT.md#1-result-and-scope). Under their analytic inputs, for $0\le b\le0.814$ one may take $g=1/25$. Let $F(h)$ be the log of the $h^4$ partition function above the infinite-volume bulk. For $h\ge140$, $16F(h)-F(2h)\le30e^{-gh}$. Divide by 16 and iterate. The remainder tends to zero by the bulk limit at the same coefficient, giving $F(h)\le 2e^{-gh}$. Pressure per tick volume decreases in each period by the positive transfer power-sum inequality. The Perron-normalized time trace subtracts at least the bulk contribution by sending time to infinity at fixed spatial sizes. Hence
$$
      Z\le n^3 F(h),\qquad I_m\le 2 n^4 e^{-gh}\quad(m\ge1).
$$
The information therefore tends to zero already at fixed $P$ in this regime. This proof ceases to apply on the requested refining weak-coupling sequence with $b\to\infty$.

## 6. Verification and scope

[Finite script](scripts/wilson_three_slice_entropy.py) · [Data](data/wilson_three_slice_entropy.json) · [18 Lean deductions](UnifiedTheory/Audit/WilsonThreeSliceEntropy.lean) · [Axiom queries](scripts/CheckWilsonThreeSliceEntropy.lean)

The finite tests include the correction in (9), the telescoping sum, both endpoints and the passage from a triple to three local records. The Lean file verifies the numerical and finite-sum implications, taking the information identities as hypotheses. The [Wilson comparison](WILSON_THREE_SLICE_LOOPS.md) removes the contribution of hidden signs and fine coordinate precision from (3) at the level of spatial densities. For strict $K>1-\lambda$, the [list criterion](WILSON_LOOP_EVENT_LISTS.md#1-the-test) gives a version without randomized messages. The remaining estimate on the joint loop data is unproved.
