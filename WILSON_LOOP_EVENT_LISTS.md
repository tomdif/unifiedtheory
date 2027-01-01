# A deterministic test on the probabilities of short Wilson loops

30 December 2026 (New York) · Finite argument and conditional application · [Three-slice estimate](WILSON_THREE_SLICE_ENTROPY.md) · [Measured variables](WILSON_THREE_SLICE_LOOPS.md) · [Progress](WILSON_MASS_GAP_PROGRESS.md)

## 1. The test

Let $L,A,B$ denote the three **rounded records** of [the Wilson comparison](WILSON_THREE_SLICE_LOOPS.md#1-the-measured-variables), with $L$ the earliest. This note also applies to arbitrary finite triples. Use $0<\lambda<1$, $K>1-\lambda$ and write
$$
     \alpha=\frac1{\lambda+K},\qquad
     \theta=\frac K{\lambda+K},\qquad c=\max(\alpha,\theta)<1 .
$$
Their sum $\alpha+\theta$ is strictly above one. With $L=l$ fixed, let $p$ be the joint probability table of $A,B$, and $\mu,\nu$ its two marginals. Delete zero marginal rows or columns. Give a pair of events $E,F$ the cost
$$
                       w(E,F)=\mu(E)^\alpha\nu(F)^\theta .
$$
A list of such pairs succeeds if at least one pair has $A\in E$ and $B\in F$. Overlaps are allowed. Let $R(t)$ be the probability of success of the best such list of total cost at most $e^{-t}$, allowing a different list for each $l$ with that budget **for each** $l$. Thus maximize first and average with the real distribution of $L$ afterwards. No conditional value needs to satisfy a separate small-error bound.

For either fixed pair of parameters in the [three-slice test](WILSON_THREE_SLICE_ENTROPY.md#1-a-static-inequality-with-a-spatial-error-allowance), under the same Wilson and pressure assumptions, vanishing of the defect per spatial volume is equivalent to
$$
         \boxed{\displaystyle
            \limsup_{P\to\infty}\limsup_{d\to\infty}
                      R(\eta P^3)=0\quad\text{for every }\eta>0.} \tag{1}
$$
It suffices to establish (1) at **one** choice with $\lambda<1/2$, using that choice on both parities. For example $\lambda=1/3,K=5/3$ gives costs $\sqrt{\mu(E)}\,\nu(F)^{5/6}$. This is an open test on the original Wilson law. The next sections prove the equivalence and exhibit one deterministic calculation of the defect up to logarithmic error.

## 2. The deterministic calculation

Fix $l$ throughout the calculation. Initially every cell is unassigned. Among nonempty rectangles $E\times F$ maximize
$$
           \frac{p(\text{unassigned cells in }E\times F)}
                {w(E,F)} .
$$
Keep the original marginals in the denominator. If the maximum exceeds one, assign the unassigned cells in that rectangle to the next index and give them the score $H$ equal to the logarithm of this maximum. Continue until no ratio exceeds one. Give all remaining cells index zero and score zero. Ties can be settled by any fixed ordering. There are at most $|\mathrm{supp}\,p|$ positive steps and the successive scores are nonincreasing. This is finite and can be very expensive.

Write $J=\mathbb E H$ after averaging over the initial record, $I=I(A;B\mid L)$ and
$$
        D=\frac{{\cal D}_{\lambda,K}(L,A,B)}{\lambda+K}
          =\sup_V \left\{\alpha I(V;A\mid L)+\theta I(V;B\mid L)
                                                -I(V;A,B\mid L)\right\}.
$$
Then for any $0<\tau<1$,
$$
 \boxed{\displaystyle
  J-\frac1e\le D\le J+2\log(1+J)+\log(2/\tau^2)
                                     +\frac{\tau c}{1-c}\, I .}     \tag{2}
$$
In particular $|D-J|\le C_c\log(2+I)$ by $D\le(\alpha+\theta-1)I$, the first inequality, and $\tau=1/(2+I)$. This error has no dependence on the size of the loop alphabet.

For the lower bound take the index of the assigned cell as the message, conditionally on $l$. If index $i$ has probability $m_i>0$, the divergence of the posterior of $A$ to $\mu$ is at least $-\log\mu(E_i)$ for a positive index by support. The same holds on the other side. The joint divergence is exactly $-\log m_i$, since the index is deterministic. Thus the contribution is at least $m_i\log(m_i/w_i)$, exactly the score integrated over those new cells. The leftover index costs at most $-m_0\log m_0\le1/e$. Average over $l$.

## 3. Upper bound for all randomized messages

At any threshold $t\ge0$, the cells with $H\le t$ are those left when the maximum first falls to $e^t$ or below. Consequently
$$
     p\{A\in E,B\in F,H\le t\}\le e^t w(E,F)
$$
for **every** rectangle, including those not chosen. With $g(t)=e^{-t}(1+t)^{-2}$, integrate against $-g'(t)dt$. The integral of $-g'(t)e^t$ over $[0,\infty)$ is two. The finite measure $d\xi=g(H)\,dp$ therefore satisfies
$$
                    \xi(E\times F)\le2\mu(E)^\alpha\nu(F)^\theta .
$$
Put $\alpha'=(1-\tau)\alpha$, $\theta'=(1-\tau)\theta$. Integrate over level sets of nonnegative functions $f,h$ to get
$$
         \int f(A)h(B)\,d\xi
          \le\frac{2}{\tau^2}
                \|f\|_{L^{1/\alpha'}(\mu)}\|h\|_{L^{1/\theta'}(\nu)}.
                                                                    \tag{3}
$$
Indeed if the first norm is one, the integral of $\mu(f>t)^\alpha$ is bounded by the integral of $\min(1,t^{-1/(1-\tau)})$, equal to $1/\tau$. The same applies to $h$.

Let $Q$ be any posterior on the pair given the message and $l$. Use $f=(dQ_A/d\mu)^{\alpha'}$ and $h=(dQ_B/d\nu)^{\theta'}$. By Jensen under $Q$, the expectation of $\log[g(H)fh/(dQ/dp)]$ is at most $\log(2/\tau^2)$ by (3), ignoring cells with zero $Q$. Write $D_{\rm KL}$ for divergence. This gives
$$
   \alpha'D_{\rm KL}(Q_A\Vert\mu)+\theta'D_{\rm KL}(Q_B\Vert\nu)
             -D_{\rm KL}(Q\Vert p)
      \le\mathbb E_Q[H+2\log(1+H)]+\log(2/\tau^2).
$$
Average over the message and $l$. For a message giving nonnegative score with the original exponents, put $u=I(V;A,B\mid L)$. The sum of its two marginal informations is at most $u+I$ by the chain rule. Hence $u\le c(u+I)$, and undoing the common shrinkage costs at most $\tau c I/(1-c)$. Negative scores can be ignored by using a constant message. Concavity of the logarithm now proves (2).

## 4. Controlling the rare scores using the Wilson transfer

For $t>0$,
$$
             \Pr(H>t)\le R(t)\le \Pr(H>t/2)+e^{-t/2}.             \tag{4}
$$
The positive steps above $t$ have total cost at most $e^{-t}$ times their total newly assigned mass. Conversely each rectangle in any admissible list has mass at most $e^{t/2}$ times its cost on the cells with score at most $t/2$. This proves (4) even for overlapping lists.

We need a tail bound uniform through refinement. Write $s=Pd$ for the tick period, $h=ad$ for the distance of adjacent centers and $r$ for the slab radius in ticks. Set $g=h-2r$ and $Y(u)=\log\operatorname{Tr}Q^u$ for the positive Perron-normalized transfer $Q$. The joint law on the three slabs is dominated by a product of three probability laws times $\exp(B_*)$, where one can take
$$
                              B_*=3Y(g).
$$
Indeed the gaps are $g,g,s-2h-2r$, all at least $g$. In each gap the transfer kernel is at most the geometric mean of its own diagonal entries, and these decrease when the length is increased. At both ends of a slab this supplies square roots of $D_g(x)=Q^g(x,x)$. Its integrated weight, including the ordinary transfer for the $2r$ interior steps, is at most
$$
      \langle\sqrt{D_g},Q^{2r}\sqrt{D_g}\rangle
                          \le\operatorname{Tr}Q^g .
$$
The inequality uses $\|Q\|=1$. The full denominator is $\operatorname{Tr}Q^s\ge1$. The same domination passes to the three rounded records by applying a separate map to each slab. Write the resulting product probabilities as $u_L,u_A,u_B$. This argument uses the [reference trace bound](WILSON_CUT_MEMORY_DENSITY.md#2-the-baseline-and-the-missing-loss-of-information) only to conclude $\limsup_d B_*=O_a(P^3)$, since the uncovered gaps have length tending to $a$ in physical units.

Write $i=\log[p(A,B)/(\mu(A)\nu(B))]$ for the conditional log likelihood at the true triple. The product domination gives
$$
         e^i\le e^{B_*}
               \frac{u_L(L)}{\pi_L(L)}
               \frac{u_A(A)}{\mu(A)}
               \frac{u_B(B)}{\nu(B)} .
$$
Here $\pi_L$ denotes the distribution of the first record. Each ratio has expectation at most one under the true law. Hölder gives $\mathbb E e^{i/3}\le e^{B_*/3}$, and in particular $I\le B_*$. The conditional product probability of a successful list with budget $e^{-t}$ is at most $e^{-t}$ since $\mu(E)\nu(F)\le w(E,F)$. For $t=B_*+v$ split according to $i>B_*+3v/4$. By the moment bound and the change of measure,
$$
             \Pr(H>B_*+v)\le R(B_*+v)\le 2e^{-v/4}
                                                   \quad(v>0).     \tag{5}
$$
Thus for $t>0$,
$$
                     J\le t+B_*R(t)+8 .                            \tag{6}
$$
If (1) holds, put $t=\eta P^3$ here and send $\eta$ to zero after the two limits. Equation (2) yields the vanishing normalized defect. Conversely, that defect bound implies $J=o(P^3)$ by (2), and (4) and Markov give (1). This proves the equivalence. Quantitatively, a bound $R(P^{3-\sigma})\le P^{-\gamma+o(1)}$ through refinement for fixed $0<\sigma,\gamma<3$ gives a power saving $\min(\sigma,\gamma)$ in the spatial defect and therefore [the information exponent](WILSON_THREE_SLICE_ENTROPY.md#1-a-static-inequality-with-a-spatial-error-allowance).

## 5. Which lists could still matter?

Let $b=\alpha+\theta>1$. A list with at most $N$ pairs and budget $e^{-t}$ has probability of success at most
$$
                   N^{1-1/b}\exp(-t/b).                            \tag{7}
$$
Each pair succeeds with probability at most the smaller marginal, at most $w^{1/b}$. Sum and apply concavity. This proof is uniform in the conditioned record and does not need the Wilson law. At a threshold $t=\eta P^3$, every list of subexponential length in $P^3$ is therefore harmless. For the numerical choice above, a nonvanishing success probability requires at least a constant times $e^{3t}$ pairs for some conditioning records.

There is a Wilson bound at the other end of the possible sizes. Fix a positive $C$ so that $B_*\le C P^3$ on sufficiently fine meshes at all large fixed $P$, with slack in $C$. Write $V=P^3$, $t=\eta V$, $x=-\log\mu(E)$, $y=-\log\nu(F)$ for each pair of nonzero cost and $z=\alpha x+\theta y$. Choose $D>(C+1)/(1/c-1)$. Up to vanishing success probability we can restrict to pairs satisfying
$$
    \boxed{\displaystyle
       z\le DV,\qquad z>\max(x,y)+t/2,\qquad
       \min(x,y)> \frac{t}{2(b-1)}.}                              \tag{8}
$$
In fact for $z>DV$ the conditional product probability of the union is at most $\sum w^{1/c}\le e^{-t-(1/c-1)DV}$. Split the true measure at $i=(C+1)V$ using the bound in §4. The total success removed is at most $e^{-V/3}+e^{-t-[(1/c-1)D-C-1]V}$. On the pairs with $z\le\max(x,y)+t/2$, sum the smaller marginal to pay at most $e^{-t/2}$. The last inequality follows since $z-\max(x,y)\le(b-1)\min(x,y)$.

The surviving lists have length at most $\exp(DV-t)$, independent of the mesh. Each of their two marginal probabilities lies between $\exp[-DV/\min(\alpha,\theta)]$ and $\exp[-t/(2(b-1))]$. This localizes the unknown estimate to events at spatial exponential scale in both variables. In particular a proof can discard **all** lower-probability events in (8)'s first deletion at once, even though there is no mesh-independent limit on the original alphabet size.

The term left by this argument is the probability of success of **exponentially long** lists under the actual loop law. Equations (5), (7) and (8) do not bound all those lists at arbitrarily small positive $\eta$. Neither the deterministic calculation nor the pressure estimate proves (1).

The [finite script](scripts/wilson_loop_event_lists.py) checks 14,928 rectangles on 48 small tables, including 864 randomized channels. For the smaller tables it computes the minimum cost of representing **each** union by a list of rectangles, without a disjointness assumption. The [record](data/wilson_loop_event_lists.json) covers 6,336 unions and 216 threshold comparisons. Numerical checks do not verify the large-volume limit.
