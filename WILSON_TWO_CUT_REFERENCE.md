# An exact two-cut criterion at a freely chosen scale

26 December 2026 (New York) · [Checks](scripts/wilson_two_cut_reference.py) · [Record](data/wilson_two_cut_reference.json) · [Lean](UnifiedTheory/Audit/WilsonTwoCutReference.lean)

## 1. The scale and the required accuracy

Use the ordinary isotropic four-dimensional $SU(2)$ Wilson law with face factor $\exp(b\operatorname{Tr}(U_p)/2)$ for $b>0$. Choose **any** integer $n\ge1$. On the periodic lattice of periods $(4n,6n,6n,6n)$ let $P$ be the joint probability law of the two full spatial sections at times 0 and $2n$. Include all the spatial links on each section. Write
$$
   s(P)=\|\sqrt{p(x,y)}\|_{\rm op},\qquad Y(P)=-2\log s(P)             \tag{1}
$$
where $p$ is the density in product measure and the operator in (1) integrates against its pointwise square root. Separate changes of dominating measure give the same singular values. The Hilbert–Schmidt norm is one.

**Proposition.** For either row of this table, the condition in the first column suffices for a gap at least $g/n$ per fine time step on every periodic spatial rectangle with sides at least $6n$, and for exponential clustering in every periodic thermodynamic limit along even cubes.

| Condition | $g$ |
|---|---:|
| $Y(P)\le\log(1.01020)$ | $.0267$ |
| $Y(P)\le\log(1.01030)$ | $.0102$ |

An alternative sufficient condition in each row is the same upper bound on $\log Z(4n)-\tfrac12\log Z(8n)$ at spatial size $(6n)^3$. Both tests involve only finite periodic integrals. In particular no estimate on the vacuum eigenvalue is needed to evaluate them.

If a sequence has $D_N$ ticks per unit of physical length and $n_N\le C D_N$, a uniform second-row test gives at least $.0102/C$ in physical energy. This uses the **fine** transfer and involves no assumption about reflection positivity after blocking. Passing such a bound to a continuum Hilbert space requires the appropriate convergence and density hypotheses, discussed in §6. The test along a refining sequence is **open**.

## 2. Periods between multiples of the stride

Let $H$ be the positive physical transfer divided by its top eigenvalue as in [the infinite transfer argument](WILSON_INFINITE_TRANSFER.md#2-transfers-with-and-without-gauge-projection). Put $z(t)=\operatorname{Tr} H^t=1+U(t)$, suppressing spatial periods. Integration of the two strips gives $\sqrt p=H^{2n}/\sqrt{z(4n)}$ as kernels in spatial Haar measure. Consequently
$$
     s(P)^{-2}=z(4n),\qquad Y(P)=\log(1+U(4n)).
$$
For $1\le v\le2$ the cost $H_v(4n)=v\log z(4n)-\log z(4nv)$ satisfies
$$
   H_v(4n)/v\le H_2(4n)/2
     =\log Z(4n)-\tfrac12\log Z(8n)\le Y(P).
$$
These follow from power-norm monotonicity and cancellation of the scalar per step. The period proof uses only the first upper bound on $H_v/v$ for $6/4\le v\le8/4$ on this initial cube. Thus either hypothesis suffices.

We use the [one-side identity and comparison](WILSON_SWARM_BRIDGE.md#2-changing-a-single-side) and [six-cube schedule](WILSON_WINDING_MOMENTS.md#7-six-cube-propagation-and-an-endpoint-detail). The lengths in those proofs are now in units of $n$. All periods used for the nominal bounds, saved cubes, auxiliary times and terminal extension are multiplied by $n$ in lattice units. All orders, interpolation fractions, conditional powers and matching parameters stay the same. This proves
$$
 \boxed{U(jn;\mathbf M)\le e^{-gj}\qquad
         (j\ge200,\quad 6n\le M_i\le2jn)}                           \tag{2}
$$
for integer $j$ and sides divisible by $n$.

Here are details for arbitrary integer spatial sides. Clip each nominal side $s$ to $\min(s,M_i/n)$. In a plain change to $k$ an active side starts at $s$ and uses order at most $k/t$. An already frozen side needs no change. The old order bound still suffices after each step because one can raise the comparison order before raising the clock. The saved cubes for improvements are separate, **unclipped** calculations. The initial change uses the same raw upper cost if clipped, even if the first side is frozen.

For an improved step, write $z$ for its incoming lower parameter and $z'$ for its computed outgoing parameter before the clock change. Let $P_j(z)$ mean $j$ plain changes at the full nominal target on this step. The verifier uses the improved comparison only when all three changes are full. With a side already frozen it checks $P_2(z)>z'$. The delicate case is the first partial change with no side yet frozen. Its target can be arbitrarily close to $k$, so a test at $k-1$ would be inadequate. Use $P_3(z)$ and carry the resulting lower parameter $(t+1)P_3(z)/t$ as a separate bound for one clock. At the next step that side is frozen. The verifier checks that **two plain changes from this lower parameter** beat the nominal calculation on that step, including the step immediately after the last improvement. This deals also with another axis clipping at the next step. In each check the two changes use the new step's own lengths. All combinations are covered because reducing a plain target or omitting a change only helps.

| Seed on $U$ or corresponding pressure test | Last improved clock | Minimum excess in the two checks | Direct rate from 200 | Rate after tail allowance |
|---:|---:|---:|---:|---:|
| .01020 | 77 | .00802962 | .02980042 | .02679199 |
| .01030 | 119 | .00513917 | .01203289 | .01026454 |

No exceptional bound is outstanding by clock 200. This proves (2) without a divisibility assumption on $\mathbf M$. The infinite tail is the [same comparison](WILSON_ENTROPY_EXTENSION.md#5-carrying-a-power-sum-between-integer-clocks) at nominal sides $2t$. Letting $j$ increase with $\mathbf M$ fixed gives the transfer gap $g/n$. For each fixed $n,b$, the proof of [infinite-volume clustering](WILSON_INFINITE_TRANSFER.md#3-passing-to-infinite-volume) applies since $U(L-r;L^3)\le U(n\lfloor(L-r)/n\rfloor;L^3)$ and (2) bounds the latter for sufficiently large $L$ at each fixed $r$.

## 3. The exact variational problem

For any positive normalized density $q$ on a product space write $A=\sqrt q$ and $s=\|A\|_{\rm op}$. Choose nonnegative unit top left and right singular functions $f,g$. Compactness and the inequality for absolute values permit this choice. The product density $f^2g^2$ has affinity $s$ with $q$, maximal among product probabilities. Its geometric-mean interpolation with $q$ gives the probability
$$
       d\pi=q^{1/2}f g\,d(x,y)/s .
$$
Here and below $d(x,y)$ denotes the dominating product measure. The two singular equations give marginals $f^2$ and $g^2$ for $\pi$. The tilt $w=d\pi/dq$ satisfies
$$
       \mathbb E_q w=1,\qquad
       \operatorname{Var}_q w=1/s^2-1.                                 \tag{3}
$$
Indeed $w^2q=f^2g^2/s^2$. With zeros in $q$ the variance is bounded above by the right side.

Using natural logarithms and writing $I$ for mutual information,
$$
       Y(q)=\inf_\eta\big\{D(\eta\Vert q)+I(\eta)\big\}.                \tag{4}
$$
To see this, for any product probability $R$ the infimum of $D(\eta\Vert q)+D(\eta\Vert R)$ over $\eta$ is minus twice the logarithm of the affinity between $q$ and $R$. Subtract this value to get twice the relative entropy to the normalized geometric mean. For fixed $\eta$ the best $R$ is the product of its marginals by the chain rule. Infima commute, and $\pi$ above realizes (4). These identities also follow by restricting the integrals to common support and using the extended nonnegative relative entropies.

For the [reference law at $b_*=51/50$ and $n=1$](WILSON_PARALLEL_CONTACTS.md#8-the-fourth-moment-and-propagation), denote the cut density by $q$. That estimate gives
$$
   Y(q)\le\log(1.01020),\qquad \operatorname{sd}_q w<.101 .
$$
This small factor will multiply only a fluctuation of a **conditional expectation**. Neither a supremum over rough fields nor a uniform bound on $w$ is used.

## 4. Lifting a reference to all the links

Start from the fine two-cut law $P$. Run an arbitrary channel separately at each side, with independent randomness given the original pair. Retain the originals and all outputs. The last outputs $z,z'$ live in the spaces of the reference cuts. Use $p$ also for the resulting density on the two enlarged records. This enlargement **preserves** (1). Each conditional square root is an isometric embedding on one side, and the enlarged kernel is obtained by composing on the left and right with one such embedding and an adjoint. The same statement holds by disintegration for deterministic maps using the original data as part of the record. One can work in product reference measures dominating the two enlarged records, with conditional laws used in the fibers.

Next define a trial law $Q$ on complete records by drawing the terminal pair from $q$ and generating the earlier data by two **independent** kernels, each using only its own terminal coordinate. Write
$$
 L=\log(dQ/dp),\qquad F=\mathbb E_Q[L\mid z,z'],\qquad
 h=\mathbb E_Q[e^{-L/2}\mid z,z'] .
$$
For simplicity assume equivalent densities and the moments used below finite. For a one-sided density comparison a restriction to the support of $Q\ll p$ still gives a lower bound on the affinity.

Lift $\pi$ by the same two kernels as $Q$. The mutual information of this lift is unchanged because both terminal records are retained. Insert the lift into (4), or use the product of its marginals directly in the affinity. The latter calculation multiplies the integrand $s(q)\,d\pi$ by $h$, so
$$
 \begin{aligned}
 Y(P)&\le Y(q)-2\log\mathbb E_\pi h\\
     &\le Y(q)+\mathbb E_\pi F\\
     &\le Y(q)+D(Q\Vert p)+.101\,\operatorname{sd}_q F.              \tag{5}
 \end{aligned}
$$
The last two steps use Jensen and (3). Also $\mathbb E_\pi h\ge\mathbb E_q h-.101\operatorname{sd}_q h$. Thus **either** inequality
$$
 \begin{split}
      D(Q\Vert p)+.101\,\operatorname{sd}_q F &\le .0000989,\\
      1-\mathbb E_q h+.101\,\operatorname{sd}_q h &\le .0000494         \tag{6}
 \end{split}
$$
suffices for the second row of §1. Indeed $\log(10103/10102)>.0000989$ and $1.01020<1.01030(1-.0000494)^2$. One may instead test $\mathbb E_\pi F$ directly.

In particular, if successive simultaneous pairs form a Markov chain $X_0,\ldots,X_r$ under $p$, let $p_r$ be the terminal law and $B_i$ the true conditional law of $X_{i-1}$ given $X_i$. Let $R_i$ be the analogous trial law in reverse, factoring between sides. Then
$$
 F=\log(q/p_r)+
    \sum_{i=1}^r \mathbb E_Q[D(R_i(\cdot\mid X_i)\Vert
                  B_i(\cdot\mid X_i))\mid X_r].                       \tag{7}
$$
This is the chain rule in the reverse direction. In the special case $p_r=q$, bounds $\delta_i$ on the conditional costs with $\sum\delta_i\le.0000989$ suffice even without a variance estimate. It is enough to average each cost under the reverse trial chain **started at $\pi$**. In particular a fit to a single terminal plaquette or even equality of the terminal pair laws cannot eliminate the sum in (7).

There is a companion expression in the forward direction. Run independent channels starting from $P$, and choose at each reverse step the true one-side conditional laws. Since the forward transition factors and uses only the respective incoming coordinates, these reverse kernels generate exactly the correct marginal law of each whole record when started from the corresponding true terminal marginal. The ratio of the forward joint density to the product of the two marginal record densities equals the original cut density relative to the product of its marginals. Factoring this same ratio from the other end and taking expectations gives
$$
 I(P)-I(p_r)=\sum_{i=1}^r \mathbb E_p
        D(B_i(\cdot\mid X_i)\Vert R_i(\cdot\mid X_i))\ge0.              \tag{8}
$$
With any terminal $q$ these kernels give $D(p\Vert Q)=D(p_r\Vert q)+I(P)-I(p_r)$. This is a different entropy direction from (5). For equivalent laws it controls $d=1-\mathbb E_q h$ by $d\le 1-\exp[-D(p\Vert Q)/2]$. Also $\mathbb E_q h^2\le1$ by conditional Jensen. Hence $d+.101\sqrt{2d}$ is an upper bound on the second left side in (6). This route uses actual conditional information loss without learning reverse interaction coefficients.

For a concrete test let the terminal pair have density matrix proportional to the entrywise square of $\left(\begin{smallmatrix}11&10\\10&11\end{smallmatrix}\right)$ and append an independent pair made in the same way from $\left(\begin{smallmatrix}3&1\\1&3\end{smallmatrix}\right)$. Here $s^2$ is $(a+b)^2/[2(a^2+b^2)]$ for diagonal and off-diagonal amplitudes $a,b$. Dropping the appended bits reproduces the exact reference. Yet $s^{-2}-1$ rises from $1/441$ to $223/882$ on the complete records. Lifting the reference by independent fair coins gives $h=\sqrt{4/5}$ and equality in the first line of (5). Thus even with an exact terminal law, the cost for the lost dependence can be necessary in full. This is an example about joint laws only.

## 5. A first application with no change in lattice spacing

Take $n=1$ and $b=b_*+\delta$. No blocking is needed. To evaluate the middle line of (5), the auxiliary fields between the two cuts can be included in the relative entropy calculation only. More explicitly, lift $\pi$ to the whole torus using the reference conditional law given those cuts. The relative entropy to the new full law dominates the relative entropy of $\pi$ to the new cut law by projection. Only the mutual information of $\pi$ **on the cuts** enters (4).

Let $S$ be the sum of all normalized plaquette traces. The full log density ratio is $L=\log\mathbb E_* e^{\delta S}-\delta S$, with $|S|\le6\cdot4\cdot6^3=5184$. Set $x=5184|\delta|$. Its reference expectation is at most $x^2/2$ since the second derivative of the log partition is the variance of $S$, at most $5184^2$ throughout. The standard deviation of its conditional mean on the cuts is at most $x$. We obtain
$$
             Y(P)\le\log(1.01020)+x^2/2+.101x .
$$
For $|\delta|\le187\cdot10^{-9}$ this implies a gap of at least $.0102$ per step. This illustrates (5) on a genuine change of action, with no monotonicity hypothesis on the transfer gap.

## 6. From a uniform test to physical spectral support

Suppose $D_N\to\infty$, $n_N\le C D_N$ and (2) holds with $g>0$ independent of $N$. After the infinite-volume limit at each $N$, let $v_N$ be centered reflection vectors for observables on the positive half lattice. Suppose their squared norms converge to the norm squared of $v$ in a continuum reconstruction and the time-shifted forms converge to $\langle v,e^{-\tau H_{\rm phys}}v\rangle$ for fixed $\tau>0$ and shifts $k_N$ with $k_N/D_N\to\tau$. Then
$$
 0\le \langle v,e^{-\tau H_{\rm phys}}v\rangle
      \le \limsup_N e^{-g k_N/n_N}\|v_N\|^2
      \le e^{-g\tau/C}\|v\|^2 .
$$
If these $v$ are dense in the centered space, the spectral theorem excludes spectrum below $g/C$ there. The same argument works on spatial tori of growing physical size in the vacuum state. For extraction from periodic time traces one must also justify the vacuum replacement with the given observables. One cannot simply ignore growth of the normalization of a local field in that replacement.

The scale condition, the convergence assumptions and nonzero continuum states must be established for the intended theory. The estimates in this note do not supply a Wilson flow with (6) or a nontrivial continuum construction.

### Reproduction

~~~sh
python3 -B scripts/wilson_two_cut_reference.py
~~~

The interval calculations agree at 160 and 256 bits. The Lean file verifies selected finite identities, variance and error comparisons. The singular-value argument, integrations, scale change in the period proof and spectral passage are mathematical arguments for review.

