# A single sweep and adjacent changes of the Wilson shift score

31 December 2026 · Proof for review · [Two moving ends](WILSON_SHIFT_COLUMNS.md) · [Plaquette transport](WILSON_SHIFT_RAYS.md) · [Finite checks](scripts/check_wilson_ray_response.py) · [Record](data/wilson_ray_response.json) · [Lean algebra](UnifiedTheory/Audit/WilsonRayResponse.lean)

## 1. A test involving one application of the update

Use the original periodic isotropic four-dimensional $SU(2)$ Wilson cube, physical side $P$, $D$ ticks per physical unit, $L=PD=2n$. Work throughout with the ordinary law on all sectors. Set
$$
 N=\lfloor(n-1)/2\rfloor,\qquad r=n-2N,\qquad
 Z_j=(X_{-j},X_{r+j}),\qquad l_j=r+2j,\quad 0\le j\le N .
$$
Here $r=1$ or $2$. For $(x,y)=Z_j$ use the usual gauge-projected transfer $Q$ and a half-period spatial translation $H$. Set
$$
 W_j=\frac{Q^{l_j}(x,y)-Q^{l_j}(x,Hy)}
           {Q^{l_j}(x,y)+Q^{l_j}(x,Hy)},\qquad
 v_j=\mathbb E_0 W_j^2,\qquad f_j=W_j/\sqrt{v_j}.
$$
All $v_j>0$ by the [two-ended identities](WILSON_SHIFT_COLUMNS.md#2-the-two-moving-ends) and the comparison below. These normalizations are ordinary, including when the two slab weights are very close. Evaluating a score still involves a full slab integral.

Draw $U$ from the ordinary law. Do **one** even-then-odd sweep to obtain $U'$ by [the ordered plaquette rule](WILSON_SHIFT_RAYS.md#1-an-exact-update-on-the-four-dimensional-field), keeping the time links fixed. Define $c_0=c_N=1/2$ and $c_j=1$ otherwise. Measure
$$
     D_j=c_j(f_j(U')-f_j(U)),\qquad D_{N+1}=0,\qquad
     B_j=\mathbb E_0[D_j^2+2D_jD_{j+1}] .
$$
The letter $D$ without a subscript always means ticks per physical unit. The [one-shift extraction, covariance and selection assumptions](WILSON_ONE_SHIFT.md#1-result-and-quantifiers) imply
$$
  \boxed{\displaystyle
  m_{\rm phys}\ \ge\ \limsup_P\limsup_D \frac1{4P}\sum_{j=0}^N B_j
       \ =\ \frac1{16}\limsup_P\limsup_D D\,\mathbb E_j B_j ,}        \tag{1}
$$
where $j$ is uniform. All upper limits use the retained hierarchy, taking the mesh first. The sum is nonnegative, though the summands can have either sign. No running-coupling or earlier trace bound is used.

This calculation removes the need to follow a trajectory for order $D$ sweeps, compute covariances between all pairs of indices, or bound the norm of the original sum from above. The estimate still needs a strictly positive lower bound on the right of (1). Section 4 proves that the one-sweep right side equals the full limiting gap on two refining two-dimensional Wilson cylinders.

For a version using only nonnegative measurements, sum squared changes of trapezoidal sums over disjoint index intervals, with both endpoints weighted by one half *in each interval*. Shared endpoints are allowed. Section 3 permits different clocks and update rules on different intervals. In the same two-dimensional model, intervals of growing tick length give the full rate even if their lengths in physical units tend to zero.

## 2. Exact cancellation outside the interval reached by the update

Let a batch update the spatial variables at one time parity, slice by slice. Conditional on all time links and the other spatial slices, the active slices are independent. Each update is assumed to use only its own slice, its two adjacent slices and the fixed time links, with independent auxiliary randomness between slices if any. It preserves that slice's conditional law. Both the ordered update and [the staple reflection](WILSON_SHIFT_COLUMNS.md#7-a-deterministic-test-in-order-d-sweeps) meet these conditions. Within a slice any prescribed number of spatial moves is allowed. Different parity batches may use different such rules.

For a final set $S$ of times after $d\ge1$ batches there is a stationary modification of the trajectory with two properties.

* The final spatial arrays on $S$ are exactly the same as for the original trajectory.
* Every initial spatial array at circular distance at least $d$ from $S$ is unchanged in the modified trajectory.

Indeed set $S_d=S$. Going backwards from $u=d$ to $1$, enlarge $S_u$ to $S_{u-1}$ by adding the two neighbors of every active time of $S_u$ in batch $u$. Now go forwards doing just the active times of $S_u$ at batch $u$, sharing their random inputs. Induction gives equality on $S_u$ at that stage. The actual sites changed in batch $u$ are at distance at most $d-u$. Every restricted batch preserves the ordinary law, because its chosen times are deterministic and its conditional update is stationary there.

It follows that any final reading $G$ on $S$ has the same joint law with the initial exterior at distance $\ge d$ as the original reading on $S$ has with that exterior. In particular if $U'$ is the final field and $D_j$ denotes the corresponding score change,
$$
          \mathbb E_0 D_iD_j=0\qquad (|i-j|\ge d).                 \tag{2}
$$
Indeed the minimum circular distance between the two sets of cut times for $Z_i,Z_j$ is $|i-j|$ because the full span is at most $n$. Both mixed terms in the expanded product equal the ordinary equal-clock pairing, as does the final-final term. Equation (2) concerns expectation and needs no independence of the initial slices. In particular one need never simulate updates outside the backward sets needed for an individual term. For $d=2$, $\sum_j B_j=\mathbb E_0(\sum_j D_j)^2$ exactly.

## 3. Many tests with one bound on the sum of their costs

Choose a finite collection indexed by $\alpha$, possibly growing with the cutoffs. To each segment $[j,j+1]$ of the radius index assign a real vector $a_j=(a_{\alpha j})_\alpha$ with $\sum_\alpha a_{\alpha j}^2\le1$. Put
$$
 w_{\alpha j}=\tfrac12(a_{\alpha,j-1}+a_{\alpha j}),\quad
 a_{\alpha,-1}=a_{\alpha N}=0,\qquad
 G_\alpha=\sum_{j=0}^N w_{\alpha j} f_j,\quad
 H_\alpha=\sum_{j=0}^N (-1)^j w_{\alpha j} f_j .
$$
For each $\alpha$ start in the ordinary law and perform $d_\alpha\ge1$ stationary time-parity batches. Each must keep all time links and the opposite spatial parity fixed. One can also insert stationary time-link operations between batches because they leave $G_\alpha$ unchanged. For this bound alone no locality within a batch is required. The weights and choices are fixed before drawing the sample. With $\Delta G_\alpha$ the final minus initial reading, write
$$
   \rho=\frac{\operatorname{Tr}((1-V)Q^L)}
             {\operatorname{Tr}((1+V)Q^L)},\qquad R=-\log\rho,
$$
where $V$ is the spatial half-period translation. Then
$$
 \boxed{\displaystyle
     \sum_\alpha \frac{\mathbb E_0(\Delta G_\alpha)^2}{d_\alpha^2}
       \le 4\sum_\alpha\|H_\alpha\|_0^2
       \le(\sqrt R+1+6\sqrt2)^2.}                                 \tag{3}
$$
One consequence is a lower bound on the physical mass by the ordered upper limit of the left side divided by $P$. Indeed for $m_*>m_{\rm phys}$ the [necessary shift profile](WILSON_ONE_SHIFT.md#1-result-and-quantifiers) gives $R\le m_* P+\log 2$ on all sufficiently large retained periods and then sufficiently late meshes. Divide by $P$ and decrease $m_*$. Taking just one vector component equal to one on every segment, $d=2$, gives (1) using (2).

In particular choose disjoint groups of segments and one coordinate per group, with $a_{\alpha j}$ the indicator of membership. This gives the interval version stated in §1. More generally the supremum of the left side over this whole class can be used at each finite size, with the same bound.

### Proof of (3)

Condition on all time links and the spatial arrays outside the active time parity. The contributions from distinct pairs are conditionally independent because their active time slices are disjoint. Therefore the conditional variances of $G_\alpha$ and $H_\alpha$ coincide. The conditional mean of $G_\alpha$ is unchanged between the beginning and end of the batch. Subtract it and use the triangle inequality in $L^2$. The norm of the change is at most $2\|H_\alpha\|_0$. Summing over batches proves the first inequality.

Here are the details for the second inequality. Use the [two seams](WILSON_SHIFT_COLUMNS.md#2-the-two-moving-ends), with mixed law $\mathbb E$, signs $\sigma,\tau$, $\xi_j=\mathbb E W_j^2$, $s_j=-\log\xi_j$, $g_j=W_j/\sqrt{\xi_j}$, and $p=1+\rho$. In this law $W_j$ is a reverse martingale. Its last second moment is $\rho$. Its normalized Gram matrix is $K(s_i,s_j)=e^{-|s_i-s_j|/2}$. For a vector family $b_j$ define
$$
    Y(b)=\tfrac12\sum_{j<N} b_j(g_j-g_{j+1}).
$$
Differencing $K$ as in [the alternating-sum argument](WILSON_SHIFT_SPECTRAL.md#the-alternating-sum), coordinate by coordinate, gives
$$
     4\mathbb E\|Y(b)\|^2\le\sum_{j<N}|b_j|^2(s_{j+1}-s_j).          \tag{4}
$$
In this subsection vector norms in the integrand are Euclidean.

Take $b_j=(-1)^j a_j$. In addition to $\mathbb E\|Y(b)\|^2\le R/4$, we have
$$
                      \mathbb E W_N^2\|Y(b)\|^2\le1.
$$
To see this expand $2Y(b)$ using
$$
 g_j-g_{j+1}=\xi_j^{-1/2}(W_j-W_{j+1})
                 -(\xi_{j+1}^{-1/2}-\xi_j^{-1/2})W_{j+1}.
$$
In the norm with weight $W_N^2$ the first sum has norm at most one. The increments are still orthogonal and $\sum_j\mathbb E W_N^2(W_j-W_{j+1})^2\le\rho$, while $\xi_j^{-1}\le1/\rho$. The second sum has norm at most one by the triangle inequality, $|W_{j+1}|\le1$, and telescoping. By agreement of the signs and then conditioning on the inner half,
$$
  p\,\mathbb E_0\|Y(b)\|^2
     =\mathbb E[(1+\sigma W_N)\|Y(b)\|^2]
     \le R/4+\sqrt R/2 .
$$

For the ordinary normalization put $M_j=pv_j/\xi_j$, $m_j=M_j^{-1/2}$ and $\delta(s)=e^{-(R-s)/2}$. Then
$$
      M_j\ge7/8,\qquad |m_j-1|\le\delta(s_j),\qquad
      \sum_{j<N}|m_j-m_{j+1}|\le5 .                                \tag{5}
$$
Indeed $M_j=1+\mathbb E[W_N W_j^3]/\xi_j$ by conditioning on the outer arc after replacing $\tau$ by $W_N$. The scalar correction bound of [the two-ended proof](WILSON_SHIFT_COLUMNS.md#the-alternating-sum-and-the-sum-with-positive-coefficients) gives the lower bound. Cauchy–Schwarz gives $|M_j-1|\le\delta(s_j)$. For $b_j^*=\mathbb E W_N W_j^3$, subtract the term linear in $W_j-W_{j+1}$ by conditioning on the later exterior. This gives $|b_j^*-b_{j+1}^*|\le3\mathbb E |W_N|(W_j-W_{j+1})^2$. Summing after division by $\xi_j$ costs at most three, using weighted orthogonality and $\sum \rho(\xi_j-\xi_{j+1})/\xi_j^2\le1$. Changing denominators costs at most $\sum\delta(s_{j+1})(1-\xi_{j+1}/\xi_j)\le2$. The inverse square root is 1-Lipschitz on $[7/8,2]$.

Now $(H_\alpha)_\alpha/\sqrt p$ is $Y(b)$ plus $Y((m-1)b)$ and the remaining sum $\tfrac12\sum b_j(m_j-m_{j+1})g_{j+1}$. The second term has mixed norm at most $1/2$ by (4) and $\int_0^R\delta(s)^2 ds\le1$. The third has mixed norm at most $5/2$ by (5). Passing each to the ordinary norm times $\sqrt p$ costs a factor at most $\sqrt2$ by sign agreement. Combining the three bounds proves (3). The error is independent of the number of tests.

## 4. The one-sweep bound is sharp on two refining cylinders

Use [two independent two-dimensional Wilson cylinders](WILSON_SHIFT_RAYS.md#2-exact-propagation-on-two-wilson-cylinders), with the shift exchanging them. Let $S$ be the number of links on each spatial circle, $S/D\to b>0$ and $\beta=\theta D^2$, $\theta>0$. Use $x'=l x^{-1}r_{\rm next}$ in temporal gauge, where $l,r_{\rm next}$ are the temporal neighbors. There are no spatial staples. For this control
$$
 \boxed{\displaystyle
   \lim_{P,D\to\infty}\frac1{4P}\sum_{j=0}^N B_j
         =\mu=\frac{3b}{2\theta} .}                                \tag{6}
$$
The limit is joint. It does not follow by substituting a cutoff-dependent clock into the earlier fixed-$a$ formula. In particular a uniform additive error $o(1)$ in the pairings would not justify this conclusion.

### A comparison at the size of one update

Use the [coefficient and strip calculation](WILSON_SHIFT_RAYS.md#from-open-strips-back-to-the-ring) with $q$ the fundamental one-edge multiplier, $\lambda=q^S$ and $\mu_D=-D\log\lambda\to\mu$. The equilibrium law on the relevant pair of open strips differs from two independent free strips by a uniform relative $O(P^{-5})$ for $j\ge J=\lceil(20/\mu)D\log P\rceil$. Here each strip need only contain two adjacent observations on its side and the inputs of their one-sweep updates. Indeed the gaps have length at least $2J-4$ and $n-4$. The group characters of degree $p$ are bounded by $p+1$ and the multipliers by $\lambda^p$ on the full circle. This gives the uniform comparison by integrating out the two gaps.

Write $Y_t$ for the difference of the traces of the two spatial holonomies at time $t$ divided by $\sqrt2$, and $A_j=Y_{-j}Y_{r+j}$. Now
$$
                      f_j=A_j+O_{C^1}(P^{-5}),\qquad j\ge J,         \tag{7}
$$
where the derivative is in the four **holonomies**. To see this, differentiate the character series in the holonomies. Degree $p$ has derivative bounded by $p(p+1)$ by the sum of its class-angle phases. At length $l_j$ the half-difference of the kernels equals $\lambda^{l_j}A_j+O_{C^1}(\lambda^{2l_j})$, and the half-sum is $1+O_{C^1}(\lambda^{l_j})$. The ordinary endpoint density is $1+O(\lambda^{l_j})$ relative to Haar since $L-l_j\ge l_j$. The Haar second moment of $A_j$ is one. Hence $v_j/\lambda^{2l_j}=1+O(\lambda^{l_j})$, proving (7) for ordinary normalization.

In a free strip, the conditional matrix mean of the new holonomy given the initial array at that time is $\lambda^2$ times the original holonomy. This is [the ordered-bond calculation](WILSON_SHIFT_RAYS.md#one-edge-on-an-open-strip) with one sweep, since the unmatched count is two for either parity. Consequently the expected squared chord change of each holonomy in its temporal frame is $2(1-\lambda^2)=O(1/D)$. The geodesic distance is at most $\pi/2$ times chord distance. With $\Delta$ denoting the change during this sweep, (7) gives
$$
       \|\Delta f_j-\Delta A_j\|_2=O(P^{-5}D^{-1/2}),\qquad
       \|\Delta A_j\|_2=O(D^{-1/2}).
$$
These estimates also hold on the ring by the relative comparison. Cauchy–Schwarz gives an error $O(P^{-5}/D)$ in replacing the ordinary pairing of two neighboring or identical changes by its free-strip version using $A$. All estimates on this interval are uniform.

### Why the adjacent term is necessary

The two free strips are independent. The initial and updated laws have equal marginals for the required readings, since every move in their dependence regions preserves the free-strip law. For the same radius the mixed pairing of $A$ equals $\lambda^4$. For immediate neighbors the equal-clock pairing is $\lambda^2$. In a mixed pairing at distance one, the unmatched count on an arm is one when the updated time is even and three when odd, by (6) of the [transport proof](WILSON_SHIFT_RAYS.md#one-edge-on-an-open-strip). Reversing which index is updated interchanges the two parities on both arms. Thus the two exponents are $e_j,8-e_j$ with $e_j\in\{2,4,6\}$. The free-strip formulas are
$$
 \begin{aligned}
   \mathbb E(\Delta A_j)^2&=2(1-\lambda^4)
                    = 8\mu_D/D+O(D^{-2}),\\
   \mathbb E\Delta A_j\,\Delta A_{j+1}
            &=2\lambda^2-\lambda^{e_j}-\lambda^{8-e_j}
                    =4\mu_D/D+O(D^{-2}).
 \end{aligned}                                                     \tag{8}
$$
Both terms contribute equally to (1) after multiplying the second by two.

In the range $J\le j\le N$ this gives $\mathbb E_0(\sum_{j=J}^N D_j)^2/(4P)\to\mu$ by (2), since $N/(PD)\to1/4$ and $J/N\to0$. The omitted initial sum has nonnegative squared norm. Its cross term with the retained sum has just one neighboring pair by (2), costing at most $8$ before division by $4P$ by Cauchy–Schwarz and unit normalization. This proves the lower limit. The upper limit follows from (3) and $R/P\to\mu$ by the known spectrum. This proves (6).

One may instead partition the $N$ segments into blocks of $w$ consecutive segments and at most one shorter remainder, and apply (3) with a separate component for each block, using the same sweep. If $w\to\infty$ and $w=o(N)$ the answer still tends to $\mu$. Keep just the complete blocks lying above $J$ for the lower bound. Compared to the same range without partitioning, each boundary costs $O(1/D)$ by (8) and (2), including its half weights. There are $O(N/w)$ boundaries. The resulting normalized error is $O(1/w)$. The upper bound follows from (3) as before.

## 5. Checks and remaining step

~~~sh
python3 -B -W error scripts/check_wilson_ray_response.py | diff -u data/wilson_ray_response.json -
python3 -B -W error scripts/check_wilson_ray_response.py --lean
~~~

The finite replay tests the dependency region, the neighboring covariance identity, sums on disjoint and overlapping intervals, ordinary versus mixed normalizations and the geometric coefficients of the two-dimensional control. The Lean file covers finite sums and inequalities. The integral identities and limiting arguments are written proofs for review.

In four dimensions the quantity still to lower bound is the ordinary expected squared change within the chosen intervals, divided by $4P$ after summing over intervals. Raw plaquette motion alone leaves the conditional prediction $W_j$ uncontrolled. We have no argument giving that lower bound uniformly as the period grows, and the continuum passage uses the specified upstream assumptions.
