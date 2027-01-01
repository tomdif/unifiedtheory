# Suppressing changes of the spatial center signs

23 December 2026 · Research proof for review · [Time blocks](WILSON_SYM27_TIME_BLOCKS.md) · [Fine potential](WILSON_SYM27_FLAT_POTENTIAL.md) · [Bridges](WILSON_SYM27_BRIDGE_COST.md)

## 1. Two estimates on a whole time ring

Use the regular probability measure proportional to $w$ of [the time-block argument](WILSON_SYM27_TIME_BLOCKS.md#1-statement-of-the-local-estimates), with sufficiently large fixed $m$, $n=2^k m$ and $b=b_k\to\infty$. Include also its time truncation with $D_0=\lceil C_0\sqrt b\rceil$, $C_0$ sufficiently large for the specified time periods. The comparisons here use that argument and its analytic hypotheses. Let
$$
       S_n=\int_0^\pi\sqrt{2v_n(x)}\,dx,\qquad
       0<S_{\min}\le S_n\le S_{\max}
$$
as in [the fine-potential calculation](WILSON_SYM27_FLAT_POTENTIAL.md#5-uniform-potential-facts). Write $\theta(l),d(l),\ell,u,R,\zeta,q_b$ as in the time-block argument. The eight spatial centers are elements of $\{0,\pi\}^3$, identified with $G=(\mathbb Z/2)^3$ by the sign at each winding. The group operation on the angles reflects chosen components about $\pi/2$.

Partition the time ring of length $T$ into deterministic consecutive blocks of $R$ to $2R$ steps. We use $\log T$ between two fixed positive multiples of $\sqrt b$. Fix small $\xi>0$. A seed is a clean block with $d(l)\le2\xi$ at every time in it, including its two endpoints. There is a single nearest center throughout a seed, by (4) of the time-block proof. Adjacent seeds have the same center. Count lengths by steps, so shared endpoints do not give an extra count.

* **Density.** For every fixed $\varepsilon>0$ the probability that more than $\varepsilon T$ steps are in nonseeds tends to zero, for any fixed $\xi$ as above.
* **Center stability.** For every small fixed $\delta>0$ there is $a<\pi/2$ such that when
$$
                      \log T\le (S_n-\delta)\sqrt b,                \tag{1}
$$
  with probability tending to one **all** $\theta(l)$ are within distance $a$ in maximum norm of the same center. The eight such events have equal masses by symmetry. We may take $a$ arbitrarily close to $\pi/2$ on the inside.

For the first assertion, (3) of the time-block proof about the identity on a whole ring gives a normalizing integral at least $q_b^T e^{-o(T)}$. In applying upper estimates discard one final block, paying $O_m(R(1+\log b))$ in log for losing its normalization. This leaves integrations in descending time order with the first spatial slice fixed, then integrated with probability Haar. Use the regular-region bounds of §2 there on all blocks, retaining at least part of the direct positive price on the discarded block if needed to absorb the word estimates. Use the uniform determinant upper bound (2) there with zero tilt. On a clean nonseed the distance of the initial commuting approximation from $\pi\mathbb Z^3$ is at least $\xi$ for large $b$. A dirty block costs at least as much per step. Thus nonseed length exceeding $\varepsilon T$ gives a loss $e^{-c_{\xi,m}\varepsilon T+o(T)}$, including a factor at most $3^{T/R}$ to specify the block types. The remaining cutoffs can be dropped after these bounds. This proves the density assertion. Neither this proof nor the proof of stability requires a union bound on all occurrences of a single face above $u$.

## 2. Lower estimates with prescribed endpoints

An interval of length $D$ has fixed spatial endpoints and fixed exterior guards of width $3\ell$ with chords at most $u$, including the spatial endpoint faces. Assume both angular triples within $2\xi$ of the same center. In comparisons use the anchors enlarged by $\ell$, as in §2 of the time-block proof. We will use $D\ge c R$ and at most a fixed number of interfaces, with room to keep all the collars between intervals. The interior has all time links between endpoints and all spatial links strictly between them.

The following is a useful bound for the interior integral with the regular cutoff:
$$
 q_b^D\exp\left[-C_m\xi\sqrt b-\frac{C_m b\xi^2}{D}
           -o_b(D)-o_b(\sqrt b+b/D)\right].                         \tag{2}
$$
It is a lower bound. The constants displayed can be chosen independent of small fixed $\xi$, while convergence of the errors may depend on it. In uses with $D\ge c'\sqrt b$ the last error can be replaced by $o_b(\sqrt b)$. For very large $D$ the term $o_b(D)$ has to be paid by a suppression of the corresponding original interval. Formula (2) is also valid for the integral with an identity strip of width $4\ell+1$ in the middle if the center is zero, where each link based on the strip has chord at most $b^{-9}$ from identity. In this latter use $D$ is comparable to $\sqrt b$.

Here is a construction and cost check. Use the center operation to work at zero. Allocate a length
$$
                   q=\min(\lfloor D/4\rfloor,\lceil\xi\sqrt b\rceil)
$$
at each end. At each endpoint use [the seam projection path](WILSON_SYM27_BRIDGE_COST.md#3-a-path-between-two-fixed-spatial-slices) with projection length $r'=\min(\lceil b^{1/4}\rceil,\lfloor q/4\rfloor)$. Its initial sorting error costs $O_m(bu^2)$, its adjustment to a commuting triple costs $O_m(b r'u^2+b u/r')$. The projection path keeps spatial commutator chords $O_m(u)$ and the maximum temporal error tends to zero. The resulting three angles have absolute values $\le 3\xi$ because all line angles in each direction differ by $O_m(u)$ by rectangular fillings and the approximation is $O_m(\sqrt u)$. After distributing the seam angles evenly spend a fixed fraction of $q$ moving them to zero, for a temporal cost $C_m b \xi^2/q$. All these fields are regular with slack. The first and projection costs, including the guard prices, are bounded by
$$
 C_m(\ell b^{2\zeta}+ b^{1/4+2\zeta}
                       +b^{1/2+\zeta}/r')=o_b(\sqrt b+b/D).
$$
In fact when $r'\asymp D$ use $b^{1/2+\zeta}=o(b)$, and when $r'$ is of order $b^{1/4}$ or $\xi\sqrt b$ use the $\sqrt b$ term. The displayed error for $D\ge c'\sqrt b$ is $o_b(\sqrt b)$.

Around the end pieces allow spatial caps of radius $c b^{-1/2}$ and free intermediate time gauges as in [§4 of the Haar comparison](WILSON_SYM27_BRIDGE_COST.md#4-comparing-the-two-conditional-integrals). Use caps of radius $b^{-10}$ at the joins and the final time connection in each frame. The price relative to $q_b^{2q}$ is at most $C_m(q+\log b)$ in log in addition to a constant times the preceding curvature costs. Indeed each free spatial slice contributes the power $b^{-9m^3/2}$ of $q_b$, apart from the fixed joins. The contribution to the action from the cap errors is $O_m(q)$ by the upper squared-face price. Use the collar estimate of §2 of the time-block proof at the joins. There is no factor $q\log b$ in this comparison.

On the remaining interval use (3) of the time-block proof at the identity, with relative log loss $o_b(D)+O_m(R+\ell b^{2\zeta})$. If an identity strip is requested, replace a central part of length $O(R)$ by spatial and time-link caps of radius $b^{-10}$ in identity frames, costing $O_m(R(1+\log b))=o_b(\sqrt b)$. The neighboring pieces can use a fixed gauge on the join, as in that proof. The exterior guards and all crossing faces are regular. In particular the construction is in the prescribed conditional domain. Since $b\xi^2/q\le C(\xi\sqrt b+b\xi^2/D)$, this proves (2).

For later use we record a variation. For any $\epsilon>0$ choose a fixed $L=L(\epsilon,m)$ large enough, and take $D=\lceil L\sqrt b\rceil$. If the endpoint signs differ in **one** coordinate, after the two end adjustments insert the path of [§7 of the time-block proof](WILSON_SYM27_TIME_BLOCKS.md#7-a-path-with-one-change-of-sign) with padding at its two ends. For every sufficiently small fixed $\xi$ this gives the following bounds for the regular integral $J$ on such an interval:
$$
 \begin{array}{ll}
 J\ge q_b^D e^{-\epsilon\sqrt b}
     &\text{matching endpoint centers, optionally with the strip at zero},\\
 J\ge q_b^D e^{-(S_n+\epsilon)\sqrt b}
     &\text{one center sign different},\\
 J\le q_b^D e^{\epsilon\sqrt b}
     &\text{any endpoint center signs}.
 \end{array}                                                        \tag{3}
$$
For the first line the optional strip is used when both centers are zero. In the second line use a path accuracy smaller than $\epsilon/4$ and choose $\xi$ to pay the end costs from the remaining margin. For the upper bound divide into blocks, dropping at most one at the fixed right end and using (2) of the time-block proof at zero tilt. The guard costs, lost powers at the right end and choices of types contribute $o_b(\sqrt b)$. The estimates in (3) use the same exterior anchor convention for all signs. Harmless $o(1)$ endpoint variations can also be allowed by making the original $\epsilon$ smaller. The center transformations of an exterior piece affect no internal curvature or Haar measure of that piece.

## 3. The cost of a return or a change

Take a maximal run of successive nonseed blocks bounded by seeds, possibly the same seed on the two ends. Include an extra third of each adjacent seed, rounding to an integer number of times, leaving the middle third untouched if both sides of a seed are used. With $D$ the resulting interval length, its exterior guards meet the preceding conditions, and the whole nonseed run has length at least $c D$ for a fixed $c>0$. Call a run exceptional when, starting with center $g$ in the first seed, some angle on the interval has distance at least $a$ from $g$ in a coordinate. In particular a change of the center across the run is exceptional. All estimates are for fixed exterior with the endpoint signs specified.

We show that after matching the endpoint centers by an exterior flip if necessary, the old integral of an exceptional run is at most
$$
          \boxed{\displaystyle
             e^{-(S_n-\delta/2)\sqrt b-c_*D}
                       \ \text{times the replacement integral}}       \tag{4}
$$
for some fixed $c_*>0$. Only the interval anchors in §2 are used in (4). This assertion compares given end data, and does not assume that a flip at just one end extends consistently around a ring. That issue is handled in §4. The fractions of $\delta$ can be decreased as needed before fixing $a$ and $\xi$.

### 3.1 A smooth weight in one coordinate

Choose a symmetric slope $P_n'(x)=P_n'(\pi-x)$ satisfying (10) of the time-block proof, supported away from the endpoints, $P_n(0)=0$, and choose $a<\pi/2$ so that
$$
          P_n(\pi)\ge S_n-\delta/16,\qquad
                  2 P_n(a)\ge S_n-\delta/16 .                        \tag{5}
$$
One can do so uniformly in $n$. The family $\sqrt{2 v_n}$ is uniformly bounded and equicontinuous and has a common positive lower bound on each fixed interior interval. Cut it down a small fixed amount, multiply by a symmetric cutoff supported in the interior and smooth with a fixed sufficiently narrow symmetric kernel. For example first take $(1-2\rho)(\sqrt{2v_n}-\tau)_+$, convolve with a kernel on the real line after zero extension, then apply the cutoff. Take $\rho,\tau$ small and the smoothing radius so small that the change of the positive square root on the kernel support is less than $\tau$ on the support of the cutoff. This ensures the pointwise upper bound in (10). The integrated losses and the short missing segment to the midpoint can be made less than $\delta/16$. The second derivatives of $P_n$ have a common finite bound. Choose $\xi$ sufficiently small that both center neighborhoods are in the constant regions of $P_n$.

For opposite signs in some coordinate choose that coordinate and the sign of (9) in the time-block proof so that the tilt accumulated on the nonseed run is $P_n(\pi)\sqrt b$. Indeed both spatial slices bounding the full nonseed blocks are at seed endpoints. For equal end signs and an excursion, use the coordinate that reaches the threshold $a$ measured from its initial end. Increase the tilt up to a witnessing time and reverse its sign thereafter. Symmetry gives at least $2P_n(a)\sqrt b$ in total by telescoping. If the turn is inside a clean block, move the turn to a boundary of that block, losing only $O_m(\sqrt b R u)=o_b(\sqrt b)$ by (4) of the time-block proof. If the turn is inside a dirty block use the two signs on the corresponding subintervals of that block, which is allowed by its dirty estimate.

All choices of coordinate, direction and witness time cost at most $C(D+1)$ in multiplicity. For each choice multiply by the indicated exponential weight, bound the weighted integral and divide by the uniform lower bound on that weight on the event. Clean nonseeds now pay $c_{\xi,\rho,m}$ per time and dirty blocks pay at least this much. The first and last clean thirds use the trivial bound with a loss of at most $O_m(R(1+\log b)+\ell b^{2\zeta})$ in log, including the corresponding missing factors of $q_b$. Specifically the two thirds are subsets of clean blocks, with the outer endpoint slices fixed. One integrates the nonseed blocks, including their last spatial slice, with the initial slice fixed. Other variables in the two thirds cost at most one in Haar after bounding their action. When the restrictions on those thirds are dropped for integration, any use of their angle or clean bounds has already been made on the event itself. The choices of clean and dirty pattern contribute at most $2^{D/R+1}$. Absorb this and $C(D+1)$ by a fraction of the length cost and an $o_b(\sqrt b)$ term. The upper bound on the exceptional integral is consequently
$$
 q_b^D \exp[-(S_n-\delta/16)\sqrt b-c' D+o_b(\sqrt b)]              \tag{6}
$$
for a fixed $c'>0$ which may depend on $\xi$. This includes the guard errors of §2.

For $D\ge d_0\sqrt b$, where $d_0>0$ is a small fixed constant chosen below, (2) and (6) prove (4) after taking $\xi$ small enough to have $C_m(\xi+\xi^2/d_0)<\delta/8$, and then taking $b$ large. The $o_b(D)$ term is absorbed once $c'$ is fixed.

### 3.2 Short intervals

Choose $a$ bounded below by $\pi/4$. On an exceptional interval with $\xi$ small, (4) of the time-block proof and Cauchy–Schwarz force a sum of squared temporal chords at least $c_m/D$, independently of $\xi$. Use only the direct term after paying the remainder costs as in §2 of that proof. Reserve half the remaining temporal price for this lower bound. With the other half, integrate the spatial slices in descending order using the triangular time-face argument of [the Haar comparison](WILSON_SYM27_BRIDGE_COST.md#4-comparing-the-two-conditional-integrals). It gives at most
$$
           q_b^D \exp[-c_m b/D+C_m D+
                                O_m(\ell b^{2\zeta}+\log b)]
$$
since all but one spatial power of $q_b$ is recovered. The constants here are independent of small $\xi$. First take $d_0$ so small that for $D<d_0\sqrt b$ even half the negative price beats $(S_{\max}+1)\sqrt b+C_m D$. Then take $\xi$ small enough for (2) to cost less than the remaining margin, including its $C_m b \xi^2/D$ term. Take $b$ large and decrease $c_*$ if necessary. This proves (4) also here, with a common order of choices for both lengths.

## 4. Closing the ring without a twist

We may restrict to rings with a seed by the density assertion. The nonseed runs with different signs at their endpoints carry a nonzero vector in $G$, the difference of the two signs. The sum over all such runs is zero by going around the ring. If there is any exceptional return with the same endpoint signs, select just that run. Otherwise any failure of center stability gives at least one nonzero vector, and among the exceptional runs we can select a nonempty subset of at most four with sum zero. Indeed a minimal dependent subset of nonzero vectors in a three-dimensional vector space over $\mathbb F_2$ has at most four elements, with all coefficients one. If there are three or fewer, use the sum around the ring. This also describes why a single isolated sign change cannot simply be erased from a periodic configuration.

The enlarged intervals of these $h\le4$ selected runs are disjoint and separated by at least a middle third of a seed. On the exterior gaps apply constant spatial center transformations successively so that the two endpoints of every selected interval have the same center after transformation. This is consistent by the zero-sum property. For a specified list and endpoint signs these are fixed product-Haar bijections on the exterior variables, including the endpoint spatial links. All faces wholly in the exterior are unchanged in chord. The more distant exterior action changes by at most $O_m(h b e^{-c\ell})$ by §2 of the time-block proof.

For clarity on the factorization used here, each sum of interval and collar anchors may be evaluated on a completion clamped beyond another exterior guard of width $\ell$ at either end. For any two such completions on the regular domain the error summed over these anchors is $O_m(b e^{-c\ell})$ by summing from the two ends. Exterior anchors outside the collars can likewise be evaluated by clamping to their own exterior gap. For an exterior gap the summed error is bounded by the two geometric tails starting at $\ell$. The regular cutoff is local and has the enforced collars. Thus at fixed exterior we can integrate on separate intervals with a total log error $o(1)$ for this fixed number. Dropping all additional event restrictions after taking the bounds in (4) is allowed for upper estimates. For lower estimates the simultaneous constructions meet the original regular cutoff. Integrate in the transformed exterior variables. This bounds the probability of the specified exceptional events by the product in (4) times $\exp(o(1))$. It needs no injection on the interiors and no temporal twist in the original measure.

For each selected run there are at most $C T$ choices of starting block. Given the start, summing $e^{-c_* D}$ over possible lengths is bounded by a fixed geometric sum. The finite sign choices cost a constant per run. The total probability is bounded by the probability of having no seeds plus
$$
                  C\sum_{h=1}^4
                         (C T e^{-(S_n-\delta/2)\sqrt b})^h=o(1)
$$
by (1). A ring with a seed and no exceptional run stays in the required tube around that seed's center. This proves center stability. The exponential cost is charged per selected run, so the length sum does not change the coefficient of $\sqrt b$ in the time range.

