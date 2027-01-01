# A gap at fixed dyadic spatial lengths from the radial flow

26 December 2026 · Conditional proof for review · [Exact radial representation](WILSON_RADIAL_EXACT.md) · [Earlier quiet cuts](WILSON_SYM27_QUIET_SLICES.md) · [Earlier fixed-size argument](WILSON_SYM27_FIXED_VOLUME.md) · [Limiting traces](WILSON_PERIODIC_TRACE_LIMIT.md)

## 1. Result and improvement in the count

Use the radial Wilson scale prescription, with the ordinary bare gauge-invariant transfer including all sectors. Let $\gamma_B(\mathbf n)$ be the log gap per tick. Assume the estimates leading to the exact representation in the first link. Let $B=b_0$ and let $b_K$ lie in a fixed compact interval sufficiently far into the weak region, with the running bounds of the radial construction along the trajectory. For an integer spatial triple $\mathbf m$ put $V=m_1m_2m_3$. We obtain
$$
       \boxed{\displaystyle
         2^K\gamma_B(2^K\mathbf m)
               \ \ge\ \exp[-C V^4(1+\log V)^2] .}                    \tag{1}
$$
Use spatial sizes for which the transfer is defined. Only the stages through which the integral is actually blocked require the period bounds. The constant depends on the terminal interval and fixed proof parameters. For a cube this gives $m^{12}(1+\log m)^2$ in the negative exponent, compared with $m^{12}(1+\log m)^5$ in [the earlier construction (1)](WILSON_SYM27_FIXED_VOLUME.md#1-proposed-result). The improvement comes from counting grades of **all generations together**. It is independent of the choice between the two pin laws when both satisfy the quoted hypotheses.

In particular, under the [trace limit](WILSON_PERIODIC_TRACE_LIMIT.md), at each fixed dyadic spatial triple the largest entry is simple. Indeed apply (1) to $K=n-r$ with $2^r X$ integral and $r$ fixed sufficiently large, so $b_{n-r}\to t_r$. Multiply (1) by $2^r$ before passing to the limit. This is an assertion about fixed spatial volume. No lower bound uniform in large spatial volumes follows from (1).

## 2. Cost of carrying old grades

Recall $j(P)$ is the grade of a retained label. When a label is formed, let $\operatorname{old}(P)$ be the collection of previous retained labels in its component. In the retained record define
$$
         A(P)=\sum_{Q\in\operatorname{old}(P)} (j(Q)+A(Q)).
$$
At initialization this sum is zero. The grade of $P$ is at least the sum of the grades of its old labels. This definition counts only the actual retained ancestry, not a history that might have entered the value of a smooth coefficient. In the latter case there is no record to avoid at a cut.

Let $\delta$ be the grade increment and $\sigma$ the compensated decrease. The per-site majorant in [the radial iteration §3](WILSON_RADIAL_EXTENSION.md#3-summation-and-the-term-with-no-extra-price) can be strengthened to
$$
       \sup_z\sum_{P:\,z\in C_P,\,j(P)=j}
                     z_P^* e^{\rho A(P)}\le e^{-\delta(j+1)x_i},
                  \qquad \rho=\delta\sigma/8.                         \tag{2}
$$
To prove it, weight the retained-component majorant by $e^{\rho A(P)}$. In each old entry $Q$ in it replace the previous majorant by $z_Q^*e^{\rho A(Q)} e^{\rho j(Q)}$. At old grade $j$ and $1\le m\le j$ old marks, the first two factors have the inductive estimate before the last $e^{\rho j}$. Use [the weighted component calculation (5)–(7)](WILSON_SYM27_GRADED_GAS.md#2-numbers-for-one-decreasing-parameter-step). After weighting, its $j$-dependent exponent, apart from the $m$ charges and the per-entry costs already paid there, is bounded by
$$
        \delta(x_{i+1}-x_i)j+3\theta(j+m)+\rho j
           \le -\delta\sigma j/8,\qquad \theta=\delta\sigma/8 .
$$
This still sums uniformly. The same counting estimate therefore applies to the inflated activities, with identical gains on components retaining a new mark. Only the retained estimate is being strengthened. All source and contact calculations keep their original bounds and the final numerical single-label multipliers can only decrease a majorant. This proves (2) by induction. It does not change the law.

Take two independent rings at level $K$ with times $T$ in these units. On each ring write $J_r$ for the total grade of the $r$-th generation back in the ancestry of the current retained family, $J_0$ including the family itself. By (2),
$$
    \Pr\left\{\sum_{r=0}^K J_r>C_1 V T\right\}\le e^{-VT}.             \tag{3}
$$
Indeed the sum is $\sum_{P\ {\rm present}}(j(P)+A(P))$. Insert the exponential of a small fixed positive multiple of this sum in the integral. Dropping exclusions in the majorant gives a factor at most $\exp(C VT)$ by (2). On the fixed compact terminal interval the ordinary corrections, optional factors and allocated error are bounded in log by $C VT$, and the leading price is nonnegative. A uniform denominator $\exp(-C VT)$ after removal of the common scalar follows by the empty family and fixed small Haar caps around identity. Apply exponential Markov. Since $J_{r+1}\le J_r$, on this good event
$$
                         J_r\le C_1 VT/(1+r).                         \tag{4}
$$
The bound applies only to labels reached by following terminal records. New free components discovered while sampling in reverse will be counted separately.

## 3. Many locations with no retained footprints and small curvature

First assume $\min m_i$ exceeds the fixed terminal size requirements and $V$ is large. Use
$$
 \begin{aligned}
    L&=1+\log V,\qquad h=\lceil\log_2(C_2 V)\rceil,\qquad l=K-h,\\
    M_i&=2^h m_i,\qquad M=2^{3h} V,\qquad t=2^h T,\qquad
                          P_*=M L^2 .
 \end{aligned}
$$
Here $M$ is a spatial **volume**. Treat $K\ge h$ first. Then $b_l\asymp L$ and $P_*=O(V^4 L^2)$. The implicit constants in $b_l\asymp L$ are uniform for every fixed $C_2$ once $V$ is sufficiently large depending on $C_2$. Choose $u_0>0$ small enough for the spatial gauge argument below. Use windows of radius $W=\lceil A_0 L\rceil$ of full spatial cross-section in the two rings at matching locations at level $l$, separated by $5W$ to $10W$ along time and clear of the origin. Take all required fixed margins within this width. We claim that with probability at least $1-C e^{C_3P_*}/T$ at least $T e^{-C_3 P_*}$ inner windows are quiet in both rings, for $T$ sufficiently large compared with $e^{C_3P_*}$, increasing constants. Here quiet means that the inner window has no occupied cells of retained footprints and all based faces have chord $\le u_0$. Its radius may be any prescribed fixed multiple of $b_l$ by increasing $A_0$.

For detail, write $I_r$ for a window projected $r$ times onto the level $l+r$. It has at most
$$
                      C M\,2^{-3r}(1+W2^{-r})                        \tag{5}
$$
cells. Take a fixed number $a$ of last reverse steps as in [the quiet argument §2](WILSON_SYM27_QUIET_SLICES.md#2-fixed-number-of-local-refinements). On the projections $I_r$ for $0\le r\le a$ require absence of retained footprints, and for $1\le r\le a$ require absence of free footprints in the reverse step there and physical displacements bounded by a fixed small $\zeta$. To see sufficiency for the radial model, on the interior of $I_a$ the witness invariant gives face chords at most $\tau$ when there are no marks. Complete the time interval by clamping and use spatial periodicity. The stationary bound $C4^{-a}\tau$ of [the radial construction](WILSON_ISOTROPIC_SADDLES.md#1-statement-and-scope) is less than $u_0/4$ on taking $a$ sufficiently large. For this fixed number of steps the Lipschitz constants of the truncated maps are bounded, and their errors on regular completions cost $O_a(e^{-c b_l})$. A small enough $\zeta$ and a wide enough window therefore suffice. No large-link selection occurs there, and the restored gauges preserve the face chords.

At level $l+r$ with $0\le r\le a$, a grade-$j$ known label has a covering by $j$ balls of radius $C b_{l+r}$. Each ball hits at most $C_a(1+b_{l+r}/W)$ of the projections at this level, counting the circular time positions only. By (4), on the good event of the two rings the number of candidates removed by **all already recorded** labels at these levels is at most
$$
                  C_a'\sum_{r=0}^a VT/(1+h-r)\le C_4 VT/L .
$$
There are at least $c\,2^h T/W$ candidates. Choose the fixed $C_2$ large enough after the width coefficient so at least half remain. This is why the extra factor $L$ in the number of subdivisions used in the earlier proof is no longer needed.

For clarity we supply the remaining probability estimates. Run the two reverse samplers step by step from $r=h$ to 1. At each step discard candidates hit on $I_r$ by a newly exposed free footprint. Old labels in this component have projections inside that footprint. Therefore a later hit by a retained descendant either was counted in (4) or its candidate has already been discarded. The occupancy bound [of the exact proof (7)](WILSON_RADIAL_EXACT.md#4-exact-iteration) holds given any subcollection at the current step. Using independent uniforms for successive decisions dominates the chosen entries by independent Bernoulli trials with the indicated upper probabilities $t_C$. The candidate list from the previous stages is by then fixed. The chance for a single candidate to be unhit by these trials in both rings is at least
$$
              p_r=\exp[-C M\,2^{-3r}(1+W2^{-r})]
$$
by (5), the incident sum bound and $\log(1-y)\ge-2y$ at $0\le y\le1/2$. Trials for a single component can affect multiple candidates. The number $n_C$ they can affect is at most $C(1+2^r(1+b_{l+r}j_C)/W)$ by the diameter bound and the original spacing. The variance of the number unhit is at most $\sum_C t_C n_C^2$ by exposing independent trials and summing conditional variances of expectation increments. The bound (7) there gives at most $C(1+V)^p T$ for this sum, since all widths and $2^h,M$ are polynomially bounded in $V$. From a list of $N$ candidates at least $Np_r/2$ thus survive except with conditional probability at most $4C(1+V)^pT/(Np_r)^2$.

At the final $a$ steps also impose the displacement requirement on each surviving projection. All its vectors are free, the other pins being fixed. The probability given all vectors off it is at least
$\exp[-C(1+b_{l+r-1})|I_r|]\ge e^{-C P_*}$.
The regular potential oscillates by at most $C b$ per vector by the bounded gradient at zero, the compact radius $O(\sqrt b)$ and the Hessian rows. The extra tilt has an incident bound by (6) of the exact proof. The desired smaller fixed angular balls have a fixed positive volume fraction in the full balls and may be chosen with compact weight one. This proves the estimate for both rings. The relevant windows for these fixed $r$ are disjoint. Successive exposure therefore dominates independent success trials of probability $e^{-C P_*}$ from below, giving at least half that proportion except with conditional probability at most $4 e^{C P_*}/N$ when the current list has size $N$.

The sum of $-\log p_r$ is $O(M(1+W))$, and the fixed number of displacement tests loses $O(P_*)$ in log. The extra factors of two cost $O(h+a)$. Thus until a failed count every list has at least $T e^{-C P_*}$ entries. Summing the preceding failure probabilities including (3) proves the claim with enlarged constants, as in [the earlier proof §§4–5](WILSON_SYM27_QUIET_SLICES.md#4-previously-unexposed-components). This establishes a probability under the level-$l$ marginal by the exact reverse sampling identity. Later choices of cuts will not depend on a hidden history.

## 4. A detectable cut and the transfer comparison

We spell out the uses of the lattice geometry and action in [the earlier fixed-size switch §§2–5](WILSON_SYM27_FIXED_VOLUME.md#2-a-spatial-gauge-estimate-independent-of-the-period). A spatial slice with maximum face chord $u_0$ has a gauge with all spatial link chords at most $C\sqrt{u_0}$, provided the three periods are at least $4\lceil u_0^{-1/2}\rceil$. The brick argument there applies to unequal periods. Each axis separately is divided into intervals of lengths $p$ to $2p$ with $p=\lceil u_0^{-1/2}\rceil$. Ordered local frames have chord errors $O(pu_0)$, and the comparison gauges are filled successively on edges, faces and three-cells in $S^3$. On the rescaled boundaries of dimension at most two their Lipschitz images miss a ball of fixed radius, by the covering estimate $C\epsilon^{3-(d-1)}$ for the volume of an $\epsilon$-neighborhood in $S^3$ at dimension $d-1$. Stereographic extension gives edge increments $O(1/p)$ at each stage. Thus choose $u_0$ so small that the bound, including a fixed extra margin, suffices for all unmarked tests. Existence of this margin follows from the witness threshold $\tau_w>0$. Since $\min M_i\ge2^h$, the period requirement holds for large $V$.

Choose $w=\lceil A_1 b_l\rceil$ large enough to include the fixed record and contact widths, the smooth caps, and the tails specified below. Use the candidates above with sufficiently wide inner windows. Qualify a candidate if simultaneously on both copies there is no retained footprint within time distance $8w$ of its center, and at the spatial endpoint slices at distances $4w$ and on guards of width $w$ outside, the faces entirely in the exterior have chord $\le u_0$. Quiet locations qualify. The interiors are the open intervals between the endpoint slices, including the time links joining them and excluding endpoint spatial links. Condition on all exterior data and retained families with their records. Qualification is then fixed. Actual **success** requires in both copies no occupied footprint within $3w$ and all links based within $2w$ in a chord cap of radius $\xi=e^{-A_2 b_l}$ about identity.

At any qualified location the conditional probability of success is at least $e^{-C P_*}$ even given all other interiors. Indeed set interior spatial links to identity, the time links at the first and last layers to implement the respective endpoint gauges, and all other time links to identity. This does not interpolate the endpoint gauges across space-time. Each new adjacent temporal face has the small chord bound in the corresponding gauge. Allow caps of radius $\xi/2$ at all changed links. All affected witness tests are satisfied in these caps. The label and contact neighborhoods do not read any changed links. The ordinary action change is bounded by $C M(1+b_l)(1+w)$, using the bounded prices and corrections near the replacement and exponential tails far away. For the clamped regular correction, agreement in a central cube gives identical smaller choices or exponentially close larger ones. The small smooth terms have finite caps. For the residual norm (2) of the exact proof, allocate at sites inside and outside the interval as in its cut argument. The extra log change is at most $C M(w+1+H b_l+\lambda^{-1})e^{-D x_l}$. The cap volume costs at most $C M w(1+|\log\xi|)$ in negative log. Comparing any allowed filling with these caps proves the conditional lower bound. Consequently for $T=\lceil e^{C_5 P_*}\rceil$ with $C_5$ large, the probability of **some** success tends to one as $V\to\infty$. Use the count of qualified candidates and the conditional failure bound $(1-e^{-C P_*})^N$ on $N$ qualified interiors.

Use the first success in a fixed list, whether qualified or not. Permute the two suffixes starting at that center, closing across copies to make one ring of length $2t$. Only the two adjacencies before the center change. Each time link travels with its base. The simultaneous success tests are invariant under swapping the data of the two copies at corresponding times, so the inverse operation finds the same center. On every piece of the injection the product Haar variables are permuted, and all discrete choices and record kernels transport exactly on the two uninterrupted arcs by [the cut proof §5](WILSON_RADIAL_EXACT.md#5-using-short-intervals-at-two-time-periods). The new adjacencies have the unmarked margin. The cost of the error terms is $o(1)$ since
$$
      M(1+b_l)e^{-D x_l}
                       \le C 16^h(1+h)e^{-D\sigma h}=o(1).
$$
For the ordinary terms at distance greater than $w$ use their tails, giving $C M(1+b_l)e^{-c w}$. Within $w$ the two configurations are in the identity caps on a further neighborhood of width $w-O(1)$. The convergent word and derivative estimates and the consecutive-clamp comparison bound their per-site deviations from the identity values by $C(1+b_l)(\xi+e^{-c' w})$. The identity values agree. For $g^\#$ use the actual first derivatives within the full cap, as in [the small-source estimate (4)](WILSON_SYM27_SMALL_SOURCES.md#1-the-two-spatial-estimates), since the absolute bound alone can be too large after summation. As $M=O(V^4)$ and $b_l\ge c_0 L$, choose $A_1,A_2$ large enough to give total log cost $o(1)$. These choices precede $A_0,C_2$ of §3. No cut with an undetected failure is used.

Write $\mathbf n=2^K\mathbf m$ and $s=2^K T$. The exact scalar of the joined ring is the square of the shorter scalar. By integration of the injection,
$$
               (1-o(1)) Z(\mathbf n,s;B)^2
                                  \le e^{o(1)} Z(\mathbf n,2s;B).
$$
In Perron units the left-to-right ratio of the two bare partition expressions is at least $z_B(s;\mathbf n)\ge1+e^{-s\gamma_B(\mathbf n)}$. For large $V$ it is less than $1+e^{-1}$. Hence $2^K\gamma_B(\mathbf n)\ge1/T$, proving (1) in this range.

## 5. Remaining sizes

If $K<h$ the elementary transfer minorization gives $\gamma_B(\mathbf n)\ge e^{-C B\prod n_i}$. The temporal factor lies between this positive constant and one after factoring out the spatial half weights in the kernel, including after gauge averaging. The ground-state transform thus has a common minorant of this mass by the normalized product of the half weight and leading eigenfunction. This gives the bound by oscillation contraction as in [the earlier proof §6](WILSON_SYM27_FIXED_VOLUME.md#6-original-transfer-and-the-other-sizes). Here $B\le C(1+h)$ and $\prod n_i\le M$, sufficient for (1).

If a terminal side is too short, stop a fixed $q$ steps earlier, replacing $\mathbf m$ by $2^q\mathbf m$ and $K$ by $K-q$. One $q$ works for all integer triples: the upper bound on $b_{K-q}$ grows only linearly in $q$, and $2^q\min m_i\ge2^q$. Use an original lower threshold high enough that these earlier indices remain admissible by the compensated bounds. This only changes the constants of (1). For $K<q$ use the elementary bound with bounded $B$.

For the finitely many remaining integer triples with bounded volume and permissible terminal size use an arbitrarily large but fixed $h$ first. Now $M=8^h V$ and $b_l\asymp h$. The number of candidates is at least $c2^h T/h$, while (3) removes at most $C_V T$ by the original count. The cost at the seam can be made less than $1/10$ by the exponential estimates, increasing the fixed width and cap coefficients before $h$. At this fixed $h,V$ the failure estimates of §§3–4 go to zero as $T\to\infty$ uniformly in $K\ge h$. Take a fixed $T$ giving success with probability at least $9/10$. Since $e^{1/10}/0.9<1+e^{-1}$ this proves a positive bound in $2^K$ units. The finitely many excluded depths again have the elementary estimate. Enlarge the constant to cover the whole finite list.

The resulting clocks grow exponentially in a power of spatial volume. The argument rules out a collapsing top pair at a **fixed dyadic** spatial triple along these refinements. The estimates do not keep the first energy away from zero as that triple grows, and the clocks do not meet the uniform short-time test of [the limiting trace proof §5](WILSON_PERIODIC_TRACE_LIMIT.md#5-a-sharp-alternative-for-one-observable).

