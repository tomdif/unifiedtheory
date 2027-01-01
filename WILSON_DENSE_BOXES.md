# Rare signals on full boxes of Wilson links

[Progress](WILSON_MASS_GAP_PROGRESS.md) · [Variable collar](WILSON_VARIABLE_COLLAR.md) · [Box densities](WILSON_BOX_SIGNALS.md) · [Scattered links](WILSON_SCATTERED_LINKS.md) · [Sparse comparison](WILSON_SPARSE_LINKS.md) · [Reflected transfer](WILSON_SLAB_PERIODS.md)

This is an analytic implication of the **uniform** inward and outward collar estimates stated in §2. With that input the cost in the log of a density bound is proportional to the total volume of the observed boxes. The readings can use every raw link in each box, including all overlapping loops. The estimate is relative to the reading's own variance, even for indicators of arbitrarily rare events.

## 1. Result

Use the ordinary isotropic $SU(2)$ Wilson law on the four-dimensional periodic cube of side $n\ge b$ in ticks, with $b$ sufficiently large. Haar measure on each positive link is probability Haar, and
$$
    X_f=b\,d(U_f),\qquad
    d(U)=1-\tfrac12\operatorname{Tr}U=\tfrac12|1-U|^2
$$
in unit quaternions, with one orientation per plaquette. Use minimum periodic sup distance between vertices, and between sets of endpoints for link sets. Let $1\ll L\le\lfloor(b/2)^{1/29}\rfloor$ be integral.

Fix $0<\alpha<1$ and take
$$
 0<\tau<\min\{1/4,(1-\alpha)/(3-\alpha)\},\qquad \zeta=\tau/4 .
$$
A record $X$ consists of the links of finitely many translated lattice boxes $Q_{s_i}=[-s_i,s_i]^4$ of integer radii $s_i\ge1$. Write
$$
                      D=\sum_i(s_i+8)^4.
$$
Use concentric enlargements of radii $M_i=K_\tau(s_i+8)$ for the fixed integer $K_\tau$ of §2. Require $M_i\le L$ and pairwise distance at least three between the enlarged boxes. Constants denoted $C_\alpha$ below use one fixed choice of $\tau$ and may increase from line to line.

Let $F$ be a real function of the record with $0<\operatorname{Var}_n F<\infty$, depending only on links in a time slab of width $w$ ticks, $n-2w\ge16L$. Only the links used have to lie in this slab. With the [touching reflected measure](WILSON_SLAB_PERIODS.md#2-proof-at-arbitrary-coupling) and signed tick energy $E=E_i-E_j$,
$$
 \boxed{\displaystyle
 \frac{\nu_{F-\mathbb E_nF}(E\le\theta)}{\operatorname{Var}_n F}
 \le \min\{1,\ L^{-\alpha}\exp(8L\theta+C_\alpha D)\},
                    \qquad \theta\ge0 .}                            \tag{1}
$$
The band includes downward and zero transitions at all absolute energies. Section 5 also gives a comparison with arbitrary information from links at distance at least $L$.

In particular take $L=\lfloor(b/2)^{1/29}\rfloor$ and $L\theta=O(1)$, including $n\theta=O(1)$. Suppose
$$
                          D=o(\log b)
$$
and the enlarged boxes are separated eventually for **each fixed tolerance** above. Then $M_i\le L$ eventually for each such choice, and the fraction in (1) is at most
$$
                         b^{-1/29+o(1)} .                           \tag{2}
$$
Take the upper limit of the logarithm divided by $\log b$ for each fixed $\alpha$, then let $\alpha\uparrow1$. For example, a single box of radius $o((\log b)^{1/4})$ is allowed without any separation condition. For multiple boxes a sufficient spacing is that the minimum of the center distances divided by $s_i+s_j+16$ tends to infinity. Under separation for only one fixed tolerance, use (1) at that tolerance.

## 2. The geometric input and its consequences

Write $I$ for the sum of $d(U_f)$ over the indicated faces, without $b$. The input from [the variable collar estimate](WILSON_VARIABLE_COLLAR.md) is the following. For every $t\ge16$ and **every** field on $\partial Q_t$ set
$$
                    e_t=\sum_{f\subset\partial Q_t}|1-U_f|^2 .
$$
There is an outward extension agreeing on the shell up to a vertex gauge and equal to identity from radius $2t$ outwards. There is also an inward extension agreeing up to gauge and equal to identity on $Q_{\lceil t/2\rceil}$. Each costs at most $C t e_t$ on added faces with an absolute constant. A shell gauge can be extended by identity at all vertices strictly on the retained side, preserving every retained plaquette price. These are two separate trials. Their shell gauges need not agree. The bound here must hold without a smallness restriction on $t e_t$.

In one core choose a tree rooted at $x=(s,0,0,0)$. For each chord $e=uv$ off this tree put $q_e=T_u U_e T_v^{-1}$, with $T_v$ the tree transport from $x$ to $v$. In its enlarged box let $H$ be the full value of $I$, including boundary faces, and define
$$
 A(q)=\min_{U:\,q(U)=q} H(U),\qquad
 B(W)=\min_{U:\,U|_{\partial Q_M}=W} H(U)
$$
where $W$ gives the boundary links. All minima exist by compactness. Both are continuous since one can solve for the chord edges at fixed tree links and for the boundary links directly. Simultaneous conjugation of a tuple leaves $A$ unchanged.

Take $N$ a sufficiently large integer depending only on $\zeta$ and the collar constant. Set
$$
 R_j=8^j(s+8),\qquad 0\le j\le 2N,\qquad
       M=R_{2N},\qquad K_\tau=8^{2N}.
$$
In either group $0\le j<N$ or $N\le j<2N$, for every field in the box there is a shell $2R_j\le t\le3R_j$ with
$$
                              t e_t\le 6H/N .
$$
Indeed the candidate face sets are disjoint, their summed squared chords are at most $2H$, and each interval has harmonic sum at least $1/3$. The two groups have the following uses.

* For any field use the first group on that field, retaining the inside with an outward extension as a trial for $A$ and the outside with an inward extension as a trial for $B$. The retained prices sum to at most $H+e_t/2$, since only shell faces are duplicated. Thus
$$
                         A(q(U))+B(W(U))\le(1+\zeta) H(U).           \tag{3}
$$
* For any prescribed $q,W$, use the first group on a minimizer for $A$ and the second on a minimizer for $B$. The outward trial for $A$ has price at most $(1+\zeta)A$ and is identity from radius $6R_{N-1}$ outwards. The inward trial for $B$ has price at most $(1+\zeta)B$ and is identity on $Q_{R_N}$. No face can see nonidentity links from both trials. Their union realizes both constraints at cost at most
$$
                             (1+\zeta)(A(q)+B(W)).                  \tag{4}
$$

Both statements follow by taking $6(2C+1)/N\le\zeta$. For (4) one may conjugate the whole inner trial by any constant unit quaternion before joining. This conjugates its tuple and preserves the two prices, the identity region and the outer boundary. We will use this freedom separately in each box.

For all boxes together write $A,B,H$ for the sums of these quantities and use $q,W$ for the lists. The same inequalities hold by addition. Define $\mathcal A=bA$ and $\mathcal B=bB$.

## 3. An open-box integral with one factor per chord

Let $r_i$ be the number of chords in the full core $Q_{s_i}$ and $r=\sum_i r_i$. The tuple reference measure is
$$
                  d\sigma=\bigotimes_e b^{3/2}dq_e
$$
with probability Haar $dq_e$. The following estimate avoids a factor growing with the length of the fundamental loops. For each fixed $c>0$,
$$
                   \boxed{\displaystyle
            \int e^{-c\mathcal A}\,d\sigma\le C_c^r .}              \tag{5}
$$

Work in one open core of side $l=2s$. The core price $I_{Q_s}$ is determined by $q$, by gauging its tree to identity, and $A(q)\ge I_{Q_s}(q)$. Changing the non-tree links to $q$ at fixed tree links preserves Haar. Thus it suffices to bound the unrestricted open-core integral of $e^{-cb I_{Q_s}}$ against product Haar by $(C_c b^{-3/2})^{r_i}$.

For successive dimensions $j=4,3,2$ gauge every link in the last direction to identity, rooting the lines in the bottom slice. Conditional on these line links the tangential variables undergo fixed Haar-preserving translations. Keep the bottom slice action and, for every tangential link in each higher slice, its crossing face to the preceding slice. Drop the other nonnegative prices. Integrate the tangential links from the top slice down. At each step one retained face contains the variable, giving a factor
$$
                     \int e^{-cb\,d(U)}\,dU\le C_c b^{-3/2}
$$
by the radial Haar density $(2/\pi)\sin^2 t$ and $1-\cos t\ge 2t^2/\pi^2$ on $[0,\pi]$. The remaining integral is the open-box integral in one lower dimension. In dimension $j$ the number of integrated tangential links above the bottom is $(j-1)l^2(l+1)^{j-2}$. This is exactly $r_j-r_{j-1}$ for
$$
             r_j=j l(l+1)^{j-1}-(l+1)^j+1,\qquad r_1=0 .
$$
This proves the desired bound and hence (5) after multiplying by the scale factors in $\sigma$. In particular $r\le C D$ and the logarithmic cost in (5) is $O_c(D)$.

## 4. Conditional densities

Let $\mathcal E$ be information from any links at distance at least $L$ from the cores. Use $p_{\mathcal E}$ for the tuple density against $\sigma$ conditional on this information, and $p$ for its unconditional density. We prove
$$
 \begin{aligned}
 Y^{-1}e^{-C_\tau D-(1+\tau)\mathcal A}
     &\le p_{\mathcal E}\le Y e^{C_\tau D-(1-\tau)\mathcal A},\\
 Y&=\mathbb E[e^{\tau\mathcal B}\mid\mathcal E]\ge1,\qquad
       \mathbb E Y^u\le e^{C_{\tau,u}D}
                  \quad (u\ge1,\ u\tau<1).
 \end{aligned}                                                     \tag{6}
$$
For $p$ the same bounds hold with $Y$ absorbed in the constants.

Freeze every link except the interior edges of the enlarged boxes, that is, the edges with all three transverse coordinates strictly interior. This includes the conditioning information since $M_i\le L$ and $s_i\ge1$. Every face touching a free edge lies in that box. The conditional interiors factor, and the density is proportional to $e^{-bH}$, including the constant boundary prices. Write $Z_W(t)$ for this integral at coefficient $t$. With $l_i=2M_i$ put
$$
                    d_0=\sum_i (3l_i+1)(l_i-1)^3\le C_\tau D .
$$
This counts the free edges after forest gauge fixing with boundary vertices fixed. The [Dirichlet bounds (6), (15)](WILSON_BOX_SIGNALS.md) give
$$
 \begin{aligned}
 Z_W(\zeta b)&\le b^{-3d_0/2}e^{C_\tau D},\\
 b^{-3d_0/2}e^{-C_\tau D-(1+\zeta)\mathcal B}
       &\le Z_W(b)\le e^{-(1-\zeta)\mathcal B}Z_W(\zeta b).
 \end{aligned}                                                     \tag{7}
$$
The first bound integrates the final vertical links towards the side, then the transverse links downwards. The lower bound uses $b^{-1/2}$ balls around a minimizer for $B$ with boundary unperturbed. The last upper bound follows pointwise from $H\ge B$.

**Upper density.** Keep the factor $e^{-\zeta bH}$, and bound the rest by $e^{-a(\mathcal A+\mathcal B)}$ using (3), with $a=(1-\zeta)/(1+\zeta)$. Under the normalized law at $\zeta b$, each chord link given all others has density proportional to $\exp(h\cdot U)$ with $|h|\le6b$. A cap of angular radius $b^{-1/2}$ at a maximum gives the bound $C b^{3/2}$ against Haar. Condition on all nonchords, then reveal one chord at a time. Each next conditional is a mixture of full single-link conditionals and has the same bound. The tree transports are fixed, giving joint density at most $C^r$ against $\sigma$. Using (7), $a\ge1-\tau$ and $1+\zeta-a\le\tau$ gives the upper bound at fixed $W$ with $e^{\tau\mathcal B}$ in place of $Y$.

**Lower density with one root per core.** In each enlarged box wire the boundary vertices to a single vertex. Use the straight path from $(M,0,0,0)$ to the core root $(s,0,0,0)$ together with the chosen core tree. They meet only at the root. Extend to a spanning tree of the wired interior graph. No core chord can be selected. Undo the wiring, and write the field as $U_{uv}=g_u^{-1} V_{uv}g_v$ with $g$ identity on the boundary and $V$ identity on the forest. The interior vertex values $g$ and the $d_0$ nonforest interior edges of $V$ use product Haar by successive changes along the forest. The action depends only on $V$.

Fix any forest variables $g$ and a prescribed tuple $q$. In each core the measured chord values of $V$ must be $g_x q_e g_x^{-1}$ at its root $x$, with unit Haar Jacobian. We can meet these conditions at the price of (4) **for every** $g$.

Indeed take the separate inner and outer fields of (4). Split the straight path at $(R_N,0,0,0)$ in the identity region. Let $P$ be its outer transport from the boundary to this vertex and $J$ its inner transport from there to the root. Conjugate the inner field by $h$ before joining. Its raw tuple becomes $h q h^{-1}$, and the joined transport to the root is $P h J h^{-1}$. In the forest gauge of this trial the root gauge equals that transport. Thus its core chord values become
$$
                        (P h J)\,q_e\,(P h J)^{-1}.
$$
Choose $h=P^{-1}g_x J^{-1}$ independently for each box. The resulting trial in forest gauge has exactly the desired chord values and the actual fixed boundary. Its other nonforest values are centers for integration. The trial's own forest variables need not equal the prescribed ones, since the integrand in forest gauge is independent of them.

Keep the measured chords fixed and let the remaining $d_0-r$ links vary in angular balls of radius $b^{-1/2}$ about those centers. The Haar volume is at least $(c b^{-3/2})^{d_0-r}$. A plaquette product changes in chord distance by at most the sum of its four edge changes. Each edge occurs in at most six faces. Using the squared triangle inequality with parameter $\zeta$, throughout these balls
$$
             bH\le(1+\zeta)^2(\mathcal A+\mathcal B)+C_\tau D .
$$
Divide by the upper bound for $Z_W(b)$ in (7) and absorb $b^{3r/2}$ into $\sigma$. Since $(1+\zeta)^2\le1+\tau$ and $(1+\zeta)^2-(1-\zeta)\le\tau$, this proves the lower density at fixed $W$ with $e^{-\tau\mathcal B}$ in place of $Y^{-1}$. The bound on the integral holds for each $q,W,g$ separately, without any need to select trial fields measurably.

Finally average the two estimates down to $\mathcal E$. Conditional Cauchy–Schwarz gives $\mathbb E[e^{-\tau\mathcal B}\mid\mathcal E]\ge Y^{-1}$. Since $\mathcal B\le bH$ on the actual field, Jensen and [the marked moment (5)](WILSON_BOX_SIGNALS.md#3-upper-density) on the $O_\tau(D)$ faces yield the moment bound in (6). Taking trivial exterior information gives the unconditional bounds.

## 5. Comparing the record to the exterior

For probability laws write $\chi^2(P\|Q)=\int(dP/dQ-1)^2\,dQ$. Let $\mu_{\mathcal E}$ and $\mu$ be the conditional and unconditional laws of the full record $X$. We obtain
$$
 \boxed{\displaystyle
 \mathbb E\big[\chi^2(\mu_{\mathcal E}\|\mu)+
                      \chi^2(\mu\|\mu_{\mathcal E})\big]
                         \le e^{C_\alpha D} L^{-\alpha}.}          \tag{8}
$$
The tree links are independent Haar given the tuples in both laws. Indeed vertex gauges fixing the roots leave all tuples and the exterior fixed. Averaging the other core vertex rotations independently makes the tree transports independent Haar, hence also the tree link values by the triangular change along the tree. Thus both likelihood calculations reduce to the tuples.

Put $h=|\sqrt{p_{\mathcal E}}-\sqrt p|$. By [squared Hellinger comparison (12)](WILSON_BOX_SIGNALS.md#7-a-stronger-comparison-in-squared-hellinger-distance) at $\lfloor L/4\rfloor$ and projection to the tuples,
$$
        \mathbb E\int h^2\,d\sigma\le C P_S/L,\qquad
        P_S\le C\sum_i(s_i+8)^6\le C D^{3/2}.
$$
Here $S$ is the union of the full core graphs. The mean hypothesis of the comparison follows from [the direct estimate (13)](WILSON_MEAN_DIRECT.md). The component counts use $O((s_i+1)^4)$ edges and side $2s_i$ in ticks.

For either denominator $p_*=p$ or $p_{\mathcal E}$, write the numerator as $h^2(\sqrt{p_{\mathcal E}}+\sqrt p)^2$. Retain $h^{2\alpha}$ and use (6) on all other factors. With $\epsilon=(2-\alpha)(1-\tau)-(1+\tau)>0$ this gives
$$
 \mathbb E\int \frac{(p_{\mathcal E}-p)^2}{p_*}\,d\sigma
   \le e^{C_\tau D}\mathbb E\int
        h^{2\alpha}e^{-\epsilon\mathcal A}Y^{3-\alpha}\,d\sigma .
$$
The numerator contributes $Y^{2-\alpha}$ and the reciprocal denominator at most one further $Y$. Hölder on the product of exterior law and $\sigma$ bounds the last expectation and integral by
$$
 \left(\mathbb E\int h^2\,d\sigma\right)^\alpha
 \left(\mathbb E Y^{(3-\alpha)/(1-\alpha)}
        \int e^{-\epsilon\mathcal A/(1-\alpha)}\,d\sigma\right)^{1-\alpha}.
$$
The moment order times $\tau$ is strictly below one. Use (5), (6) and $r\le C D$, absorbing $P_S^\alpha$ into the exponential. This proves (8).

## 6. Separated copies and the signed band

Discard unused boxes. Reflect the reading across a free gap of $8L$ ticks, leaving at least $8L$ on the other side. Each used core lies within $2s_i$ of a used vertex. Hence the two full core records are at least $8L-4\max_i s_i\ge4L$ apart even when some boxes extend beyond the original slab. Reflection preserves the law and can invert normal links.

For each record take all links having an endpoint within $L$ of its core graphs. No plaquette meets both neighborhoods. Condition on the common exterior consisting of every link outside both. This qualifies for (8) on each side and leaves the two records conditionally independent by the Wilson action. Write $f,g$ for their conditional likelihoods against their respective unconditional marginals. The joint likelihood minus one is $\mathbb E[(f-1)(g-1)]$ with expectation over the exterior. Squaring and applying Cauchy–Schwarz in that exterior, then integrating against the product of marginals, bounds the joint $\chi^2$ by the product of the two forward bounds in (8). Its square root therefore bounds the absolute correlation coefficient by $e^{C_\alpha D} L^{-\alpha}$. This last step is Cauchy–Schwarz against a product of two centered, unit-variance readings.

By the [reflected transfer calculation](WILSON_BOX_SIGNALS.md#5-from-densities-to-signed-energy), the centered covariance of the two copies is the nonnegative quantity
$$
                   \int_{\mathbb R}e^{-8LE}\,d\nu_{F-\mathbb E_nF}(E).
$$
The touching mass is bounded by $\operatorname{Var}_n F$. Positive displacement removes any null-row contact mass at $+\infty$. These identities extend to square-integrable marks by truncation in ordinary $L^2$. On $E\le\theta$ the exponential is at least $e^{-8L\theta}$. This proves (1).

The estimate controls the fraction of ordinary variance in a signed energy band for the stated records. It leaves open readings using a full region of fixed physical size as the lattice is refined, and does not establish a mass gap for the general Wilson transfer.


## 7. Sums over many boxes

The log-volume condition in §1 applies to an **arbitrary joint function**. For a sum there is a larger range. Let
$$
           F=\sum_{i=1}^k F_i,\qquad \sigma_i^2=\operatorname{Var}_n F_i,
           \qquad F_i^\circ=F_i-\mathbb E_n F_i ,
$$
where each $F_i$ reads one $Q_{s_i}$, in the common slab of §1. Deterministic coefficients of either sign can be included in the $F_i$. For the variance lower bound below suppose that distinct core boxes are at minimum distance at least $4L$. Use §1's conditions on each box separately, and put
$$
             \delta_i=L^{-\alpha}\exp(C_\alpha(s_i+8)^4)
$$
with the constant from (8) for an individual box. Provided every $\delta_i<1$,
$$
 \boxed{\displaystyle
  \frac{\nu_{F-\mathbb E_n F}(E\le\theta)}{\operatorname{Var}_n F}
   \le \min\left\{1,\ e^{8L\theta}
                       \sum_i\frac{\delta_i}{1-\delta_i}\right\}.} \tag{9}
$$
Assume some $\sigma_i>0$. There is no regularity, boundedness or common-shape hypothesis on the summands beyond finite variance and the support restrictions.

To see this, surround each core by its own $L$-neighborhood as in §6. Condition on all exterior links outside the union, with information denoted by $\mathcal E$. By (8) on one box at a time and Cauchy–Schwarz against its centered reading,
$$
 \mathbb E_n\!\left[\big|\mathbb E_n[F_i^\circ\mid\mathcal E]\big|^2\right]
       \le \delta_i\sigma_i^2 .
$$
Given $\mathcal E$, the interiors are independent. Total variance consequently gives
$$
    \operatorname{Var}_n F\ge
          \sum_i \mathbb E_n\operatorname{Var}_n(F_i\mid\mathcal E)
                     \ge\sum_i(1-\delta_i)\sigma_i^2.               \tag{10}
$$
This controls cancellations without an error proportional to the number of pairs. The [Lean checks](UnifiedTheory/Audit/WilsonBoxExtension.lean) include the finite variance and weighted sum inequalities given the probabilistic inputs.

In the common slab, the square root of the low signed mass is a seminorm of the centered reading. Indeed it is the norm of the insertion array projected onto the indicated energy pairs, multiplied entrywise by square roots of fixed positive weights in the [touching trace](WILSON_SLAB_PERIODS.md#2-proof-at-arbitrary-coupling). Thus the individual estimates in (1) give
$$
 \nu_{F-\mathbb E_n F}(E\le\theta)
                \le e^{8L\theta}\left(\sum_i\sqrt{\delta_i}\,\sigma_i\right)^2.
                                                                    \tag{11}
$$
This last bound holds even for overlapping cores. With separation, apply weighted Cauchy–Schwarz to (11) with the sum in (10) to prove (9).

Take maximal $L$, $L\theta=O(1)$, $\max_i(s_i+8)^4=o(\log b)$ and $k\le b^\gamma$ for a fixed $0\le\gamma<1/29$. For every fixed $\alpha>29\gamma$ the maximum $\delta_i$ is at most $b^{-\alpha/29+o(1)}$. Letting $\alpha\uparrow1$ after taking the logarithmic upper limit gives
$$
       \frac{\nu_{F-\mathbb E_n F}(E\le\theta)}{\operatorname{Var}_n F}
                              \le b^{-1/29+\gamma+o(1)} .         \tag{12}
$$
In particular a nonzero limiting **absolute** mass in this band would require ordinary standard deviation at least $b^{(1/29-\gamma)/2-o(1)}$ along the same sequence. A renormalized field with divergent variance can evade this argument.
