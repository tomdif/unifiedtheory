# A Wilson trace bound from revealing individual links

22 December 2026 · [Progress](WILSON_MASS_GAP_PROGRESS.md) · [Purity transfer](WILSON_PURITY_ANGLE.md) · [One-size implication](WILSON_ENTROPY_SEED.md) · [Finite tests](scripts/wilson_link_reveal.py) · [Record](data/wilson_link_reveal.json) · [Lean comparisons](UnifiedTheory/Audit/WilsonLinkReveal.lean)

## 1. The bound and its status

Here is an analytic argument for review. Sample the ordinary periodic four-dimensional isotropic $SU(2)$ Wilson law, with all electric sectors and any bare coefficient $b\ge0$. Observe a random part of a **thin time slab** around one cut. Compare the distribution of each remaining link before and after also specifying the opposite cut. A signed sum of pair correlations between these changes controls the full thermal trace.

The calculation gives an upper bound even for signals completely outside a chosen feature list. It uses the **actual conditional densities** of one or two links under the pins in §2. The required bound on their long-range correlations in the physical regime is open.

Use a spatial cube of side $n$ in ticks, an even time period $2s$, and the positive transfer $P$ in Perron units. Define
$$
 z(v)=\operatorname{Tr}P^v,\qquad Y(v)=\log z(v),\qquad
 \Pi_s=\frac{z(4s)}{z(2s)^2}.
$$
For $n=4s$, this is precisely the exact purity needed in [the one-size test](WILSON_ENTROPY_SEED.md#1-results). The link calculation needs no truncated operator. Hold $b,n$ fixed when changing the time period.

Choose $1\le h<s-1$. The slab consists of all links with both endpoints in $[-h,h]$ in time, including its two spatial boundaries. Independently give each of these links an exponential clock of rate one. At time $t$ reveal the mask and values of the links whose clocks have rung. Each link is revealed with probability $1-e^{-t}$. The time $t$ in this construction is dimensionless and unrelated to the transfer time. Set
$$
 T=\log20,\quad
 \eta=\min\left(1,\frac{54}{340}n^3(17/20)^h\right).
$$
A convenient choice for large $n$ is $h=\lceil48\log n\rceil$, giving $\eta\le n^{-4}$.

Let $A_s$ be the integral of the nonnegative ratio in §2. Then
$$
 \boxed{\displaystyle
   (e^{-A_s}-\eta)Y(2s)
       \le 2[Y(2s-2h)-Y(2s)] .}                                  \tag{1}
$$
Equivalently, with $r_s=(e^{-A_s}-\eta)_+/2$,
$$
          (1+r_s)Y(2s)\le Y(2s-2h).
$$
No field limit or earlier-clock hypothesis is used here. Section 5 gives a sufficient estimate averaged over clocks for a physical gap. Section 6 shows how much of the signed response must come from spatially or temporally separated pairs. Section 7 gives a direct first-gap variant. [Section 9](#9-a-test-with-one-stationary-slab-and-no-distant-pin) gives a stationary test with no pressure assumption, using one covariance matrix and the frequency of exceptional pins. [Sections 10–11](#10-a-direct-bound-on-the-purity-shortfall) give a separate one-cut criterion with a degree bound of $O(\log n)$ and no trace input. The [stopped sum](#11-stop-when-the-pins-are-distinguishable) vanishes exactly when purity tends to one. [Section 12](#12-conditional-moments-inside-geminis-restricted-slabs) treats the hard constraints of Gemini’s Route D with one total relative entropy penalty.

## 2. The two-link quantity

Write $X$ for the full spatial cut at zero, $Y_*$ for the full cut at $s$, $B$ for the slab, and $R_t$ for the revealed record. Given $R_t=r$ and $Y_*=y$, take two laws on the remaining slab variables,
$$
       \mu_0=\mathcal L(B\mid r),\qquad
       \mu_1=\mathcal L(B\mid r,y),\qquad
       \mu_u=(1-u)\mu_0+u\mu_1,\quad 0\le u\le1 .
$$
Fixed revealed coordinates are omitted in these laws. The interpolation is between probability laws, with no interpolation of the Wilson action. Denote the density of the one-link marginal at an unrevealed edge $e$ by $p_{u,e}$ relative to Haar. Form the function
$$
       a_e(u,\xi)=\frac{p_{1,e}(\xi)-p_{0,e}(\xi)}{p_{u,e}(\xi)} .
$$
At fixed $r,y,u$ it has mean zero under $\mu_u$. The conditional marginal is an ordinary Wilson integral. For instance it is the average, under the respective pins, of the one-link heat bath with field the sum of six oriented staples times $b$. At finite volume positivity and compactness bound all density ratios used here. In particular the one-link densities are between $e^{-12b}$ and $e^{12b}$ for nondegenerate faces.

Average over the **joint** law of $(R_t,Y_*)$ on the original ring, then integrate with weight $(1-u)\,du$. Write this operation as $\mathcal A_t$. Put
$$
 \begin{aligned}
 W(t)&=\mathcal A_t \sum_e \mathbb E_{\mu_u} a_e(u,U_e)^2 ,\\
 J(t)&=\mathcal A_t\ \mathbb E_{\mu_u}
                         \left(\sum_e a_e(u,U_e)\right)^2 ,\\
 L(t)&=J(t)/W(t),\qquad A_s=\int_0^T L(t)\,dt .                    \tag{2}
 \end{aligned}
$$
Use zero at $W=0$. Then also $J=0$. Both sums use only the unrevealed links. The ratio lies between zero and the number of slab links by Cauchy–Schwarz. Expanding the square uses one- and two-link marginals. Cross terms keep their signs. Given the pins and the one-link densities one can instead evaluate the square on a single sample of $\mu_u$.

Gauge invariance removes some terms exactly. Suppose the two endpoints of $e$ lie in different components of the graph of revealed links and at least one component is a tree, possibly a single vertex. Choose an arbitrary vertex rotation at its endpoint and transport the rotation along that tree to preserve all revealed links. Take identity elsewhere. This leaves $Y_*$ fixed and acts by arbitrary one-sided multiplication on $U_e$, so both one-link laws are Haar and $a_e=0$. For two components with cycles the independent central signs still imply invariance under $U_e\mapsto -U_e$, but the loops can obstruct arbitrary rotations. The sums in (2) include those terms.

## 3. How fast the remaining information can fall

Use natural logarithms. Write $V(t)=I(Y_*;B\mid R_t)$, including the expectation over the mask. Then
$$
          -V'(t)=W(t),\qquad W(t)^2\le V(t)J(t),\qquad
          V(T)\ge e^{-A_s}V(0).                                  \tag{3}
$$

For the first identity, the next disclosure of any particular unrevealed link occurs at rate one. By the chain rule, its mean decrease of conditional information is the mutual information of that link with $Y_*$ given the current record. This differentiation is a finite sum over masks, since the conditional laws for a fixed mask do not depend on $t$. For any two equivalent densities $p_0,p_1$ here, Taylor's integral remainder for $x\log x$ gives
$$
 D(p_1\Vert p_0)=
       \int_0^1(1-u)\int\frac{(p_1-p_0)^2}{p_u}\,du ,
$$
where the inner integral is over the common underlying reference space. Use this on the individual marginals to obtain $W$.

For the second inequality set $a=d(\mu_1-\mu_0)/d\mu_u$ on the whole unobserved slab. Taylor's formula gives $V(t)=\mathcal A_t\mathbb E_{\mu_u}a^2$. Moreover $a_e=\mathbb E_{\mu_u}[a\mid U_e]$, so
$$
 W(t)=\mathcal A_t\mathbb E_{\mu_u}\left[a\sum_e a_e\right].
$$
Cauchy–Schwarz in this single integral proves the inequality. Thus $V'+LV\ge0$, also if $W=0$, and the integrating factor proves (3). In particular the denominator in (2) requires no evaluation of the full slab likelihood. The same proof allows the smaller $\widetilde L(t)=W(t)/\mathcal A_t[W_{r,y,u}^2/J_{r,y,u}]$, using the inner integrands of $W,J$ with $0/0=0$. This follows by Cauchy–Schwarz first at fixed $r,y,u$ and then averaging.

## 4. What the last observation leaves hidden

### A graph estimate independent of the coefficient

Use the graph on all lattice links, with adjacency by membership in a common plaquette. Every vertex has degree at most 18. Delete revealed links. If no remaining component connects $X$ to $Y_*$, then $X$ and $Y_*$ are independent conditional on the record for that mask. Indeed the fixed-link Wilson density factors over the remaining components, including any fixed coordinates of $X$ in the conditioning.

A connection requires a simple path starting at one of at most $3n^3$ links of $X$ and making at least $h$ steps within the slab. Consecutive link midpoints differ by at most one in time. Count the first $h$ steps, allowing 18 choices for the first and 17 thereafter. All $h+1$ distinct links must be missing at $T$. This gives at most $3n^3\,18\,17^{h-1}/20^{h+1}=\frac{54}{340}n^3(17/20)^h$. For the stated logarithmic width use $\log(17/20)\le-3/20$.

The event depends only on the mask. Consequently
$$
 \begin{aligned}
 V(T)&=I(Y_*;X\mid R_T)+I(Y_*;B\mid X,R_T)\\
     &\le \eta V(0)+ I(Y_*;B\mid X).                               \tag{4}
 \end{aligned}
$$
On a failing mask the first term is at most the information in $B$ at that fixed mask, hence at most $V(0)$ by the chain rule and independence of the mask. The second term is bounded by the indicated unconditional-on-mask quantity since the record uses $B$ and independent clocks.

### The cost of moving a cut

Use the stationary cut law $\pi$, with positive Perron function absorbed into the measure. Let $K_v$ be the symmetric Markov kernel of $P^v$ relative to $\pi$. Thus $\int K_v(x,y)d\pi(y)=1$ and the ordinary opposite-cut law is
$$
  z(2s)^{-1}K_s(x,y)^2\,d\pi(x)d\pi(y).
$$
A direct product-affinity bound gives
$$
   V(0)\ge I(X;Y_*)\ge \log z(2s).
$$
Indeed take the affinity of the joint law with its product of marginals. Jensen bounds this affinity below by $e^{-I/2}$. As the matrix element of $P^s/\sqrt{z(2s)}$ between two unit marginal square roots it is at most $1/\sqrt{z(2s)}$.

Let $X_-,X_+$ denote the spatial cuts at $-h,h$. Given those two cuts the interior is independent of $Y_*$. The two boundary cuts are conditionally independent given $(X,Y_*)$ by the two-bridge representation. It follows that
$$
 I(Y_*;B\mid X)=I(Y_*;X_-,X_+\mid X)
              \le I(Y_*;X_-\mid X)+I(Y_*;X_+\mid X).
$$
For the last summand, compare the conditional bridge law of $X_+=w$ given $(x,y)$ with $K_h(x,w)d\pi(w)$. The average divergence to this reference dominates the conditional information by the chain rule. The density ratio is $K_{s-h}(w,y)/K_s(x,y)$. Its expectation in the actual three-cut law is exactly
$$
 \frac{1}{z(2s)}\int K_h(x,w)K_{s-h}(w,y)^2\,
               d\pi(x)d\pi(w)d\pi(y)=\frac{z(2s-2h)}{z(2s)} .
$$
Apply Jensen to the log and use reflection for $X_-$. Thus $I(Y_*;B\mid X)\le2[Y(2s-2h)-Y(2s)]$. Combined with (3) and (4) this proves (1) when the left coefficient is positive. Otherwise (1) follows from monotonicity.

## 5. Which upper estimate would suffice

### A finite cube

Take $4\mid n$, $s_*=n/4$, $h=\lceil48\log n\rceil$, $k=\lfloor n/(8h)\rfloor$ and $s_j=s_*-jh$ for $0\le j\le k$. Assume $n$ is large enough for $s_k>h+1$. Work at one coefficient. Iterating (1) gives
$$
 \begin{aligned}
 C_n&=\sum_{j=0}^{k-1}\log(1+r_{s_j}),\\
 Y(n/2)&\le Y(2s_k)e^{-C_n}\le Y(\lfloor n/4\rfloor)e^{-C_n},\\
 \boxed{\displaystyle
    \Pi_{s_*}\ge\exp[-2Y(\lfloor n/4\rfloor)e^{-C_n}].}             \tag{5}
 \end{aligned}
$$
We used $Y(n)\ge0$. An arbitrary upper bound $M_n$ on the earlier log trace can replace it. One can use only ordinary partition ratios, since $Y(l)\le 2\log Z(l)-\log Z(2l)$ at fixed spatial side. For the [exact one-size target](WILSON_ENTROPY_SEED.md#1-results) it suffices that $M_n e^{-C_n}\le-\tfrac12\log(0.9369)$. This gives the same $1/(120s_*)$ per-tick conclusion for all cubes of side at least $4s_*$ for sufficiently large $n$. The test uses the exact Wilson law. There is no $0.005$ truncation error to pay here.

### An averaged estimate over clock lengths

For a physical side $P_{\rm box}$ take $n/D\to P_{\rm box}$ with $D$ ticks per unit, then let $P_{\rm box}\to\infty$ along a sequence. Suppose
$$
  \limsup_{\rm mesh}Y(\lfloor n/4\rfloor)=O(P_{\rm box}^2).
$$
This is the earlier-clock area upper bound under the [rectangular pressure assumptions](WILSON_PRESSURE_DYNAMICS.md#2-a-triangular-pressure-comparison). Namely (2) there bounds $p_1(x)$ by $O(x^{-2})$, (6) bounds the vacuum correction by $O(x^2)$ and (7) bounds the bulk-subtracted log on a four-cube by $O(x^2)$. Pressure per site can only increase when the three long sides are shortened to the earlier clock, at volume ratio bounded by an absolute constant. Perron subtraction can only lower the result. Alternatively assume the stated bound directly.

Write $\bar A=k^{-1}\sum_{j<k} A_{s_j}$. The following would suffice:
$$
 \boxed{\displaystyle
 \liminf_{P_{\rm box}\to\infty}\liminf_{\rm mesh}
            \frac{n\, e^{-\bar A}}{h\log P_{\rm box}}>32 .}       \tag{6}
$$
Indeed $a\mapsto\log(1+e^{-a}/2)$ is convex and removing $\eta$ from a nonnegative input to $\log(1+x/2)$ loses at most $\eta/2$. Thus
$$
        C_n\ge k\log(1+e^{-\bar A}/2)-k\eta/2 .
$$
Substitute a lower bound $(32+\delta)h\log P_{\rm box}/n$ for $e^{-\bar A}$ from (6). For each sufficiently large fixed $P_{\rm box}$ the lower mesh limit of the right-hand side is at least $(2+\delta/16)\log P_{\rm box}$. Now (5) forces the exact purity to tend to one in the ordered limits. In particular the one-size target holds at some sufficiently large **fixed physical size** on all sufficiently fine members of the extraction. Use the [reconstruction and common-coefficient requirements](WILSON_ENTROPY_SEED.md#8-applying-the-criterion) for a physical conclusion.

Alternatively it suffices to bound the sum of $\min(e^{-A_{s_j}},k^{-1/2})$ from below by $(4+\delta)\log P_{\rm box}$ in the same order of limits. Apply $\log(1+x/2)\ge x/2-x^2/8$ to the capped terms. This formulation allows arbitrary behavior at an exceptional subset of periods. Neither upper estimate on the actual Wilson responses follows from the area bound.

## 6. Which correlations would have to survive

For a radius $d\ge0$ in integer ticks, split $J(t)$ into the terms with link **base vertices** within periodic sup distance $d$ and the remaining ordered pairs $J_{>d}(t)$. Cauchy–Schwarz, $2|ab|\le a^2+b^2$ and the four positive directions give
$$
     A_s\le 4(2d+1)^4 T+
        \int_0^T\frac{J_{>d}(t)}{W(t)}\,dt .                        \tag{7}
$$
Use the same zero convention as before. The integral is signed. In particular any fixed neighborhood, and even one of radius $o((\log n)^{1/4})$, can account for only $o(\log n)$ of the response. The near part of the bound is unconditional.

There is a converse at one physical shape. Suppose $s\asymp n$ and the earlier log trace $Y(s)$ remains bounded in refinement. Convexity gives
$$
           Y(2s-2h)-Y(2s)\le\frac{2h}{s}Y(s)
$$
for $2h<s$. If $Y(2s)$ stays above a fixed positive constant, (1) forces $A_s\ge\log(n/h)-O(1)$. Hence the integrated far part in (7) is at least $(1-o(1))\log n$ for every indicated sublogarithmic radius. This conclusion also applies to a massive theory with a nonzero thermal population at fixed physical size. Demanding an $o(\log n)$ response there would be too strong. The size dependence of the additive term in (6) matters.

## 7. Direct first-gap version at fixed cutoff

Fix $n,b,h$, send $s$ to infinity in (1), and write $q_1$ for the first excited ratio of $P$. If $q_1>0$, compactness, strict positivity of the kernel and the trace expansion imply $Y(2s)\sim m q_1^{2s}$ where $m$ is its multiplicity. Therefore
$$
 \boxed{\displaystyle
  -\log q_1 \ge \frac1{2h}
       \log\left(1+\frac{(\limsup_{s\to\infty}e^{-A_s}-\eta)_+}{2}\right).} \tag{8}
$$
For $q_1=0$ there is no restriction. This is an exact first-gap comparison on the spatial cube. It requires no estimate at an earlier physical clock. For example, a lower bound $\limsup_s e^{-A_s}\ge c h/D$ with $c>0$ independent of the physical size would imply a lower physical gap limit of at least $c/4$ when $D\to\infty$, $h=o(D)$ and $\eta=o(h/D)$. Taking the long time limit first here is essential.

### A sharper limit using both ends of the slab

At this fixed cutoff let $0<q_1<1$, $\gamma=-\log q_1$, $a=\limsup_{s\to\infty}e^{-A_s}$. In fact
$$
    \boxed{\displaystyle
      a\le\eta+(1-\eta)\tanh(h\gamma) .}                           \tag{8a}
$$
In the example above this improves the physical lower limit to $c$. For the proof, separate the masks before bounding the two terms in (4). On a successful mask,
$$
 I(Y_*;B\mid R_T,\text{mask})\le I(Y_*;B\mid X).
$$
Here the left side averages over records at that fixed mask, using conditional independence of $X,Y_*$ and then the chain rule. Bound a failing mask by $V(0)$. Thus $e^{-A_s}\le \eta+(1-\eta)I(Y_*;B\mid X)/V(0)$ whenever $V(0)>0$.

For clarity, take a real orthonormal basis $f_i$ of the eigenspace at $q_1$, $1\le i\le m$. At fixed volume
$$
  K_j(x,y)=1+q_1^j\sum_i f_i(x)f_i(y)+o(q_1^j)
$$
uniformly on the cut space. Sandwich the spectral remainder between two one-step kernels with bounded row norms, using the strict spectral separation after the multiplicity. The density of $(B,Y_*)$ with respect to a stationary slab times $\pi$ is
$$
        K_{s-h}(X_-,Y_*)K_{s-h}(X_+,Y_*)/z(2s).
$$
Its leading perturbation is $q_1^{s-h}\sum_i(f_i(X_-)+f_i(X_+)) f_i(Y_*)$. Each marginal has zero first-order perturbation. By orthonormality and the stationary correlation $q_1^{2h}$, the squared norm of the leading coefficient is $2m(1+q_1^{2h})$. Taylor expansion of $x\log x$ at one, subtracting the two marginal divergences, now gives
$$
 V(0)\sim m q_1^{2(s-h)}(1+q_1^{2h}),\qquad
 I(Y_*;X)\sim 2m q_1^{2s}.
$$
The second identity is the same calculation at $h=0$. The ratio of the conditional information to $V(0)$ tends to $(1-q_1^{2h})/(1+q_1^{2h})=\tanh(h\gamma)$, proving (8a). This use of a spectral expansion at fixed cutoff does not require a lower bound on the unknown gap.

The [finite checks](scripts/wilson_link_reveal.py) use small models with known marginals to test the information identity and the direction of (1). The analytic and physical estimates are separate. In particular (6) and the uniform lower bound in this section are open.

## 8. An upper bound using only polynomial moments of one and two links

Here the Wilson action pays for the omitted modes. The estimate is uniform in all the revealed values, the opposite cut, the coefficient and the interpolation parameter. No small denominator involving the strength of the distant signal enters the error.

Let $N=(8h+3)n^3$ be the total number of links in $B$. For $0<\epsilon\le1$ put
$$
 \alpha=\frac1{64(1+b)},\qquad
 d=\left\lceil \frac{2}{\alpha}
      \left(54b+4\log(9/\alpha)+\log(2N/\epsilon)\right)\right\rceil.
$$
For each unrevealed link let $\phi$ be any basis of real polynomial restrictions to the quaternion sphere of total degree at most $d$, modulo constants. For example take real spherical harmonics of degrees 1 through $d$. In the following formulas use the same basis throughout. At each $r,y,u$ form
$$
 \begin{aligned}
 D_e&=\mathbb E_{\mu_1}\phi(U_e)-\mathbb E_{\mu_0}\phi(U_e),\\
 \Sigma_{ef}&=\operatorname{Cov}_{\mu_u}(\phi(U_e),\phi(U_f)),\qquad
 c_e=\Sigma_{ee}^{-1}D_e,\\
 W_d(t)&=\mathcal A_t\sum_e D_e^\top c_e,\qquad
 J_d(t)=\mathcal A_t\sum_{e,f} c_e^\top\Sigma_{ef}c_f .
 \end{aligned}
$$
The diagonal blocks are invertible by the positive Haar density. Then
$$
 \boxed{\displaystyle
       L(t)\le 1+2\epsilon+
                   \frac{(J_d(t)-W_d(t))_+}{W_d(t)} .}             \tag{9}
$$
Use zero for the fraction when $W_d=0$. One can substitute the right side **everywhere as an upper bound on $L$**, including (5), (6) and (8). This is a sufficient estimate using a finite moment list at each lattice size. For $b=O(\log n)$, logarithmic $h$ and $\epsilon=n^{-2}$ the required degree is $O(\log^2 n)$ and the number of basis functions per link is $O(\log^6 n)$. No uniform conditioning of the matrices or statistical precision is asserted.

### Why the tail bound is uniform

For distinct unobserved $e,f$ and a real $g(U_f)$ of unit $L^2(\mu_u)$ norm, the prediction of $g$ given $U_e=x$ has the form
$$
 F(x)=
 \frac{\mathbb E_{\mu_u}[g(U_f)\exp(H\cdot x)/Z_1(|H|)]}
      {\mathbb E_{\mu_u}[\exp(H\cdot x)/Z_1(|H|)]},
       \qquad |H|\le6b .
$$
Here $H$ is the field at $e$ computed from all other links and $Z_1$ the normalized Haar integral of the exponential. The expectation uses the full ring, drawing the two pinned laws with probabilities $1-u,u$. Since $e$ is free in both laws, its conditional heat bath is the same function of the other links. The formula follows by integrating over them. This uses the linear dependence of the Wilson action on a single link. We have $1\le Z_1\le e^{6b}$.

Extend the ratio to complex coordinates $z_j=\cos\theta_j$ with $|\operatorname{Im}\theta_j|\le\alpha$. The real and imaginary parts of $z$ have lengths at most 4 and $4\alpha$, respectively. The real part of the denominator is at least $\tfrac12 e^{-30b}$ because the phase of every term has magnitude at most $24b\alpha\le3/8$. The numerator is at most $e^{24b}$ in magnitude by Cauchy–Schwarz. Consequently the periodic function of the four angles is analytic on this strip and bounded by $2e^{54b}$. Shift the four Fourier contours to bound the coefficients at $k\in\mathbb Z^4$ by $2e^{54b-\alpha|k|_1}$. Retaining $|k|_1\le d$ gives a polynomial in the cosines by separate evenness, with uniform error at most
$$
     2e^{54b-\alpha d/2}
        \left(1+\frac{2}{e^{\alpha/2}-1}\right)^4
        \le 2e^{54b-\alpha d/2}(9/\alpha)^4\le\epsilon/N.
$$
In particular for any one-link $v_e$ orthogonal to the indicated polynomials and constants,
$$
    |\mathbb E_{\mu_u} v_e(U_e)g(U_f)|
                    \le(\epsilon/N)\|v_e\|_2\|g\|_2 .             \tag{10}
$$
This conclusion includes rare normalized states.

### Keeping the diagonal term exact

The orthogonal projection of $a_e$ onto the centered polynomial space is $a_e^d=c_e^\top(\phi(U_e)-\mathbb E_{\mu_u}\phi(U_e))$. Indeed its normal equations have right side $D_e$. Thus the projected diagonal and total square are $W_d$ and $J_d$, with $W_d\le W$. For an off-diagonal pair, subtract the two products by changing the first factor and then the second. By (10) the absolute integral difference is at most $2(\epsilon/N)\|a_e\|_2\|a_f\|_2$. Sum and average to obtain
$$
       |(J-W)-(J_d-W_d)|\le2\epsilon W .
$$
Division gives (9). When $W_d=0$, $J_d=0$ as well. Retaining the full diagonal $W$ until the last step avoids assuming the projected channels explain most of it.

The open-box data in [the Wave 11 review](WILSON_WAVE11_REVIEW.md) have different pins and geometry. The moments above are conditional on a random partial slab in a periodic ring. The existing Monte Carlo scores cannot be inserted in (9).

## 9. A test with one stationary slab and no distant pin

The physical gap can also be tested without the earlier-clock pressure bound or the ratios of vanishing signals in (8a). Here a controlled tail of exceptional pins is allowed. Use the stationary infinite-time Wilson law and the same mask process on the **one-sided** slab $[0,h]$. There are $(4h+3)n^3$ links. The path count giving $\eta$ still applies. This test concerns the fields reconstructed from stationary correlations.

For a revealed record $r$, take the ordinary conditional law of the other slab links, with the exterior integrated out. Use the covariance blocks $\Sigma_{ef}$ in §8 for this one law, with no $Y_*$ or interpolation. For the degree there take the one-sided link count, $\epsilon=n^{-2}$. Define
$$
 M(r)=\left[\Sigma_{ee}^{-1/2}\Sigma_{ef}\Sigma_{ff}^{-1/2}\right]_{e,f},
 \qquad \lambda(r)=\lambda_{\max}(M(r))+2\epsilon
$$
with $\lambda=0$ for an empty list. This is a single positive semidefinite matrix on the direct sum of centered one-link polynomial spaces. For the degree estimate on the boundary cuts the conditional heat bath is taken in the whole stationary path, so all six staples still enter. The finite-slab Gibbs conditional follows by conditioning in the interior of a longer strip.

Choose any nonnegative integrable deterministic ceiling $a(t)$, and put
$$
    B(t)=\int_0^t a(v)\,dv,\qquad
    E_n=\int_0^T e^{B(t)}\,\mathbb E[(\lambda(R_t)-a(t))_+]\,dt .
$$
For every bounded centered cut function $f$, including those depending on the cutoff,
$$
 \boxed{\displaystyle
   \langle f,(I-P^h)f\rangle
    \ge (e^{-B(T)}-\eta)\|f\|_2^2
                         -e^{-B(T)} E_n\|f\|_\infty^2 .}          \tag{11}
$$

**Proof.** At fixed pins, the sum of squared one-link predictions of any centered square-integrable random variable $g$ is at most $\lambda(r)\,\mathbb E[g^2\mid r]$. To see this, let $p_e=\mathbb E[g\mid U_e,r]$ and $w=\sum_e\|p_e\|^2$ in that conditional law. By projection $w=\langle g,\sum_e p_e\rangle$. Project each $p_e$ onto its centered polynomial space. By (10) the off-diagonal sum changes by at most $2\epsilon w$. For the projected list the squared norm of the sum is at most $\lambda_{\max}(M)$ times the projected diagonal sum by the Gram matrix formula. In returning to the full diagonal pay coefficient one on its omitted part, using $\lambda_{\max}(M)\ge1$ for a nonempty list. Thus $\|\sum_e p_e\|^2\le\lambda(r)w$ and Cauchy–Schwarz proves the claim.

Apply this to $g=f(X_0)-\mathbb E[f(X_0)\mid r]$. For $V_f(t)=\mathbb E\operatorname{Var}(f(X_0)\mid R_t)$ the clock derivative is minus the sum of the squared prediction gains. The conditional variance is at most $\|f\|_\infty^2$. Consequently
$$
        V_f(T)\ge e^{-B(T)}(\|f\|_2^2-E_n\|f\|_\infty^2).
$$
On a separating mask, $X_0$ and $X_h$ are conditionally independent given the record. Factoring the exterior pieces of the infinite path introduces one Perron weight on each end, with no direct interaction between the ends. For the final covariance use the product of the two predictions plus the conditional covariance. The averaged prediction product is at most $\|f\|_2^2-V_f(T)$ by Cauchy–Schwarz and reversal of the mask law. On each failing mask the absolute mean conditional covariance is at most $\|f\|_2^2$ by the same inequality and mask independence. Hence $\langle f,P^h f\rangle\le\|f\|_2^2-V_f(T)+\eta\|f\|_2^2$, proving (11).

**Field consequence.** Suppose $D$ ticks represent one physical unit, $h/D\to0$, $\eta D/h\to0$, and for some $c>0$ independent of physical volume,
$$
     \liminf (D/h)e^{-B(T)}\ge c,\qquad E_n\longrightarrow0.        \tag{12}
$$
Use the limits on the common stationary field sequence. For uniformly bounded centered cut states $f$ obtained by conditional expectation of a bounded local reading, apply (11) to $P^{j}f$ at $j=\lfloor tD\rfloor$, $t>0$. The sup norm cannot increase. The quadratic form on the left divided by $h/D$ is the integral of
$$
      e^{-2jE/D}\frac{1-e^{-hE/D}}{h/D}
                     \ \longrightarrow\ E e^{-2tE}
$$
uniformly on $E\in[0,\infty)$, by compact convergence and the bound $E e^{-tE}$ for late cutoffs. On the right group the bracket $\|P^j f\|^2-E_n\|f\|_\infty^2$ before using the lower limit, so no upper rate on $e^{-B(T)}$ is needed. If the limiting norm is zero the desired inequality is automatic.

Assume convergence of the stationary reflected pairings at fixed positive times to the spectral pairings of the reconstructed state, including the indicated tick roundings. This gives convergence against continuous test functions vanishing at infinite energy by polynomial approximation in $e^{-E}$ and the uniform norm bound. For its spectral measure $\nu$ we obtain
$$
                \int (E-c)e^{-2tE}\,d\nu(E)\ge0\qquad(t>0).
$$
Any mass in $[0,c')$ for $c'<c$ contradicts this at large $t$ since the positive part is at most $\nu([0,\infty))e^{-2tc}/(2et)$. One may use differences of positive-time translates to remove static components. Density of the reconstructed states in the strictly positive subspace then excludes $(0,c)$ there. The convergence, density and estimates (12) are assumptions. This is not a construction of the continuum fields.

The [Lean file](UnifiedTheory/Audit/WilsonLinkReveal.lean) checks the projection inequality, differential comparison, scalar trace and polynomial error steps. The conditional laws, matrix size estimates and field arguments are analytic.

## 10. A direct bound on the purity shortfall

There is a second way to use the one-link laws. It bypasses the earlier trace, the distant-signal denominator and the large conditional covariance matrix. Its cost is a sum over a whole cut. This section uses the **ordinary** time-$2s$ ring, including for the distribution of every pin. No Perron function enters the test.

Draw two independent rings. Hand over their two opposite cuts, with the pairing to the near cuts hidden by a fair random permutation. Under the two possible pairings the affinity of the full observations is $\Pi_s$ by the [swap identity](WILSON_SWAP_COUPLING.md#1-what-a-score-certifies). Equivalently, let $\rho$ be the ring marginal of $Y_*$, draw $y,y'$ independently from $\rho$, and write $A_X(y,y')$ for the affinity between the two laws of $X$ pinned respectively at $y,y'$. Then
$$
            \Pi_s=\mathbb E_{y,y'} A_X(y,y')^2 .                   \tag{13}
$$
Indeed the two near cuts are conditionally independent given the ordered pair of opposite cuts, with the conditional factors reversed under the other pairing.

### An ordinary conditional sum

Choose an order of the $M=3n^3$ spatial links of $X$ independently of the configurations. In **one** ring pin $Y_*=y$ and disclose $X$ in this order. At step $j$ let $r$ be the already disclosed values, $p_{j,y}(\cdot\mid r)$ the next-link density relative to Haar, and
$$
 \ell_j(r,y,y')=1-\int\sqrt{p_{j,y}(\xi\mid r)p_{j,y'}(\xi\mid r)}\,d\xi,\qquad
 U=\sum_{j=1}^M \mathbb E_{(r,y),y'}\ell_j(r,y,y').
$$
Here $(r,y)$ comes from the actual ring and $y'$ from a second independent ring. The density with $y'$ uses the **same** $r$. There is no need to evaluate the likelihood of the full prefix. Then
$$
 \boxed{\displaystyle
          1-\Pi_s\le 1-(1-U)_+^2 .}                              \tag{14}
$$
For a proof let $p_y(r)$ be the prefix density. The decrease in prefix affinity at step $j$ is exactly
$$
           \int\sqrt{p_y(r)p_{y'}(r)}\,\ell_j(r,y,y')\,dr .
$$
Sum over steps from the empty prefix, replace the square root by the arithmetic mean, and average over $y,y'$. Symmetry gives $1-\mathbb E A_X\le U$. Now use (13) and Jensen. This proof also gives the exact shortfall if the prefix factors are retained and the two factors in (13) are evaluated before averaging. An initial spanning tree costs zero by the gauge argument in §2.

The same argument works for an ordered random subset of slab links, with both the subset and order chosen independently of the fields. If it separates $X$ from $Y_*$ with probability at least $1-\eta>0$, replace $U$ by $U/(1-\eta)$ in (14). At each fixed successful mask, conditioning on the observed links removes dependence of the law of $X$ on $y$. Thus the observations can be sent through the same conditional distribution to produce $X$ in either experiment. Affinity increases under this operation by Cauchy–Schwarz. Average over masks, using nonnegativity of every loss on failures. One can instead select only successful masks in advance and use no failure correction.

### A cutoff with a uniform additive error

Fix the full cut for simplicity. Let $p^{[d]}$ be the orthogonal Haar projection of each one-link density onto polynomial restrictions of total degree at most $d$, **including** the constant. Its coefficients are the conditional moments. Clip the projection to the interval $[e^{-12b},e^{12b}]$ pointwise and call the result $\widehat p$. Do not renormalize. Define $\widehat U$ by replacing the densities inside the affinity integrals by these clipped functions, with negative computed losses replaced by zero. The outer expectation stays exact. For $k=d+1$,
$$
 \boxed{\displaystyle
       U\le \widehat U + M e^{12b}\left(\frac{6eb}{k}\right)^k .} \tag{15}
$$
In fact the mixture representation of §8 applies also to the prefix pins. Taylor approximation of each heat bath by degree $d$ gives uniform error at most $e^{6b}(6b)^k/k!$, since its normalizer is at least one. Orthogonal projection does at least as well in Haar $L^2$, and clipping cannot increase the error. To keep the error linear, use
$$
 \int\sqrt{\widehat p\,\widehat q}-\int\sqrt{pq}
 \le \tfrac12\int\!\left[
      \sqrt{q/p}\,(\widehat p-p)+\sqrt{p/q}\,(\widehat q-q)\right]
$$
by concavity of the geometric mean. Since $\|\sqrt{q/p}\|_2,\|\sqrt{p/q}\|_2\le e^{6b}$ this gives (15) with no quadratic error. For $b=0$ all losses vanish. For $b>0$, taking $k\ge12eb$ and $k\log 2\ge12b+\log(M/\epsilon)$ makes the total additive error at most $\epsilon$. Thus for $b=O(\log n)$ and polynomially small $\epsilon$ the required degree is only $O(\log n)$. This estimate controls omission of high modes. It assumes no sampling or quadrature error in the retained integrals.

For $n=4s$ the resulting sufficient **upper** estimate is
$$
       \widehat U+\epsilon\ \le\ 1-\sqrt{0.9369}
                         =0.0320640517\ldots .                     \tag{16}
$$
This would give the [one-size conclusion](WILSON_ENTROPY_SEED.md#1-results) for sufficiently large $s$. For a physical conclusion the estimate must hold along refinement at bounded physical scale with the stated field hypotheses. The required Wilson estimate is open. The bound on the omitted modes gives no smallness of the retained moments.

The [finite tests](scripts/wilson_link_reveal.py) cover 12 two-state rings, 240 masks and 6,528 pairs of masks via independent averaging, 32 examples for the projection comparisons and 1,080 stationary pin patterns. They check identities and inequality directions in small models. They do not measure Wilson purity or check (16) for the Wilson law.

## 11. Stop when the pins are distinguishable

In (14) the arithmetic mean can keep charging histories for which only one of the opposite pins is plausible. The following modification gives a comparison in **both directions**, with constants independent of $M$, $s$ and $b$. Use the full cut in §10. Before disclosing the next link, compute the overlap of the two prefix likelihoods
$$
        w(r)=\frac{2\sqrt{p_y(r)p_{y'}(r)}}{p_y(r)+p_{y'}(r)} .
$$
It starts at one. End the experiment at the first prefix with $w\le1/2$, or at completion. Define $U_*$ exactly as $U$ with only the steps actually taken. In particular the step that triggers an exit is charged. Then
$$
 \boxed{\displaystyle
        (1-2U_*)_+^2\le\Pi_s,\qquad
        U_*\le 2(1-\Pi_s).}                                      \tag{17}
$$
Thus $U_*\to0$ is equivalent to $\Pi_s\to1$. A sufficient finite threshold is $U_*\le0.016032$. This is an alternative to (16) with a smaller allowed budget but potentially many fewer terms.

**Proof.** First fix $y,y'$ and symmetrize the cost between the two laws. The stopping rule is symmetric. Let $d$ be one minus the affinity of the two stopped laws, including the exit time. The prefix identity in §10 still telescopes when a stopped branch is passed on unchanged. Every charged prefix has $1/2<w\le1$, so its symmetrized cost uses between one and two times its affinity weight. The sum $u$ of these costs satisfies $d\le u\le2d$.

Write $m$ for the average probability of exit before completion and $a$ for the affinity integral over these exits. Then $a\le m/2$, while $d\ge m-a$ by the arithmetic mean inequality on the completed branches. Continuing the observations can cost at most the full remaining affinity on the exits. Consequently
$$
    d\le 1-A_X(y,y')\le d+a\le 2d,\qquad
    1-A_X(y,y')\le 2u,\qquad u\le 2(1-A_X(y,y')).
$$
Average over the pins. Now use (13), Jensen, and $A_X^2\le A_X$. The comparison does not require an estimate of the number of exits.

**Why stopping helps.** As a check, take a fair binary pin and first disclose an independent event of probability $1/m$. Off the event give $m$ independent fair bits. On the event give $m$ independent bits of parameter $0.01$ or $0.99$ according to the pin. Distinct pins have one-step affinity $a=2\sqrt{0.01\cdot0.99}<0.2$ on the event. The completed affinity for distinct pins is $1-(1-a^m)/m$. Thus the averaged squared affinity tends to one, yet $U=(1-a)/2$ stays above $0.4$. On the first biased bit the overlap drops to $a$, so $U_*=(1-a)/(2m)$. The [record](data/wilson_link_reveal.json) checks this example. It illustrates a loss in the unstopped comparison, without asserting such a branch occurs in Wilson theory.

### Making the stop depend only on retained moments

A threshold with a margin permits the polynomial inputs of (15) to be used **also** to decide when to stop. Let $m_d$ be the dimension of the degree-$d$ polynomial space including constants and $\delta=e^{6b}(6eb/k)^k$. Choose $k=d+1$ with
$$
       M e^{12b}(1+\sqrt{m_d})\delta\le 1/20 .
$$
The Haar projection is invariant under left translations, so the sum of squares of any real orthonormal basis is constant, equal to $m_d$ by integration. Its projection map has $L^2$ to sup norm at most $\sqrt{m_d}$. Apply this to the error of the Taylor polynomial from §10 to get the uniform bound $|p-\widehat p|\le(1+\sqrt{m_d})\delta$. The degree still need only be $O(\log n)$ when $b=O(\log n)$ since $m_d\le\binom{d+4}4$.

Use products of the clipped one-link values at the observed links in place of the two prefix likelihoods. Each factor has relative error at most $1/(20M)$, so each prefix log error is at most $1/10$. Hence the estimated overlap differs by a factor between $e^{-1/5}$ and $e^{1/5}$. Stop at estimated overlap at most $2/5$. Every exit still has true overlap at most $1/2$ and every charged prefix has true overlap greater than $1/4$.

Let $\widehat U_*$ be the clipped loss sum with this rule, still averaging on the original rings. The true losses with the same stopping rule differ in sum by at most $M e^{12b}\delta$ in either direction. Indeed the two partial derivatives of the geometric mean on the clipping square are at most $e^{12b}/2$, and clipping a loss at zero cannot increase its error. The stopped proof therefore gives
$$
  \Pi_s\ge(1-2(\widehat U_*+M e^{12b}\delta))_+^2,\qquad
  \widehat U_*\le4(1-\Pi_s)+M e^{12b}\delta .                     \tag{18}
$$
No regularity of the probability of hitting the threshold was assumed. In particular the required estimate can use only conditional polynomial moments, to a chosen additive precision, even on the histories where a stopping decision changes. Establishing $\widehat U_*+M e^{12b}\delta\le0.016032$ for the refining Wilson law remains open.

The [Lean checks](scripts/CheckWilsonLinkReveal.lean) include the scalar prefix comparisons, the stopping argument from the bounds on $m,a,d,u$, and the rounded purity implication. The probabilistic and polynomial inputs to those comparisons are analytic.

## 12. Conditional moments inside Gemini's restricted slabs

**Update.** The [comparison using the two cuts alone](WILSON_CUT_INFORMATION.md) improves the sufficient ceiling at relative error $0.005$ from $0.0207$ below to $0.03248936$. It proves the smaller bound in a fixed coupling range. At growing $b$, the [color estimate](WILSON_COLOR_CANCELLATION.md) bounds the first measurements and the [conditional link estimate](WILSON_CONDITIONAL_LINK.md) treats individual steps along an interface. With an earlier trace bound [a joint estimate](WILSON_SAME_CUT.md) handles many scattered links disclosed last. The complete sum in that regime remains open.

The [Wave 11 Route D report](mass_gap_swarm_20261221/route_d_rg_bridge/WAVE11_CURVED_RG_STEP_AND_BRG.md), Part 3, studies the interiors of the [restricted slabs](WILSON_SLAB_TRUNCATION.md#1-a-bound-on-the-part-of-the-transfer-that-can-carry-a-low-energy-signal). A hard constraint can spoil the one-link heat bath used in §8. Here is a way to use conditional moments **only on retained histories** and pay for the discarded histories once. No estimate of their conditional probability at every prefix is needed. This comparison is independent of the numerical defect caps reported by Gemini.

Write $P_0$ for the original ring law. Condition both halves of the ring to satisfy the slab constraint, obtaining a law $G_0$ with acceptance probability $p>0$. Write $\kappa=-\log p$. A union bound from [the simultaneous face estimate](WILSON_SLAB_TRUNCATION.md#2-counting-simultaneously-without-independence) gives $\kappa\le-\log(1-\Delta_V)$ when $\Delta_V<1$. Alternatively the error $\epsilon$ of the relative Hilbert–Schmidt comparison gives
$$
    p=Z_2^G/Z_2=\|G_s\|_2^2/\|P^s\|_2^2\ge (1-\epsilon)^2
$$
for $\epsilon<1$, by the triangle inequality. One may also estimate $p$ directly. In the unconditioned case take $p=1$ and $G_0=P_0$.

### A conditional entropy from a list of moments

Use the full cut order of §10. Fix $0<\zeta\le1$. For a one-link law $\nu$ use
$$
 \mathcal H_d(\nu)=\min_{\deg v\le d,\ \|v\|_\infty\le12b+1}
       \left\{\log\int e^{v(\xi)}d\xi-\int v(\xi)d\nu(\xi)\right\}.
$$
Here $v$ ranges over real polynomial restrictions to the unit quaternion sphere, and $d\xi$ is probability Haar. This minimum over a compact finite-dimensional ball is concave in the moments through degree $d$. It is an upper bound on the entropy relative to Haar, $H(\nu)=-\int\log(d\nu/d\xi)d\nu$, by nonnegative relative entropy. Define the nonnegative sum
$$
 F_d=\sum_{j=1}^M\mathbb E_{G_0}
   \left[\mathcal H_d(\mathcal L_{G_0}(U_j\mid r))
        -\mathcal H_d(\mathcal L_{G_0}(U_j\mid r,Y_*))\right] .
$$
Each expectation is nonnegative by conditioning on $r$ and using concavity. Unlike §10, only the actual joint distribution of a prefix and its opposite cut is used. The individual terms for a spanning tree exposed first are zero by gauge invariance, since the slab events are gauge invariant.

With $\alpha=1/(64(1+b))$ it suffices to choose
$$
 d=\left\lceil\frac2\alpha\log\left[
         (30b+4)(9/\alpha)^4\,\frac{2M}{\zeta}\right]\right\rceil .
$$
Then
$$
 \boxed{\displaystyle
  |I_{G_0}(X;Y_*)-F_d|\le \kappa+\zeta,\qquad
   \frac{Z_4^G}{(Z_2^G)^2}\ge e^{-2(F_d+\kappa+\zeta)} .}           \tag{19}
$$
The degree is $O(\log^2 n)$ for $b=O(\log n)$ and inverse-polynomial $\zeta$. No prior assumption on the high modes of the restricted law is used.

**Proof of the total error.** At every prefix, with or without the opposite cut, let $p_j$ denote the one-link density in the **unrestricted** law. In the complex strip of §8 its analytic continuation has positive real part at least $e^{-30b}/2$ and magnitude at most $e^{24b}$. Its principal log is analytic there with magnitude at most $30b+4$. The same Fourier tail estimate gives a real polynomial $v$ of the stated degree approximating $\log p_j$ uniformly within $\zeta/(2M)$ on the sphere. It is admissible in the minimum, and normalizing $e^v$ increases the log error to at most $\zeta/M$.

For the actual conditional law $\nu$ under $G_0$, it follows pointwise on its histories that
$$
   0\le\mathcal H_d(\nu)-H(\nu)
      \le D(\nu\Vert p_j\,d\xi)+\zeta/M .
$$
Sum under $G_0$. With no opposite pin the sum of relative entropies is $D(G_{0,X}\Vert P_{0,X})$. With the pin it is $D(G_{0,XY_*}\Vert P_{0,XY_*})-D(G_{0,Y_*}\Vert P_{0,Y_*})$. Both are at most $D(G_0\Vert P_0)=\kappa$ by the chain rule. The reference log densities are bounded at fixed lattice size, so the conditional entropies are integrable. The errors in the two summed entropies each lie in $[0,\kappa+\zeta]$. Their **difference** has absolute value at most $\kappa+\zeta$. This proves the first inequality, including when the retained conditional densities have zeros.

**Proof of the purity inequality.** The square root of the retained opposite-cut density is the kernel $G_s/\|G_s\|_2$ in Haar coordinates. Its matrix element between the unit marginal square roots is the affinity with the product law, at least $\exp(-I_{G_0}/2)$ by Jensen. Its fourth power is bounded by the fourth power of the operator norm and hence by the fourth power of the Schatten 4-norm. The latter is precisely $Z_4^G/(Z_2^G)^2$ by symmetry and cyclic integration. This proves (19) even for a non-positive-semidefinite $G_s$.

### The outstanding upper estimate

At $n=4s$ the [sharp purity transfer](WILSON_PURITY_ANGLE.md#1-what-this-changes) with relative Hilbert–Schmidt error at most $0.005$ applies if
$$
        F_d+\kappa+\zeta\le-\tfrac12\log(0.940218)
                            =0.03082175785\ldots .                 \tag{20}
$$
For example one can use the conservative ceiling $F_d+\zeta\le0.0207$ with $\kappa\le -2\log(0.995)$. For the original ring one can use $F_d+\zeta\le-\tfrac12\log(0.9369)$. A limitation of (20) is that large mutual information confined to rare events can make it fail even at high purity. The stopped comparison of §11 has a converse in terms of purity.

The [numerical record](data/wilson_link_reveal.json) includes twelve checks where a hard constraint couples a pin to ternary symbols without changing any of their conditional first moments. The omitted information is positive in all twelve. The [script](scripts/wilson_link_reveal.py) also checks the rounded $0.0207$ budget with rational arithmetic, using $e^{-x}\ge1-x+x^2/2-x^3/6$ at $x=0.0414$.

Equation (19) puts a uniform budget on the information missed by the retained one-link moments. It does not control the reduction in the fitted entropy itself when the opposite cut is revealed. The defect counts alone supply no such bound. This is the missing estimate for this route along a continuum sequence.

### An upper estimate from squared changes in the conditional moments

It suffices to do the minimization for the prefix alone. Take a basis $\phi$ of the polynomial space modulo constants. Given $r$, write $v_r$ for a minimizer before pinning $Y_*$, $q_r=e^{v_r}/\int e^{v_r}$ and $\Sigma_r=\operatorname{Cov}_{q_r}(\phi,\phi)$. This matrix is positive definite by the Haar lower bound on $q_r$. Write
$$
 \Delta_j=\mathbb E_{G_0}[\phi(U_j)\mid r,Y_*]
             -\mathbb E_{G_0}[\phi(U_j)\mid r],\qquad
 R=4(12b+1),\qquad c_R=(R-1+e^{-R})/R^2 .
$$
Then
$$
 \boxed{\displaystyle
         F_d\le \frac1{4c_R}\sum_j
            \mathbb E_{G_0}\Delta_j^\top\Sigma_r^{-1}\Delta_j .}   \tag{21}
$$
There is no need to fit $v_{r,y}$ to use this upper bound. The scalar multiplier grows only linearly in $1+b$. The inverse covariances may still be large.

To prove it, fix $r,y$ and let $w=v_{r,y}-v_r$ be the change in minimizer. Its oscillation is at most $R$. Along the straight segment the normalized exponential density at parameter $t$ dominates $e^{-Rt}q_r$. The second derivative of the log normalizer is the variance of $w$ there, hence at least $e^{-Rt}\operatorname{Var}_{q_r}w$ by the minimum over constants formula for variance. The first derivative of the unpinned objective at $v_r$ along this segment is nonnegative even for a boundary minimizer. Write $w=a^\top\phi+\mathrm{const}$. Taylor's formula and $\int_0^1(1-t)e^{-Rt}dt=c_R$ bound the decrease in the **pinned** objective from $v_r$ to $v_{r,y}$ by
$$
    a^\top\Delta_j-c_R a^\top\Sigma_r a
                   \le \Delta_j^\top\Sigma_r^{-1}\Delta_j/(4c_R).
$$
Averaging the pinned objective at $v_r$ recovers the unpinned minimum, proving (21). In particular a sum at most $4c_R(0.0207-\zeta)$ with $0<\zeta<0.0207$ suffices under the error hypothesis of (20). The [finite checks](data/wilson_link_reveal.json) verify the comparison on 81 ternary examples, 39 of them with at least one boundary minimizer. This last upper estimate concerns the actual conditional moments. No bound at that scale is supplied by the one-step defect or Hessian estimates.
