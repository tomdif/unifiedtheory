# Interpolating a posterior change on compact links

27 December 2026 · Proof for review · [Component variance](WILSON_FIXED_RANGE_EXCHANGE.md#4-an-inequality-retaining-component-events) · [Simultaneous moments](WILSON_STACK_ENERGY_MOMENTS.md) · [Weighted conclusion](WILSON_WEIGHTED_POSTERIOR_GAP.md)

## 1. A pair on a specified region

Use the notation and parameters of [the fixed-range exchange](WILSON_FIXED_RANGE_EXCHANGE.md). Fix a candidate $C$ of $k$ tiles, $B=B_C$ the list of free links to be changed, and $U,W$ the first sample and the exact new interior given the common outside. In particular **before applying the indicator** $\mathbf1_{E_C}$, given the data and the common exterior, $U_B,W_B$ are independent with the same conditional density. Each full sample has the correct marginal in the original joint law.

The event can depend on additional original variables, including the second replica and the graph indicators. Let $h$ be its conditional probability given $D,U,W$. Write $\mu$ for the joint law of $D,U,W$. Thus $0\le h\le1$ and $\int h\,d\mu=\Pr(E_C)$. No invariance under **partial** swaps of the graph is claimed.

Let $A$ be the $R$-enlargement of the support $A_C$, with $R$ sufficient for the raw stencils, canonical reference and local gauges. We can ensure
$$
      |A|\le M^{23} k,\qquad |B|\le M^{24} k.                       \tag{1}
$$
Indeed each tile enlarged by $l+R$ has at most $C l^4$ sites, $l\le M^5$, and the free link count per site is at most $M$. When using the energy $S_x$ from [the moment inequality](WILSON_STACK_ENERGY_MOMENTS.md#3-one-exponential-inequality-including-the-transformed-variables), omit the $Z$ summands and denote what is left by $s_x$. It is nonnegative and each marginal satisfies
$$
       \mathbb E \exp\left(M^{-1}\sum_{x\in A} s_x\right)\le e^{|A|}.
$$

## 2. Paths and their density cost

Order $B$ deterministically. Swap earlier links in the pair. To move the next link $e$ of the first member from $g$ to $g'$ put $L_e=\log(g^{-1}g')$, and use at that coordinate in the **two** members
$$
                 (g e^{tL_e},\,g' e^{tL_e}),\qquad 0\le t\le1 .
$$
For each fixed $t$ this map preserves product Haar. In coordinates $(g,g^{-1}g')$ it fixes the second coordinate because $e^{tL_e}$ commutes with $g^{-1}g'=e^{L_e}$, and right translates the first by a function of the second. A general noncommuting right multiplier would not have this property. A measurable logarithm at $-1$ suffices. At the next link start afresh with all earlier pairs literally swapped, so the first path concatenates. The second member is solely a device for controlling volume.

Let $F_{e,t}$ denote this operation including the earlier swaps, leaving $D$ and the exterior fixed. Write $r_{e,t}(u,w)$ for the ratio of the conditional pair density at the initial point to that at its image. Then
$$
 \begin{aligned}
 \log r_{e,t}(U,W)&\le M^2
                \left(|A|+\sum_{x\in A}(s_x(U)+s_x(W))\right),\\
 b |L_e|^2 &\le C\left(s_{x(e)}(U)+s_{x(e)}(W)\right).               \tag{2}
 \end{aligned}
$$
Here $M$ can be increased as an initial polynomial. To see the second inequality, use the shortest-arc distance via the common canonical reference. Each intermediate group coordinate in either array is at distance at most a constant times the sum of the two initial distances from its reference. For the moving second member use the same triangle inequality, since its path length is $|L_e|$.

Each unnormalized local factor of the original law can be written as $e^{-b h}$ for a Wilson price, or $e^{-b p_h}\chi_b$ for a pin, up to constants. Its value is at most one. At the image, the negative log of such a factor is at most a constant times one plus the sum on a fixed neighborhood of the two initial scaled squared deviations and the scaled final face squares. Indeed in a local gauge the canonical lift is within a bounded sum of nearby final face chords of identity. The classical prices are smooth with zero gradient at identity and are bounded on the full compact domain, so this quadratic upper bound holds globally. When the pin mean has length at least $1/2$, $-\log\chi_b$ is bounded by a constant. Otherwise it is at most $C\log(1+b)$, and a fixed positive lower bound on one of the local unscaled deviations or final face chords pays that cost after scaling. The same inequalities hold for every pin level. The two conditional normalizing constants cancel because the exterior is unchanged. Summing only affected local factors proves the first line of (2), with the incidence constants dominated by increasing $M$ before choosing $l$. In particular the cost is charged to actual energies, without a worst-case factor $e^{C b |B|}$.

## 3. Projected density of an intermediate link change

Let $\mu_1$ be the marginal law of $(D,U)$. Define $w_{C,e,t}$ by projecting the measure
$$
                   (F_{e,t})_*(h |L_e|^2\,\mu)
$$
to the data and first member, and taking the density relative to $\mu_1$. This is well defined by positivity on each pair of interiors and preservation of Haar. We use $p=1+M^{-100}$, which is fixed independently of $b$ for a fixed depth. Conditional Jensen and a change back to the initial variables give
$$
 \int w_{C,e,t}^p\,d\mu_1
             \le\int h^p |L_e|^{2p} r_{e,t}^{p-1}\,d\mu.             \tag{3}
$$
In particular **only $p-1$ multiplies the log cost**. The extra power of the density is canceled by changing variables. This is the step where taking an unconditional bound on the conditional probability of $E_C$ after interpolation would be incorrect.

The simultaneous moments in §1 give
$$
          \mathbb E_\mu r_{e,t}^{3(p-1)}\le e^k .
$$
Indeed put $\lambda=3(p-1)M^2$. The deterministic cost contributes $\lambda|A|$ to the log. By Cauchy and then Jensen with $2M\lambda\le1$, the random part contributes at most $2M\lambda|A|$. Use (1) and enlarge the absolute lower threshold on $M$. Also $(\mathbb E |L_e|^{6p})^{1/(3p)}\le C M/b$ by the second line of (2) and the single-site exponential moments, since $p\le2$. Hölder in (3) with three equal exponents yields
$$
             \boxed{\displaystyle
 \|w_{C,e,t}\|_p\le\frac{C M}{b}
                     e^{k/(3p)}\Pr(E_C)^{1/(3p)} .}                  \tag{4}
$$
All probabilities here are under the true sampling law, including the recorded links. The estimate holds for the density averaged over $t$ by Jensen or Minkowski.

This argument uses the full volume of the exchanged component in (2). It obtains an exponent above one, uniformly as $b$ grows, because the cost is paid in scaled energies with an exponential moment on **every deterministic support**. The exponent can be very close to one and degrades with the depth.

