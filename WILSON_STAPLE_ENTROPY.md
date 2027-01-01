# From the Wilson wall estimate to entropy factorization

24 December 2026 AST · Proof for review · [Wall proof](WILSON_STAPLE_WALL.md) · [Gemini Route B Wave 21](mass_gap_swarm_20261221/route_b_affinity/WAVE21_TRACK_OMEGA1_POLCHINSKI_HORMANDER_LSI_AND_SAVVIDY_ABSORPTION.md) · [Rational checks](scripts/wilson_staple_entropy.py) · [Record](data/wilson_staple_entropy.json)

## 1. Result

Use the $0\le b_p\le0.700$ hypotheses of [the fixed-wall estimate](WILSON_STAPLE_WALL.md) for four-dimensional $SU(2)$ with Wilson action. Take rectangular domains with at least 16 vertices per axis, periodic or with arbitrary exterior links fixed, allowing mixtures of the two. Write $\mu$ for the probability, $E_i$ for conditional averaging in link $i$, and $\operatorname{Ent}_\mu f=\mu(f\log f)-(\mu f)\log(\mu f)$. For bounded nonnegative $f$,
$$
        \operatorname{Ent}_\mu f\le
        2.2\cdot10^{17}\sum_i\mu\operatorname{Ent}_{i}f ,              \tag{1}
$$
where the entropy on the right uses the conditional one-link probability. For smooth real $g$ the unit $S^3$ gradients obey
$$
         \operatorname{Ent}_\mu(g^2)\le
             1.9\cdot10^{18}\sum_i\mu|\nabla_i g|^2 .                  \tag{2}
$$
These constants are deliberately large and independent of the volume. In (1) Jensen gives $\mu\operatorname{Ent}_i f\le\mu[(f-E_i f)\log f]$ for positive $f$. Hence the relative entropy under the rate-one-per-link heat bath decays at rate at least $1/(2.2\cdot10^{17})$ by differentiation. Equation (2) also holds in the unique infinite-volume law for smooth cylinder functions by local convergence.

[Wave 21](mass_gap_swarm_20261221/route_b_affinity/WAVE21_TRACK_OMEGA1_POLCHINSKI_HORMANDER_LSI_AND_SAVVIDY_ABSORPTION.md) targets a logarithmic Sobolev bound by even-star transport. This proof derives it from the fixed-wall heat-bath gap and covariance bound. It covers the full link space, hence gauge-invariant functions as well. We use no comparison of matched Wilson and heat-kernel coefficients.

## 2. An additive entropy estimate

Let $L,R$ be two sets of coordinates, with their joint law having density $r$ with respect to the product of the two marginals. Suppose $|\log r|\le D$ with $D\ge0$. Other coordinates can be present in the full probability $\mu$. Write $f_L=\mathbb E[f\mid L]$ and similarly $f_R$. We will use
$$
 \operatorname{Ent}_\mu f_L+\operatorname{Ent}_\mu f_R
     -\operatorname{Ent}_\mu f
 \le C(D)\operatorname{Var}_\mu\sqrt f,\qquad
 C(D)=\begin{cases}
           8D & D\le1,\\
           40+5D & D>1 .
        \end{cases}                                                  \tag{3}
$$
In particular $C(D)\le5D+40\sqrt D$. We include the proof because a loss exponential in $D$ in the large-dependence regime would give poor control at a cut through many sites.

By homogeneity assume $\mu f=1$. Project onto the joint coordinates, putting $p=\mathbb E[f\mid L,R]$ and $u=f_L,\ v=f_R$. The left side is at most $\int p\log(uv/p)\,d\mu_{LR}$ by Jensen. Let $\sigma^2=\operatorname{Var}_\mu\sqrt f$. Both $\sqrt u,\sqrt v$ have mean at least $\mu\sqrt f$ and second moment one, so their variances are at most $\sigma^2$. In particular $\int|u-1|\le2\sigma$ by factoring into $\sqrt u\pm1$ and using Cauchy–Schwarz. The same holds for $v$.

For $D\le1$, by $p\log(uv/p)\le uv-p$, the integral is at most
$$
 \int (u-1)(v-1)(r-1)\,d\mu_L d\mu_R
       \le4(e^D-1)\sigma^2\le8D\sigma^2 .
$$
For arbitrary $D$, split into the bad set $J=\{u>9\}\cup\{v>9\}$ and its complement. With $\nu=p\,\mu_{LR}$ we have
$$
 \mu_{LR}(J)\le\tfrac12\sigma^2,\quad
 \nu(J)\le\tfrac92\sigma^2,\quad
 (\nu_L\otimes\nu_R)(J)\le\tfrac92\sigma^2 .
$$
Indeed if $x=\sqrt u>3$ then $x-\mu x\ge2$ and $x-\mu x\ge2x/3$. Integrate their squares and repeat for $v$.

On $J^c$ use $uv-p=(u-1)(v-1)+u+v-1-p$. The integral of the first term there is at most $32\sigma^2$ by Cauchy–Schwarz, since $(u-1)^2\le16(\sqrt u-1)^2$ there and $\int(\sqrt u-1)^2\le2\sigma^2$. The last four terms have integral zero over the whole space, so on $J^c$ they cost at most $\mu_{LR}(J)+\nu(J)$. On $J$, use
$$
  p\log(uv/p)=p\log r+p\log(uv/(pr))\le Dp+\frac{uv}{e r}.
$$
Here $e$ is the base of natural logarithms, and the last term integrates to at most $(\nu_L\otimes\nu_R)(J)/e$. Adding proves (3). The estimates are immediate for bounded strictly positive densities and extend by adding a positive constant and taking a limit.

## 3. The finite starting inequality

For a domain of $N$ variable links use $\Gamma=0.006$ from the wall proof. Then
$$
       \operatorname{Var}\sqrt f\le
         \Gamma^{-1}\sum_i\mu\operatorname{Ent}_i f .                 \tag{4}
$$
Indeed each conditional variance of $\sqrt f$ is at most the corresponding entropy of $f$. For mean-one $f$, Jensen in the tilted probability gives $\mu(f\log f)\ge-2\log\mu\sqrt f\ge 1-(\mu\sqrt f)^2$.

Order the links. For each $i$, condition on all earlier links, and in the remaining law take $L$ to be link $i$ and $R$ the later links. The conditional density at $i$ given all others, relative to Haar, is between $\exp(-12B)$ and $\exp(12B)$ since its field has length at most $6B$. The marginal given the earlier links is a mixture with the same bounds. Therefore $|\log r|\le24B$ in (3) and $C(24B)\le124$. Conditional on the prefix, (3) says that the entropy of the projection onto $i$ alone is bounded by the mean one-link conditional entropy plus 124 times the conditional variance of $\sqrt f$. Sum by the entropy chain rule over the increasing prefixes. After averaging each variance is at most the initial variance. By (4),
$$
 \operatorname{Ent}_\mu f\le(1+124N/\Gamma)\sum_i\mu\operatorname{Ent}_i f .
                                                                    \tag{5}
$$
Only the starting domain needs the spectral gap in this argument. No gap on a jagged prefix complement is required.

## 4. Two overlapping children

If the longest side has $n\ge64$ vertices, write $2^j\le n<2^{j+1}$ and cut along a longest axis. The two children $A,B'$ are overlapping vertex rectangles, with all their internal links. Set
$$
       w=1\quad(6\le j\le9),\qquad
       w=20(j-7)\quad(j\ge10).
$$
For an interval numbered $0,\ldots,n-1$, let the first child end at $s+w-1$ and the second start at $s$. Choose $s$ uniformly among integers from $\lceil n/4\rceil$ through $\lfloor3n/4\rfloor-w$. For a cycle start with two consecutive half-cycles of lengths $\lfloor n/2\rfloor,\lceil n/2\rceil$ and extend each forward by $w$ vertices, choosing the initial point uniformly. In either case the children cover every internal link, including links crossing a cut. The new lengths are between $n/4$ and $3n/4$. A specific link belongs to both children with probability at most
$$
                         \eta_j=\frac w{2^{j-1}-w-1}.
$$
For the interval the number of positions is at least $n/2-w-1$, with at most $w$ overlaps per link. For a cycle the probability is at most $2w/n$.

Write $L=A^c,\ R=(B')^c$ in the parent set of links and $O=A\cap B'$. No plaquette has a link in both $L$ and $R$. The largest possible span of a plaquette along this axis is one step, whereas a link in each complement would require vertices at least $w+1$ steps apart across an overlap. After integrating out $O$ the only factor coupling $L,R$ is the partition function of the overlap. With all exterior links fixed, let $V,W$ be the sums of the exponent terms involving both $O,L$ or both $O,R$, respectively. Write $Z(s,t)$ for the integral over $O$ with these sums multiplied by $s,t\in[0,1]$. Then
$$
 \Delta=\log Z(1,1)-\log Z(0,1)-\log Z(1,0)+\log Z(0,0)
       =\int_0^1\int_0^1\operatorname{Cov}_{s,t}(V,W)\,ds\,dt .
$$
The joint law is a product tilt by $e^\Delta$. Thus $|\Delta|\le K$ gives $|\log r|\le4K$ by dividing by the two marginal factors and including the normalizer.

Each of $V,W$ contains at most $6n^3$ terms, covering up to two interfaces with three transverse axes. Such a term has a single internal overlap link. For $w=1$ comparison of $Z(1,t)$ to $Z(0,t)$ gives $K=12 B n^3$ by the sup norm of $V$. For $w\ge60$ the overlap consists of one or two rectangles, each with all sides at least 16. In the latter case the conditional laws factorize across the two, since their separation is larger than one step. The mixed plaquettes for one side use distinct transverse links in the end slices. Thus $\|dV\|^2,\|dW\|^2\le6 B^2 n^3$ and the projected supports have separation at least $w-1$ in each rectangle. Applying [the weighted inverse estimate](WILSON_STAPLE_WALL.md#3-how-to-handle-fixed-exterior-links) at $m=1/8$ and summing by Cauchy–Schwarz gives
$$
         K=1600 n^3 e^{-(w-1)/8},\qquad
       \frac{6 B^2}{0.006-3(0.173)(\cosh(1/8)-1)}<1600 .
$$
This applies at every $(s,t)$ since each weight only decreases.

If a common entropy factor $C_{\rm child}$ is valid on both children uniformly in their exterior, then (3) and the chain rule give
$$
 \operatorname{Ent}_\mu f\le\mu\operatorname{Ent}_A f+
       \mu\operatorname{Ent}_{B'} f+C(4K)\operatorname{Var}_\mu\sqrt f.
$$
Use the child inequalities conditionally. The single-link conditional entropies in each are exactly the parent ones for those links. Averaging over the cut and invoking (4) proves the recursion
$$
        C_{\rm parent}\le(1+\eta_j)C_{\rm child}+
                                 \frac{5D_j+40\sqrt{D_j}}\Gamma,      \tag{6}
$$
where $D_j$ bounds $4K$ throughout the band. This inequality describes admissible factors, with the child term taken as the worst for any allowed cut.

## 5. Uniform bound and passage to gradients

When $n<64$ use (5) with $N\le4\cdot64^4$. Along any branch, a given band occurs at most 12 times, since each dimension can be cut at most three times there by $(3/4)^3<1/2$. For $6\le j\le9$ take $D_j=48B(2^{j+1})^3$. For $j\ge10$, take $D_{10}=34\,500\,000\,000$ and ratio $2/3$ thereafter, using $8e^{-20/8}<2/3$. These choices give
$$
 \sum_{j\ge6}D_j<145\cdot10^9,\qquad
 \sum_{j\ge6}\sqrt{D_j}<1\,410\,000,\qquad
 12\sum_{j\ge6}\eta_j<5 .
$$
For the last inequality the denominators at $j\ge10$ are at least $(11/25)2^j$ and $\sum_{j\ge10}20(j-7)2^{-j}=160/1024$. Thus the amplification of any term in (6) is at most $e^5<149$. Summing (6) proves (1), with the [rational check](scripts/wilson_staple_entropy.py) giving a factor below $2.16\cdot10^{17}$ before rounding.

For (2) we show that one-link entropy costs at most $8.41$ times the conditional gradient integral. Probability area on the unit $S^3$ satisfies
$$
           \operatorname{Ent}_\sigma(g^2)\le\int|\nabla g|^2\,d\sigma .
$$
For completeness, lift $g$ radially to $g(X/|X|)$ for a standard four-dimensional Gaussian $X$. Its Gaussian energy is the spherical energy times $\mathbb E|X|^{-2}=1/2$. One can smooth through the origin with a radial cutoff on radius $\varepsilon$ at energy cost $O(\varepsilon^2)$. The Gaussian inequality $\operatorname{Ent}(G^2)\le2\mathbb E|\nabla G|^2$ follows by integrating the entropy derivative of $P_t h(x)=\mathbb E[h(e^{-t}x+\sqrt{1-e^{-2t}}X)]$ for $h=G^2+\delta$. Gaussian integration by parts gives dissipation $\int|\nabla P_t h|^2/(P_t h)$, bounded above by $e^{-2t}\int|\nabla h|^2/h$ by Cauchy–Schwarz and invariance. The limit at infinity is constant. Let $\delta$ decrease to zero.

For a conditional tilt $\rho=d\pi/d\sigma$ with field length $r\le4.2$, use this on $g\sqrt\rho$ with $|\nabla\log\rho|\le r$ and $|\log\rho|\le 2r$. This gives
$$
       \operatorname{Ent}_\pi(g^2)\le
            2\pi|\nabla g|^2+(2r+r^2/2)\pi g^2 .
$$
To center it, for $u=g-\pi g$ and constant $a=\pi g$ use
$\operatorname{Ent}((a+u)^2)\le\operatorname{Ent}(u^2)+2\pi u^2$.
Indeed the second derivative of $\|a+t u\|_p^2$ is bounded above by $2(p-1)\|u\|_p^2$ for $p>2$ by differentiating and applying Hölder. The derivative at $t=0$ vanishes. Integrating gives $\|a+u\|_p^2\le a^2+(p-1)\|u\|_p^2$ with equality at $p=2$. Right differentiation there proves the stated inequality, since the derivative of a squared norm is one half of the entropy. The case $a=0$ is immediate. Apply the tilted inequality to $u$, and then the [one-spin Poincaré gap of 3](WILSON_STAPLE_WALL.md#5-from-conditional-updates-to-diffusion). The final coefficient is at most
$$
         2+(2\cdot4.2+4.2^2/2+2)/3=1261/150<8.41 .
$$
Combining with (1) proves (2).

## 6. Verification boundary

Run the [wall replay](WILSON_STAPLE_WALL.md#6-replay) for the conditional spectral and correlation inputs, followed by

~~~sh
python3 -B scripts/wilson_staple_entropy.py
~~~

The entropy script verifies the finite scalar calculations with rational arithmetic and Taylor remainders. Equations (3)–(6), the geometry of the cuts, and the continuous functional inequalities are analytic arguments in this note. Uniformity at one range of lattice couplings gives no control yet as the lattice spacing tends to zero.
