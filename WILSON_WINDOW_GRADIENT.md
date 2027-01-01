# Passing a small expected gradient through many blocking steps

27 December 2026 (New York) · Conditional proof for review · [Exact local terms](WILSON_WINDOW_TAILS.md) · [Prefix exchange](WILSON_SPLIT_PREFIX.md) · [Local application](WILSON_SMALL_BOX_TAIL.md)

## 1. Estimate for one window

Use the setting and inputs of [the prefix comparison](WILSON_SPLIT_PREFIX.md). Take any real $H=H(U_N)$ bounded by one. On the sampled law set
$$
     H_i(U_i)=\mathbb E[H\mid U_i],\qquad
     d_i=\max_e \mathbb E|\nabla_e H_i|\quad (i<N),
$$
using link gradients on the unit three-sphere. For any fixed exponent $K\ge1$, if $h<j<N$, $b=b_h$ is sufficiently large, $S_h\ge b^{300}$ and $D_j/D_h\le b^K$, then
$$
 \boxed{\displaystyle
              d_h\le e^{b^{C_K}}\, d_j^{\,b^{-204}} .}             \tag{1}
$$
All averages are in the true sampled history. Neither $N$ nor $P$ enters the constant. The bound can be enormous for ordinary values of $d_j$. It is useful here because the initial gradient will be exponentially small in $D_j^{1/2}$ or better, in the ordered limits at **each fixed** $j$.

The versions $H_i$ are differentiable in the output links even for Borel $H$. Indeed at the last forward step generating $U_i$, keep the tag seeds and use the ordinary positive noise likelihood, with all finer data still integrated. At each fixed mesh its differentiated factors are bounded multiples of the original ones. No differentiation in a predictor or in the input field is required. By the Markov property of the history one has $H_h=\mathbb E[H_j\mid U_h]$. In each real left coordinate the derivative equals
$$
   \nabla_{e,\nu} H_h(V)=
          \operatorname{Cov}\big(H_j(U_j),G\mid V\big),\qquad V=U_h,
                                                                    \tag{2}
$$
where $G$ is the corresponding component of the [tag-retained noise score](../yang_mills_mass_gap/circle/plaquette_gap_20261211/physical/transfer/volume.md#3-a-score-covariance-bound-for-the-actual-kernel) at edge $e$ of step $h+1$. We have $|G|\le C b$. At fixed $V$, $G=G(V,x)$ uses a deterministic polylogarithmic seed ball $A$ about $e$ by (P33), (P43) and the local read cones. More explicitly, the tag uniforms for the first step are among its sampled coordinates. Tree gauge and the restoration of frames leave the likelihood unchanged with the usual lifted gauges. One first differentiates the ordinary forward integral and then samples the resulting conditional covariance by the inverse representation. Differentiating a reparametrized seed law while holding the inverse maps fixed would not give (2).

## 2. The cost of a single change

Write $f(x)=H_j(U_j(x))$ at common $V$ and use the graph of two independent arrays $x,y$ from the prefix comparison. For a root site $a$ let $D(a)$ be the deterministic list of its possible descendant links at level $j$, of size at most $b^{C_K}$. Any two arrays differing just at $a$ generate the same $U_j$ off $D(a)$. For a field $u$ at level $j$ set
$$
  q_a(u)=\tfrac12\left|H_j(u)-
                 \int H_j(u_{D(a)^c},z)\,d{\rm Haar}^{D(a)}(z)\right|.
$$
It takes values in $[0,1]$, and
$$
                   \mathbb E q_a(U_j)\le e^{b^{C_K}} d_j .         \tag{3}
$$
Indeed, given the outside links, the density on any $n$ links at level $j<N$ is between $e^{-C b_{j+1} n}$ and $e^{C b_{j+1} n}$ against product probability Haar. Condition first on the input and tags of the step producing them and then mix. Use the upper bound, telescope the product Haar difference one link at a time, and use the lower bound to compare the integrated gradients back. The single-link Haar estimate in this telescoping follows by joining $u$ to $u z$ along a geodesic of length at most $\pi$ for each fixed $z$ and integrating in $u$ by right invariance. Here $b_{j+1}\le C_K b$ by the calendar. This proof controls an average at one endpoint and does not lose a reciprocal power proportional to the number of coordinates.

Let $C_A$ be the union of the final components that meet $A$. Exchange them in order of least site, following the internal orders in [§4 of the comparison](WILSON_SPLIT_PREFIX.md#4-two-stages-of-one-prefix). For $a$ in that union, let $f_a^-,f_a^+$ be the values of $f$ just before and just after the step at $a$. The two reported $j$-fields $u^-,u^+$ differ only on $D(a)$, so
$$
               |f_a^--f_a^+|\le 2q_a(u^-)+2q_a(u^+).
$$
For a site outside $C_A$ one can still define both fields by swapping the preceding complete selected components and using both prefixes in $C(a)$. These extensions obey the same bounds. The preceding operation is selected from the graph alone. The expectation of each $q_a$ after the corresponding prefix is bounded by [estimate (2)](WILSON_SPLIT_PREFIX.md#1-the-comparison) applied to (3). For $d_j\le1$, Schwarz and $0\le q_a\le1$ yield
$$
       \mathbb E[\mathbf1_{a\in C_A}|f_a^--f_a^+|]
          \le e^{b^{C_K}} \Pr(a\in C_A)^{1/2}
                                       d_j^{\, b^{-202}/2}.         \tag{4}
$$
We have used the prefix comparison on **both** endpoint marginals. No assumption about conditional typicality along the path has been made.

## 3. Localizing a conditional covariance

The two arrays are conditionally independent before the exchange. For any measurable $|\sigma(V)|\le1$ the covariance in (2) therefore satisfies
$$
 \begin{aligned}
   \mathbb E[\sigma(V)\operatorname{Cov}(f,G\mid V)]
    &=\mathbb E[\sigma(V) f(x)(G(V,x)-G(V,y))]\\
    &=\mathbb E[\sigma(V)(f(x)-f(x^{C_A}))G(V,x)] .
 \end{aligned}
$$
The second equality exchanges $C_A$ in the second term only. It uses exact probability preservation, since **every** read of $G$ was exchanged. Thus even a score involving many neighboring link and tag variables poses no fixed-pin condition.

By (1) of the prefix comparison and polynomial lattice growth,
$$
              \sum_a\Pr(a\in C_A)^{1/2}
                  \le \sum_{v\in A}\sum_a
                      C e^{-d(v,a)/(2b^{90})}\le b^{C_K}.
$$
Telescope the changed $f$ and use (4). Taking the sign $\sigma$ for each component of the gradient proves (1) for $d_j\le1$. For larger $d_j$ use just the bound on $G$ in (2). All inequalities were finite. In particular the estimate also gives zero if $d_j=0$.

## 4. Iteration starting at a fixed level

Let $\overline{\lim}$ mean the mesh upper limit at each period and then the upper limit in period. Suppose for all sufficiently high fixed levels $j$ we have
$$
        d_j\le C\exp(-c D_j^{1/2})+o_j(1),                         \tag{5}
$$
where $o_j(1)$ vanishes in those ordered limits for fixed $j$, with no uniformity in the level required. Then
$$
              \boxed{\displaystyle
                    \overline{\lim}\ d_h=0}                        \tag{6}
$$
at **every sufficiently high fixed level** $h$. The same conclusion holds along a diagonal on which all the individual bounds in (5) hold. We keep $B,\xi$ and the schedule controls fixed.

Take $k=1000$, $K=k+1$. Start at $h=h_0$ high enough for (1) and $D_i\ge b_i^{300}$ at every $i\ge h$. Use $h_{i+1}$ the first level with ratio $D_{h_{i+1}}/D_{h_i}\ge b_{h_i}^k$. The one-step polylogarithmic overshoot gives a ratio at most $b_{h_i}^{k+1}$, as in [the window iteration](../yang_mills_mass_gap/circle/plaquette_gap_20261211/physical/transfer/fixed.md#3-passing-down-the-windows). Stop as soon as $D_l\ge X$, $l=h_q$, for an arbitrary large **fixed** $X>D_h$. There are $O(\log X)$ windows and $D_l\le X(1+\log X)^{C_K}$ once $X$ is large. These constructions fit on sufficiently deep meshes. If schedules vary, the possible indices through the stopping index lie in a finite range depending on $X$ by $D_i\ge3^i$ and the crossing overshoot. All parameters through any fixed index are uniformly bounded by the one-step controls. Hence the maximum error in (5) over the possible final indices still vanishes at fixed $X$.

With $a_i=b_{h_i}^{-204}$ the exponent retained is bounded below by
$$
       \prod_{i<q} a_i
                 \ge (D_l/D_h)^{-204/k}.
$$
Use (5) first at fixed $X$ and then take ordered upper limits in the finite iteration. The last gradient can be bounded by $2 C e^{-c D_l^{1/2}}$ eventually in these limits, enlarging $C$ if needed. Consequently
$$
         \overline{\lim}\ d_h
           \le \exp\{C'(1+\log X)^{C_K+1}
                            - c' X^{\,1/2-204/k}\}.
$$
This follows by summing the log constants of (1) without discounts, and discounting the negative log of the last bound by the full product. Zero gradients can be handled by the original product of powers. Sending $X\to\infty$ proves (6). In particular no $o(1)$ error is raised to a power tending to zero before its limit has been taken.
