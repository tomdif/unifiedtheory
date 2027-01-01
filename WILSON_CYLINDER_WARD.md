# A local response bound for the three Wilson cylinders

1 January 2027 · Analytic calculation for review · [Three-cylinder criterion](WILSON_MARKED_CUT.md#test-2-three-cylinders-at-one-spatial-volume) · [Hankel cylinders](WILSON_HANKEL_CYLINDERS.md) · [Conditional Wilson star](WILSON_PINNED_SAVING_AUDIT.md#7-uniform-saving-with-fluctuating-exterior-links-and-a-periodic-comparison)

**Result.** The ordinary residual is bounded above by an exponential of a sum of one-step conditional variances. At every summand one can work on just two ordinary independent rings, with two choices of lengths. An average relative loss of order $1/D$ under **one** local redraw would suffice at $D$ ticks per physical unit. The response can in turn be bounded below by a sum of squares of local conditional expectations of Wilson forces. All finite comparisons below hold without an assumption on mixing, clustering, thermal entropy, running coupling or limiting spectrum. The required lower bound on the accumulated response on the refining four-dimensional Wilson family is open.

The two replicas avoid setting a relative scale between kernels on different clocks. They adapt the [spatial-shift comparison](WILSON_SHIFT_COLUMNS.md) by distributing extra time steps between the replicas. The final correlation gives the three-cylinder residual exactly, all four choices of the two insertions are ordinary geometries, and a linear prediction at each interior pair suffices. The [earlier shortening calculation](WILSON_LOCAL_CLOCK.md#5-what-a-surviving-signal-must-do) uses an extensive deletion score at two well-separated times. Here the input involves no exponential estimate of a two-point function.

## 1. The finite bound

Use the isotropic $SU(2)$ Wilson action at half-trace coefficient $\beta>0$ with probability Haar and all sectors. Spatial sides are $L=PD$ ticks, $P$ a positive multiple of four. The first argument of $Z$ counts **ticks**. Set $n=L/2$, $h=2D$, and
$$
 R=1-\frac{Z(L+h)^2}{Z(L)Z(L+2h)} .
$$
Use the same spatial volume, regulator and coefficient throughout. Let $K_t(x,y)$ be the $t$-tick kernel of the symmetric transfer including half the spatial weight at each end. It is pointwise positive at positive times. Use $r=2$, $N=(n-r)/2\ge2$, and $\ell_j=r+2j$ for $0\le j\le N$. Write $z=(x_1,y_1,x_2,y_2)$ for four complete spatial cuts, a pair on each replica. Define
$$
 A_\ell(z)=K_{\ell+h}(x_1,y_1)K_\ell(x_2,y_2),\quad
 B_\ell(z)=K_\ell(x_1,y_1)K_{\ell+h}(x_2,y_2),\quad
 W_j(z)=\frac{A_{\ell_j}(z)-B_{\ell_j}(z)}
               {A_{\ell_j}(z)+B_{\ell_j}(z)} .
$$
A common transfer normalization cancels pointwise. Equivalently this is the hyperbolic tangent of half the difference of the two log kernel ratios. The spatial half weights drop out.

At each $1\le j<N$ use the following two experiments $b$.

* In experiment $=$ the first ring has length $L+2h$ and the second $L$.
* In experiment $\ne$ both have length $L+h$.

The two rings in either experiment are independent. In the first ring read the endpoints of a forward arc of length $\ell_j+h$, and in the second of length $\ell_j$. The initial positions in each ring are arbitrary. Denote the resulting four slices by $Z_j$. Also record $Z_{j-1}$ by moving the two ends of each arc inwards by one tick, and $Z_{j+1}$ by moving both ends outwards by one tick.

Put
$$
 d_j^b=
 \frac{\mathbb E_b\operatorname{Var}_b(W_j(Z_j)\mid Z_{j-1},Z_{j+1})}
      {\mathbb E_b W_j(Z_j)^2},\qquad
 d_j=\min(d_j^{=},d_j^{\ne}) .
$$
Use zero if a denominator vanishes. The numerator equals half the expected squared change on redrawing the four slices between their two immediate neighbors. This is a product of four ordinary bridges of two ticks each. Smaller updates also give a valid lower test, as in §3. The denominator uses the second moment, even in a single experiment where the mean need not vanish.

Then
$$
 \boxed{\displaystyle R\le\frac{2}{1+\exp(2\sum_{j=1}^{N-1}
                 \operatorname{arctanh}d_j)}
            \ \le\ 2\exp\!\left(-2\sum_{j=1}^{N-1}d_j\right).}      \tag{1}
$$
Equivalently the first bound is $2u/(1+u)$ with $u=\prod_j (1-d_j)/(1+d_j)$, meaning the product of the ratios even when one $d_j=1$. No unknown ratio of partition functions enters either experiment.

For example, an average $d_j\ge (2a-o(1))/D$ in the sense
$$
 \frac{D}{N-1}\sum_{j=1}^{N-1}d_j\ \ge\ 2a-o(1)                    \tag{2}
$$
on cofinal witnesses in the order of [the three-cylinder test](WILSON_MARKED_CUT.md#test-2-three-cylinders-at-one-spatial-volume) would give its full rate $a>0$. Here $N-1=PD/4-2$. The $o(1)$ can equivalently be an arbitrary fixed small tolerance at arbitrarily late retained periods and then arbitrarily late meshes there. The physical implication still uses the upstream final record. The factor two in the second exponential in (1) is sharp for general positive transfers, as shown in §4.

## 2. A reverse martingale and two neighboring predictors

Introduce two labels $\sigma,\tau\in\{+1,-1\}$ before normalization. The first assigns $h$ extra ticks to one of the two replicas on an inner arc of base length $r$, the second does the same on the outer arc of base length $n$. Positive assigns to replica 1. Connect corresponding endpoints by four arms of $N$ ticks each. On each replica the total base length is $r+n+2N=L$. With $C_{\ell,+}=A_\ell$, $C_{\ell,-}=B_\ell$, the unnormalized density on the labels and all four-cut states is
$$
 C_{r,\sigma}(z_0)
 \prod_{j=0}^{N-1}\Big[\prod_{k=1}^4 K_1(z_{j,k},z_{j+1,k})\Big]
 C_{n,\tau}(z_N)
$$
against counting and product Haar. Symmetry of the kernel handles the backward arms. This is just integration of the two extra arcs, with the two ordinary rings remaining conditional on the labels. Equal-label corners each have mass $Z(L)Z(L+2h)$ and opposite-label corners each have mass $Z(L+h)^2$. Replica exchange flips both signs. Under the normalized mixture,
$$
 \mathbb E\sigma=\mathbb E\tau=0,\qquad
 \rho:=\mathbb E\sigma\tau=\frac{R}{2-R}.
$$
If the residual is zero there is nothing to prove. Otherwise $\rho>0$.

Integrating the first $j$ steps extends $C_{r,\sigma}$ to $C_{\ell_j,\sigma}$. Thus
$$
 \mathbb E[\sigma\mid Z_j,\ldots,Z_N,\tau]=W_j(Z_j),\qquad
 \mathbb E[\tau\mid Z_N]=W_N(Z_N).
$$
The second identity uses $\ell_N=n$. Given $Z_N$ the two signs are independent. Consequently $\xi_j=\mathbb E W_j^2$ decreases from at most one to $\xi_N=\rho$, and the centered $g_j=W_j/\sqrt{\xi_j}$ satisfy
$$
 \mathbb E g_i g_j=\sqrt{\xi_j/\xi_i}\quad(i\le j).
$$
Let $s_j=-\log\xi_j$. The Gram entry is $\exp(-|s_i-s_j|/2)$.

For interior $j$ set $x=s_j-s_{j-1}$, $y=s_{j+1}-s_j$. Linear least squares on $g_{j-1}$ and $g_{j+1}$ has residual variance
$$
 \frac{(1-e^{-x})(1-e^{-y})}{1-e^{-(x+y)}}
 \le \tanh((x+y)/4).                                               \tag{3}
$$
Indeed the off-diagonal entry of the two-predictor covariance matrix is $e^{-(x+y)/2}$, and inverting that matrix gives the quotient. The numerator is largest at $x=y$ for fixed sum. At $x=y=0$ the residual is zero by equality of the variables in $L^2$.

The conditional variance using the two complete neighboring states is no larger than (3). Conversely its expectation is at least $d_j$ after normalizing $W_j$ to $g_j$. To see this, the law at an interior state given its two neighbors uses only the two adjacent transitions. It is therefore independent of the labels given these neighbors. The ratio in the mixture is a weighted average of the individual ratios with weights proportional to the corner masses **times the respective second moments**. The two unlisted corners give the same ratios by replica exchange. Thus $4\operatorname{arctanh}d_j\le s_{j+1}-s_{j-1}$. Sum, bound $s_{N-1}\le s_N$ and $s_0,s_1\ge0$, and use $s_N=-\log\rho$ to prove (1).

The same proof permits any increasing list $0<\ell_0<\dots<\ell_N=n$ with successive spacings even. Use $(\ell_{j+1}-\ell_j)/2$ steps on every arm in that interval, and the resulting unequal bridge lengths in $d_j$. In particular the number of lattice ticks between sampled pairs need not be fixed.

### 2.1. A version using only the pair of unequal rings

There is a second finite upper bound using only experiment $=$,
$$
               \boxed{\displaystyle R\le
             2\exp\!\left(\frac{32}{7}-\sum_{j=1}^{N-1}d_j^{=}\right).}       \tag{3a}
$$
Thus one may replace the minimum in (2) by the unequal-ring response alone and $2a$ by $4a$. This option avoids the $L+h$ rings in the experiment. The slab kernels defining the statistic still use both arc lengths.

Let $\bar d_j$ denote the normalized variance loss in the mixture. Its weight on experiment $=$ is
$$
 p_j=\frac{\mathbb E[{\bf1}_{\sigma=\tau}W_j^2]}{\xi_j}
     =\frac12\left(1+\frac{\mathbb E[W_j^3 W_N]}{\xi_j}\right).
$$
Indeed, conditional on the state path, the two labels are independent and $\tau$ has mean $W_N$. After that substitution one can average $\sigma$ given the tail from $j$. Cauchy gives $2p_j\ge1-\delta_j$ for $\delta_j=e^{-(s_N-s_j)/2}$. Also $p_j\ge7/16$. For the latter, the scalar inequality
$b w z\ge(wz-z^2)/2-w^2/8$ for $0\le b\le1$ follows from the two endpoints in $b$ by completing squares. Use $b=W_j^2,w=W_j,z=W_N$ and $\mathbb E W_jW_N=\mathbb E W_N^2$.

Now $\bar d_j\ge p_jd_j^{=}$ and the single predictor $g_{j+1}$ gives $\bar d_j\le1-e^{-(s_{j+1}-s_j)}\le s_{j+1}-s_j$. Thus
$$
 \sum_j d_j^{=}
 \le 2\sum_j \bar d_j + \sum_j \delta_j d_j^{=}
 \le s_N +\frac{16}{7}\int_0^{s_N} e^{-(s_N-s)/2}\,ds
 \le s_N+\frac{32}{7}.
$$
Here the sums run over interior indices and the first estimate for $\sum\bar d_j$ is (3). This proves (3a).

## 3. A local Wilson force test

Keep the unit arm steps of §1. In each experiment lift the rings to their ordinary link laws, including the time links. Work in the spatial arrays at the four moving slices of $Z_j$. Use a coloring by four colors within each slice such that no spatial plaquette contains two links of the same color. For instance use the [four-color construction](WILSON_LOG_STRIP.md#1-what-can-be-discarded). In the four slices take the union for each color $I$. No temporal face contains two moving spatial links, because the two selected slice times in each replica are separated in both directions by at least two ticks.

For each moving link $i$ write $x_i$ for its spin, and $\nabla_i$ for the three derivatives under $x_i\mapsto\exp(su)x_i$, $u$ a unit imaginary basis vector. In the kernel $K_t(x,y)$ in its own replica, take the conditional expected vector of derivatives of the normalized half-trace of the **single** temporal plaquette touching this end link inside the slab, with the two complete end slices fixed. Call the vector $H_{i,t}$, of norm at most one. The link can be at either end. Define $\Delta_i=H_{i,\ell_j+h}-H_{i,\ell_j}$ at the same two end slices. Then
$$
 \nabla_i W_j=\pm\frac{\beta}{2}(1-W_j^2)\Delta_i,                  \tag{4}
$$
with plus in the first replica. This follows by differentiating the two log kernels. The common spatial end term cancels. No differentiation through any choice of an extremizing field is involved.

Let $\mathcal C_I$ reveal every link except the moving spatial links of color $I$. For $i\in I$, let $\mathcal C_i^*$ reveal every link except $I$ and the eight links of the star at the **head** of $i$. The head is used since (4) is expressed in the frame of the tail. With $a_\beta$ from [the star calculation §7](WILSON_PINNED_SAVING_AUDIT.md#7-uniform-saving-with-fluctuating-exterior-links-and-a-periodic-comparison), define
$$
 \begin{aligned}
 J_{j,b}&=\sum_I\sum_{i\in I}
       \mathbb E_b\left|\mathbb E_b[(1-W_j^2)\Delta_i\mid\mathcal C_I]\right|^2,\\
 J^*_{j,b}&=\sum_I\sum_{i\in I}
       \mathbb E_b\left|\mathbb E_b[(1-W_j^2)\Delta_i\mid\mathcal C_i^*]\right|^2 .
 \end{aligned}
$$
The following is a lower bound with **no division by the number of spatial links**,
$$
 \boxed{\displaystyle d_j^b\ \ge\
 \frac{\beta\max(J_{j,b},J^*_{j,b}/a_\beta)}
      {96\,\mathbb E_b W_j^2}.}                                    \tag{5}
$$
When the second moment is zero take the ratio to be zero. The conditional expectation is taken before squaring. Reversing that order would not be justified.

To prove it, fix $I$. Given $\mathcal C_I$ the hidden spins are independent, with one-link log densities $\beta x_i\cdot B_i$ up to constants and $B_i$ the sum of six unit staples. For $\mathcal C_I$-measurable real three-vectors $v_i$, write $D_v=\sum_{i\in I}v_i\cdot\nabla_i$. It acts by Haar-preserving rotations at fixed exterior. If $\ell$ denotes the conditional log density, integration by parts gives
$$
 \begin{aligned}
  \mathbb E_b (D_v\ell)^2
    &=-\mathbb E_b D_v^2\ell
      =\beta\sum_{i\in I}\mathbb E_b |v_i|^2(x_i\cdot B_i),\\
  |\mathbb E_b D_v W_j|^2
    &\le \mathbb E_b\operatorname{Var}_b(W_j\mid\mathcal C_I)\,
                 \mathbb E_b(D_v\ell)^2 .
 \end{aligned}
$$
The first right hand side is at most $6\beta\sum_i\mathbb E_b |v_i|^2$. If each $v_i$ is measurable for $\mathcal C_i^*$ it is at most $6\beta a_\beta\sum_i\mathbb E_b |v_i|^2$. In that case condition separately in each summand on all links outside the head star. Each of the six traces entering $x_i\cdot B_i$ has conditional expectation bounded above by $a_\beta$ by §7.1 of the star calculation. The stars need not be disjoint. This use of the star bound keeps the two full Wilson rings and all joining faces.

Choose $v_i$ equal to the corresponding conditional expectation of $\nabla_i W_j$. Thus $\mathbb E_b D_v W_j=\sum_i\mathbb E_b |v_i|^2$. The variance conditional on the two neighboring states, in expectation, dominates that conditional on $\mathcal C_I$. Divide, use (4), and average over the four colors. This proves both bounds in (5). For the first one the conditional expectation uses only ordinary heat baths at the selected links of the four slices. The two slab predictions entering $\Delta_i$ still require actual slab integrals.

For example, (1) and (5) only require an average over interior $j$ of
$$
 \min_b\frac{\max(J_{j,b},J^*_{j,b}/a_\beta)}{\mathbb E_b W_j^2}
                   \ \ge\ \frac{192a-o(1)}{\beta D}
$$
in the sense of (2) for rate $a$. The relative scale is essential. Showing that the two slab forces are close in an absolute norm would go in the wrong direction for this argument.

## 4. Sharpness on a positive transfer

Use a two-state chain $x=\pm1$ with $K_1(x,y)=(1+\lambda xy)/2$ against counting measure, $\lambda=e^{-\mu/D}$, $\mu>0$ fixed. Write $B=e^{-2\mu}$, $q=e^{-\mu P}$. Then
$$
 R=\frac{q(1-B)^2}{(1+q)(1+qB^2)}.
$$
In particular $-\log R$ divided by $P$ tends to $\mu$. The bound (1) recovers precisely this rate from conditional variances.

Indeed, put $z_i=x_i y_i$ for the product of the two spins read on replica $i$. Antisymmetry and the binary range imply $W_j=c_j(z_1-z_2)$ for a nonzero constant $c_j$, since the two kernels depend only on the products. Put $m_i=\mathbb E_b z_i$. Independently sampling the two rings gives $\mathbb E_b W_j^2=2c_j^2(1-m_1m_2)$. Write $u=e^{-\mu\ell_j/D}$ and $v=e^{-\mu(L-\ell_j)/D}$. For a ring of length $s$ and a forward arc of length $a$, its spin product has mean $(\lambda^a+\lambda^{s-a})/(1+\lambda^s)$. Exactly one replica gets $h$ extra ticks in each of the two arcs, hence
$$
 0\le m_1m_2\le B(u^2+v^2)+2q .
$$
Since $\ell_j\le L/2$, the bound is at most $B+3q$, uniformly bounded away from one at large $P$. Also $\sum_{j=1}^{N-1}(u^2+v^2)=O_\mu(D)$ by geometric summation. The average of $(1-m_1m_2)^{-1}$ is therefore $1+O_\mu(1/P)$.

Given the two neighboring states, the four middle spins are conditionally independent. One has conditional variance 1 if its two neighbors disagree, and $[(1-\lambda^2)/(1+\lambda^2)]^2$ otherwise. On a ring of length $s$ the probability of disagreement is
$$
   \frac{(1-\lambda^2)(1-\lambda^{s-2})}{2(1+\lambda^s)}
     =\frac{\mu}{D}(1+O_\mu(q))+O_\mu(D^{-2}).
$$
The probability of this event at both sites of the same replica is $O_\mu(D^{-2})$. The individual signs on the two disjoint bond pairs are independent with mean $\lambda$ before conditioning their full ring product to one, an event of probability at least $1/2$. For two conditionally independent signs of conditional variances $w,w'$, the product has variance $w+w'-ww'$. Thus, uniformly over both experiments and all interior indices,
$$
 d_j^b=\frac{(2\mu/D)(1+O_\mu(q))+O_\mu(D^{-2})}{1-m_1m_2}.
$$
Taking the minimum preserves the leading lower estimate and the averaged upper estimate. It follows that $2P^{-1}\sum_j d_j\to\mu$ in the ordered limits, and the same holds with $\operatorname{arctanh}d_j$. This verifies sharpness of (1) for the stated class of transfers. It makes no assertion about the strength of the subsequent Ward bound (5) for the Wilson measure.

## 5. An upper constraint from physical nontriviality

Suppose now that the final-record hypotheses of [the cylinder floor](external/yang_mills/ThreeReadings/WilsonCylinderFloor.lean) hold and there is a nonzero support point of invariant mass $M$. The floor gives $R>e^{-EP}$ on the ordered tails for each $E>M$. By (1) and (3a) this forces
$$
 \limsup_P\limsup_D\frac{D}{N-1}\sum_{j=1}^{N-1}d_j\le 2M,\qquad
 \limsup_P\limsup_D\frac{D}{N-1}\sum_{j=1}^{N-1}d_j^{=}\le 4M.
$$
Indeed the sums are at most $(EP+\log 2)/2$ and $EP+\log 2+32/7$ respectively. These statements concern the actual retained indices. In particular, even a positive finite mass excludes an average redraw loss uniformly larger in order than $D^{-1}$. For example, along a logarithmic bare coupling trajectory an inverse polynomial in the coupling alone would be too large. For the force test the second bound and (5) imply
$$
 \limsup_P\limsup_D\frac{\beta D}{N-1}\sum_{j=1}^{N-1}
 \frac{\max(J_{j,=},J^*_{j,=}/a_\beta)}{\mathbb E_{=} W_j^2}
 \le 384M .
$$
A uniform lower estimate at the matching scale is the outstanding direction.

## 6. Scope

The calculation changes the missing estimate to a one-step response of a particular bounded function on two replicas. The retained fraction is normalized by its own size, so a signal already exponentially small can contribute at the same relative rate. No positivity argument supplies a uniform lower bound for that rate. For instance the same two-state calculation with $\mu=1/P$ has $R$ of order $P^{-2}$. A fixed positive lower bound on the left side of (2) is then impossible by (1). This control concerns a different model. Equation (5) isolates how the two conditioned slab predictions respond to the neighboring Wilson links in four dimensions. Establishing the requisite lower bound for those predictions or for the actual redraw variance is still necessary on this route.
