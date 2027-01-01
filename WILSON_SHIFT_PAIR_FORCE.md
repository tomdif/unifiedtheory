# Projecting a Wilson force across an interacting pair of links

31 December 2026 · Proof for review · [Continuous shift identity](WILSON_SHIFT_FLOW.md#5-exact-dissipation-on-a-continuous-cut) · [Earlier spectral test](WILSON_SHIFT_SPECTRAL.md) · [Checks](scripts/check_wilson_shift_pair_force.py) · [Record](data/wilson_shift_pair_force.json)

## 1. One simultaneous cut and every spatial link

Use the ordinary isotropic periodic $SU(2)$ Wilson law on the cube with $L=PD=2n\ge8$ ticks per side and coefficient $\beta>0$ multiplying the plaquette half-trace. There are $M=3L^3$ spatial links per slice. Take $D\to\infty$ at each retained $P$, then $P\to\infty$, with $\beta\to\infty$ in the inner limit. Use the gauge-projected transfer $Q$, spatial half-period shift $H$, shift quotient $\chi$ and $\mathcal I=-\log(1-\chi)$ of [the shift flow](WILSON_SHIFT_FLOW.md#1-result-and-missing-estimate). All physical mass conclusions require the [all-sector one-shift passage](WILSON_ONE_SHIFT.md#1-result-and-quantifiers), or the separate radial passage for §7. The finite inequalities do not require a short-trace estimate.

Keep the anchor $Y=X_0$ fixed. At $1\le i<n$ use the **simultaneous** Gaussian cut at $0<s<1$, with the upper slice in the lower temporal frame,
$$
 x=X_i,\qquad y=X_{i+1}^g,\qquad
 z=(1-s)x+sy+\sqrt{s(1-s)/\beta}\,N .
$$
All $4M$ entries of $N$ are independent standard Gaussians independent of the field. The two incoming weights $A_s,B_s$ are the convolutions of $Q^i(Y,x)v(x)$ and $Q^i(HY,x)v(x)$ in $x$ with variance $s/\beta$, where $v$ is the exponential of the spatial half action. Put
$$
 R=B_s/A_s,\qquad U=U_{i,s}=(1-R)_+,\qquad m=m_{i,s}=\mathbb E_0 U^2,
 \qquad d\omega=\frac{ds}{P(1-s)^2 m}.
$$
Here $\mathbb E_0$ includes the Gaussian insertion when present. The [exact dissipation (13)–(14)](WILSON_SHIFT_FLOW.md#5-exact-dissipation-on-a-continuous-cut) gives $m\ge e^{-\mathcal I}$ and
$$
 \frac{\mathcal I}{P}\ \ge\
       \frac1{\beta P}\sum_{i=1}^{n-1}\int_0^1
                          \frac{\mathbb E_0|\nabla_z U|^2}{m}\,ds .
$$
The omitted first step has nonnegative cost. For each old link $x_e$ write $D_e$ for its three unit right rotations, $\mathcal B_e$ for all other raw links **and** $N$, $S_e$ for its sum of six oriented staples, $d_e=\operatorname{Var}_0(U\mid\mathcal B_e)$. The upper field and $N$ stay fixed during a redraw, so the same $U_{i,s}$ can be used for all $M$ conditional variances. Define
$$
 \begin{aligned}
 \mathcal D &=\sum_{i,e}\int_0^1 \frac{\mathbb E_0 |D_e U|^2}{\beta}\,d\omega,\\
 \mathcal V &=\sum_{i,e}\int_0^1 \mathbb E_0
                   \left[\frac{\lambda(\beta|S_e|)}{\beta}d_e\right]d\omega,
 &\lambda(t)&=\max(t+1/2,3-t),\\
 \mathcal P &=\sum_{i,e}\int_0^1
          \frac{\mathbb E_0|\mathbb E_0[D_e U\mid\mathcal B_e]|^2}
               {6\beta}\,d\omega .
 \end{aligned}
$$
Then
$$
                  \boxed{\displaystyle
                  \mathcal I/P\ \ge\ \mathcal D\ \ge\
                         \max(\mathcal V,6\mathcal P).}              \tag{1}
$$
In fact $\sum_e|D_e U|^2\le(1-s)^2|\nabla_z U|^2$ by tangent projection. Conditional Jensen gives the bound for $6\mathcal P$. Section 2 proves the one-link inequality used for $\mathcal V$. The apparent singularity of $d\omega$ at one is thus harmless. The projected force itself can use just the two conditional means of the incoming coordinate in the convolution. In the notation of the shift flow,
$$
        D_e U=\frac{\beta(1-s)}s\,\mathbf1_{\{R<1\}}R\,
                    (D_e x_e)^\top (b_+-b_-)_{e}.
$$
The three columns of $D_e x_e$ are the right-rotation tangents. The gradient formula holds almost everywhere. On the level set of a smooth ratio its gradient is zero almost everywhere there. At fixed $s$ the clipped score is Lipschitz.

For a probability test choose $i,e$ uniformly, $s$ uniformly on $(0,1)$, and at those indices use density $U^2/m$ on the **joint** ordinary field and Gaussian draw. Then redraw $x_e^*$ by the original Wilson conditional law given $\mathcal B_e$, and recompute the score $U^*$ with this same $N$. Let
$$
                T=\frac{\sqrt{DM}}{1-s}\,(1-U^*/U)_+ .
$$
Let $\Pr_*$ denote this experiment. Suppose $\Pr_*(T\ge a)\ge p$ for fixed $a,p>0$ on arbitrarily large retained $P$ and then arbitrarily late retained $D$. Then
$$
               \boxed{\displaystyle m_{\rm phys}\ \ge\ 3 a^2 p .}   \tag{2}
$$
If $\mathcal I/P$ remains bounded on those indices, the same assumption forces $\mathcal P$ to have a strictly positive cofinal lower bound there. Sections 3–5 prove this using the actual interacting conditional law. This does **not** show the assumption. A rare second moment need not lead to the probability test or to the same projected force.

Section 6 obtains a separate test using only the ordinary gradient of a single function on the field. This removes the resolvent in the earlier spectral test by changing the reading to an average of smoothed cuts.

## 2. A one-link Poincaré bound uniform in the staples

On $S^3$ with density proportional to $e^{t\cos\theta}$, $t\ge0$, the smallest nonzero eigenvalue of the negative diffusion generator is at least $\lambda(t)$ of §1. Here $\theta$ is the angle from the pole. As $t\to\infty$ the eigenvalue is $t+1/2+O(1/t)$. Since $x_e\mid\mathcal B_e$ has precisely this law at $t=\beta|S_e|$ after rotation, the lower bound proves (1).

For a proof use the angular harmonics on $S^2$. Let $B=2\cot\theta-t\sin\theta$ and $L=\partial_\theta^2+B\partial_\theta$. In angular degree $l$ the positive radial operator is $-L+l(l+1)/\sin^2\theta$ with measure $\sin^2\theta\,e^{t\cos\theta}d\theta$. For $l\ge1$ the degree-one form is smallest. Write $H_1=-L+2/\sin^2\theta$. For two positive functions on the open interval one has
$$
 \frac{H_1\sin\theta}{\sin\theta}=3+t\cos\theta,\qquad
 \frac{H_1\tan(\theta/2)}{\tan(\theta/2)}
                       =t+\frac{1}{1+\cos\theta}.
$$
Indeed the logarithmic derivative of $\tan(\theta/2)$ is $1/\sin\theta$. For such a function $h$, the quadratic form on a compactly supported $f$ is the integral of $(H_1 h/h) f^2+h^2|(f/h)'|^2$ with the same measure. This yields both lower bounds. Smooth angular amplitudes vanish at the poles and admit compactly supported approximations in this form by cutting off intervals of length tending to zero.

For the degree-zero sector, differentiate a nonconstant smooth radial eigenfunction. Its derivative solves the eigenvalue equation for $H_1+t\cos\theta$ and vanishes at the poles. Conjugation by $\sin\theta\,e^{t\cos\theta/2}$ turns $H_1$ into the ordinary Schrödinger operator with potential
$$
      -1+2/\sin^2\theta+(t^2/4)\sin^2\theta-(3t/2)\cos\theta .
$$
Adding $t\cos\theta$ changes only the coefficient $-3t/2$ to $-t/2$. The bottom of the form as a function of that coefficient is even by reflection and concave by taking the infimum of affine functions. Thus the change can only increase the bottom. This proves the claimed bound, since the derivative belongs to the form domain by its pole behavior. The spectral decomposition used here is on a compact sphere with smooth positive density.

For sharpness at large $t$ use a Cartesian coordinate transverse to the pole. Its variance is $\mathbb E\cos\theta/t$ by integrating a rotation derivative, and its squared gradient is one minus its square. Its Rayleigh quotient is therefore $t/\mathbb E\cos\theta-1$. The density in $u=t(1-\cos\theta)$ is proportional to $e^{-u}\sqrt{u(2-u/t)}$ on $[0,2t]$. Expansion of the square root on $[0,t]$ with exponentially small remaining tail gives $\mathbb Eu=3/2+O(1/t)$, which gives the upper bound.

## 3. What survives projection on a single interacting Wilson pair

Fix $i,e,s$. Hold all coordinates except $x_e$ and **one of the inward temporal links in its inward face** fixed. Include $N$ in the fixed information $\mathcal C$. Write $x$ for $x_e$ just in this section and use the oriented inward staple $v$ as the coordinate of the freed temporal link. This is a Haar-preserving change since it is multiplication by fixed quaternions, possibly with inversion. The two varied links share exactly one face. The conditional law is exactly
$$
       p(x,v)\ \propto\ \exp\{\beta(a\cdot x+x\cdot v+b\cdot v)\},
                 \qquad |a|,|b|\le5,                               \tag{3}
$$
where $a,b$ are determined by $\mathcal C$. Each other incident face contributes a linear coordinate of the corresponding quaternion. The anchor, the spatial links at the next time and the *outward* time links stay fixed. Consequently $U=f(x)$ does not depend on $v$ after this conditioning, including when $i=1$. This is also true for the mixed-cut scores of [the original projected force](WILSON_SHIFT_FLOW.md#a-projected-force-on-one-old-link) whenever $x$ is the old link next to move.

For a real function $f$ of $x$ write
$$
 d(f)=\mathbb E\operatorname{Var}(f\mid v),\quad
 j(f)=\frac1{6\beta}\mathbb E|\mathbb E[D_x f\mid v]|^2,\quad
 g(f)=\frac1\beta\mathbb E|D_x f|^2
$$
under (3). One has $j(f)\le d(f)$ by the link-score covariance inequality of [the slice calculation](WILSON_SHIFT_RELAXATION.md#6-a-test-made-of-individual-wilson-scores). In detail $D_x\log p$ has conditional mean zero and covariance $\beta\mathbb E[x\cdot(a+v)\mid v] I_3\preceq6\beta I_3$ by integrating second derivatives. Pair it with $f$ by parts and apply Cauchy–Schwarz in the direction of the conditional mean derivative.

### No exact cancellation at a fixed cutoff

If $j(f)=0$ then $f$ is constant for every fixed $\beta>0$, initially for Lipschitz $f$ or $H^1$ functions. Indeed convolution of each component of $e^{\beta a\cdot x}D_x f$ against $e^{\beta x\cdot v}$ vanishes at almost every $v$. The latter operator is injective. Its quadratic form is the positive weighted sum over degrees of the squared norms of tensor moments by the exponential series. Polynomials are dense on $S^3$. Hence $D_x f=0$ almost everywhere.

For a simultaneous cut, $\sum_e\mathbb E_0|\mathbb E_0[D_e U\mid\mathcal B_e]|^2>0$ at every $i,0<s<1$. Otherwise the preceding fact gives zero raw derivatives at all old links. The law of $(Y,x,y,z)$ has positive density against the corresponding Haar and Euclidean measures, so for almost every $(Y,z)$ the vector $\nabla_{z_e}U$ has zero tangent projection for almost every choice of $x_e$. It must vanish. Thus $U$ is constant in $z$ at almost every anchor. The two incoming convolutions have equal mass in $z$ by simultaneous spatial translation of both arguments and invariance of the spatial action. Constancy of $(1-B_s/A_s)_+$ therefore implies equality of the convolutions. The Euclidean Gaussian convolution is injective on compactly supported finite measures by Fourier transformation, which would give equality of $Q^i(Y,x)$ and $Q^i(HY,x)$ almost everywhere. This contradicts injectivity on invariant functions and a plaquette difference odd under $H$, as in [the midpoint argument](WILSON_SHIFT_FLOW.md#2-moving-the-cut-on-the-actual-periodic-cube). Strict positivity alone has no uniform content in the refining limit.

### The projected fraction by polynomial degree

Let $G$ be the $\mathcal C$-measurable condition
$$
       \min_{n_0\in S^3}\{|a-5n_0|+|b-5n_0|\}\le\beta^{-1/4}.       \tag{4}
$$
For these environments the following asymptotics hold uniformly over $f$. Center $f$ by subtracting its marginal mean under (3). Make the tangent-coordinate and density changes below, giving a function $\tilde f$ on the Gaussian measure of covariance $\sigma^2 I_3$, $\sigma^2=6/35$. Write $P_l$ for Gaussian Hermite degree $l$ in the three coordinates. With $r=1/6$ put
$$
 d_l=(1-r^{2l})\|P_l\tilde f\|^2,\qquad l\ge1.
$$
Then
$$
 \boxed{\displaystyle
      d(f)=\sum_{l\ge1}d_l+o(d(f)),\qquad
      j(f)=\sum_{l\ge1}\frac{35l}{36^l-1}\,d_l+o(d(f)).}           \tag{5}
$$
The errors are uniform as $\beta\to\infty$ on $G$, including for functions selected from the exterior. Degree one transmits fraction one in the limit and degree two transmits $2/37$. There is no uniform positive fraction over **all** degrees.

Here is the operator argument. Choose a maximizer $(\bar x,\bar v)$ of the exponent in (3) before multiplication by $\beta$. On $G$ both coordinates approach $n_0$ uniformly as $\beta\to\infty$, by compactness and uniqueness for $a=b=5n_0$. Write $a+\bar v=h\bar x$, $b+\bar x=k\bar v$. Then $h,k\to6$. The exact exponent loss including $\beta$ at an arbitrary pair is
$$
        \tfrac h2|X|^2+\tfrac k2|V|^2-X\cdot V,\qquad
        X=\sqrt\beta(x-\bar x),\quad V=\sqrt\beta(v-\bar v).
                                                                    \tag{6}
$$
In particular the maximum is unique for large $\beta$. Use coordinates $x=\bar x\exp(\xi/\sqrt\beta)$ and $v=\bar v\exp(\zeta/\sqrt\beta)$ on the two open balls of radius $\pi\sqrt\beta$ in imaginary quaternions. Write $p_\beta,p_{\beta,x},p_{\beta,v}$ for the joint and marginal Lebesgue densities in these coordinates, extended by zero. With $\gamma$ the Gaussian density of covariance $\sigma^2 I_3$, define $\tilde f=f(x(\xi))\sqrt{p_{\beta,x}/\gamma}$ on the ball and zero outside.

The joint density converges to that of the centered Gaussian pair with precision
$\left(\begin{smallmatrix}6&-1\\-1&6\end{smallmatrix}\right)\otimes I_3$.
For the stronger convergence needed here set $K_\beta=p_\beta/\sqrt{p_{\beta,x}p_{\beta,v}}$, with zero off the product of balls. The two kernels
$$
          K_\beta,\qquad
     K_\beta\,\sqrt\beta (D_x x)^\top(a+v)
$$
converge in Hilbert–Schmidt norm on Lebesgue spaces to the corresponding Gaussian normalized kernel and its product with $-6\xi+\zeta$. Indeed the normalized Haar Jacobian after removal of fixed factors is $J(\xi)=\operatorname{sinc}^2(|\xi|/\sqrt\beta)$, at most one. One has $2|\xi|/\pi\le|X|\le|\xi|$ and likewise for $\zeta,V$. Equation (6) gives integrable Gaussian domination and convergence of the joint density and its normalization. The product $X\cdot V$ tends to $\xi\cdot\zeta$ at fixed arguments since the two right-rotation frames approach each other. Integrating over $|\zeta|\le1$ gives the marginal lower bound
$$
         p_{\beta,x}(\xi)\ge c J(\xi)\exp(-h|X|^2/2-|X|)
$$
inside its ball, and similarly in the other variable. Thus $K_\beta^2$ is dominated by a constant times
$$
        \exp(-h|X|^2/2-k|V|^2/2+2X\cdot V+|X|+|V|),
$$
which has a uniform Gaussian majorant since $h,k\ge5$ eventually. The score factor equals $(D_x x)^\top(-hX+V)$ by tangency and obeys the requisite linear bound. Dominated convergence along arbitrary good sequences proves the uniform claims.

On the Lebesgue vector $f\sqrt{p_{\beta,x}}$, the first operator represents conditional expectation times $\sqrt{p_{\beta,v}}$, the second the negative conditional derivative times $\sqrt{p_{\beta,v}/\beta}$ by integration by parts. The Gaussian limit carries normalized Hermite degree $l$ to $r^l$ times the same polynomial of the other standardized variable. This follows by conditioning its exponential generating function. In the derivative operator the squared multiplier summed over components is $l r^{2l-2}/\sigma^2$, by differentiation before conditioning. The identities extend from polynomials by boundedness of the two integral operators. The constant coefficient of $\tilde f$ is $o(\|f\|_2)$ by centering and convergence of the square roots of the marginal densities. Therefore $d(f)\ge(1-r^2-o(1))\|f\|_2^2$, and the operator errors in both squared norms are $o(d(f))$. Dividing the derivative multiplier by $6(1-r^{2l})$ proves (5).

## 4. Localized control and a limitation

Let $x^*$ be an independent conditional redraw at fixed $v$. On $G$ write $\mathcal H_R$ for the event
$$
                |\xi|,\,|\xi^*|,\,|\zeta|\le R ,
$$
using the same joint mode in both draws. Here $R$ denotes a radius, separate from the likelihood ratio in §1. For every fixed $R$ and $\varepsilon>0$ there exist $C_{R,\varepsilon}$ and a finite threshold such that uniformly on $G$ above that threshold,
$$
 \boxed{\displaystyle
     \tfrac12\mathbb E[(f(x)-f(x^*))^2\mathbf1_{\mathcal H_R}]
        \le C_{R,\varepsilon}\,j(f)+\varepsilon g(f).}              \tag{7}
$$
The constants are independent of the lattice size.

If this fails choose a sequence of good pairs with $\beta\to\infty$, center the functions and normalize $g(f)=1$, with the left side above $\varepsilon$ and arbitrarily large multiples of $j(f)$ below the left side. Since $|a+v|\ge3$ for every $v$ on $G$ for large $\beta$, §2 gives $d(f)\le g(f)/3$. Thus $j(f)\to0$ and (5) bounds the marginal squared norms. Formula (5) forces every fixed Hermite coefficient of $\tilde f$ to vanish, including the constant by centering. The functions converge weakly to zero in Gaussian $L^2$. On each fixed tangent ball the original functions $f(x(\xi))$ have bounded $H^1$ norm. Indeed their marginal densities are bounded below on that ball, and the derivative of $x(\xi)$ has norm at most $1/\sqrt\beta$. Local compactness in $L^2$ gives strong convergence to zero on the smaller ball of radius $R$, since the marginal densities converge locally uniformly to $\gamma$ by (6) and domination. The left side of (7) is at most $2\mathbb E[f(x)^2\mathbf1_{\{|\xi|\le R\}}]$ by exchangeability. This is the desired contradiction.

The restriction in (7) is material even for a pair of Wilson links with the other links at identity. Then $a=b=5n_0$, $n_0=1$, $\bar x=\bar v=1$. Take a fixed nonnegative smooth bump supported inside the unit ball in tangent coordinates about $-1$, nonzero on a smaller ball. Use this function at scale $1/\sqrt\beta$ on $x$ and zero outside. Its uncentered squared norm is comparable to the probability of the cap, tending to zero. In fact on that cap the marginal density is proportional to
$$
             e^{5\beta n_0\cdot x}
                \int e^{\beta (5n_0+x)\cdot v}\,dv .
$$
Both $n_0\cdot x$ and $|5n_0+x|$ vary by $O(1/\beta)$, so this density varies by only a bounded factor. The cap probability tends to zero by (6). After centering and normalization to unit marginal norm the functions have bounded $g(f)$ and escape to infinity in tangent coordinates about $1$. They converge weakly to zero under the density change in §3. The operator convergence, or (5) and the exponentially decreasing multipliers, gives $d(f)\to1$ and $j(f)\to0$. This rules out removing the restriction for arbitrary readings by a bounded gradient budget alone. It does not exhibit this behavior for the actual shift likelihood.

## 5. Passing to the tilted experiment

Set $\mathcal H_R$ false off $G$. For each fixed $i$, the following ordinary count is uniform over all old spatial links in the slice. Except on a set of probability at most $C e^{-cM}$ one has
$$
 \frac{\#\{e:G\text{ fails or }|\xi|>R\text{ or }|\zeta|>R\}}M
                          \le C(\beta^{-1/2}+R^{-2}) .             \tag{8}
$$
Use one deterministic choice of the inward time link for each $e$. Write $L_e$ for the sum of $\beta(1-\Re U_f)$ over the eleven faces touching one or both members of the pair. Repeated use of a face costs bounded multiplicity by locality, and the union has at most $11M$ faces. The [simultaneous face Laplace bound](WILSON_FACE_LAPLACE_ORDER.md#1-bound) at coefficient $1/4$ and Markov give $\sum_e L_e\le CM$ except with the stated probability. Both $a$ and $b$ are sums of five unit staples. The chord identity on each face, including $|x-v|^2=2(1-\Re U_{\rm shared})$, gives
$$
              |a-5x|+|b-5x|\le C\sqrt{L_e/\beta}.
$$
Thus failure of $G$ costs at least $c\sqrt\beta$ in $L_e$. On $G$ the exact loss (6) is at most $L_e$, since all eleven normalized traces are at most one at the maximizer. It bounds $c(|\xi|^2+|\zeta|^2)$ from below. This proves (8).

Under the tilt of §1 the link index remains uniform conditional on $i,s$ and the original joint draw. This uses the same simultaneous score for every link. Thus the exception in (8) costs at most $C e^{-cM+\mathcal I}$ and one may average the deterministic bound. To include $x^*$, note that its conditional pole is $(a+v)/|a+v|$, a distance at most $C|v-\bar v|$ from $\bar x$ on $G$. The redraw has mean squared chord from this pole at most $C/\beta$ by the one-link integral in §2. Therefore
$$
       \Pr_*(\mathcal H_R^c)
        \le C\big(\beta^{-1/2}+R^{-2}+e^{-cM+\mathcal I}\big) .     \tag{9}
$$
For example first require $|\zeta|\le c'R$ with a small fixed $c'$ in (8), then use the chord-to-angle estimate and Markov for the redraw displacement.

For fixed $R$ on $\mathcal H_R$ one has $|a+v|=6-o(1)$ uniformly. The event is symmetric in $x,x^*$. Ordinary exchangeability and the definition of the tilt give the identity
$$
 \left(\tfrac12-\tfrac1{PD}\right)
           \mathbb E_*[T^2\mathbf1_{\mathcal H_R}]
 = \sum_{i,e}\int_0^1
       \tfrac12\mathbb E_0[(U-U^*)^2\mathbf1_{\mathcal H_R}]\,d\omega .
                                                                    \tag{10}
$$
Here the right side uses the ordinary redraw. The same formula holds with the extra multiplier $\lambda(\beta|S_e|)/\beta$ on both sides, since it is fixed by the redraw. With that multiplier the right side is at most $\mathcal V$. Without it the right side is at most $C_{R,\varepsilon}\mathcal P+\varepsilon\mathcal D$ by (7).

To prove (2), it suffices to consider $\mathcal I/P$ bounded on the successful indices. Indeed an unbounded ordered upper limit already supplies every finite mass by the one-shift implication. Equivalently under any proposed finite selected mass there is an eventual bound by its necessary shift profile. Then (9) costs at most $C/R^2$ in the ordered upper limit. On $\{T\ge a\}\cap\mathcal H_R$ the weighted left side of (10) gives a lower bound tending from below to $3 a^2(p-C/R^2)$ on the successful indices. Use (1), let $R$ grow and apply the one-shift theorem. For the projected force choose first $R$ large with $p-C/R^2>p/2$, then $\varepsilon$ small compared with $a^2p$ divided by the bound for $\mathcal I/P$. Equations (7) and (10) force a positive cofinal lower bound for $\mathcal P$.

This transfer to $\mathcal P$ concerns a fixed positive probability of a drop. Estimate (9) alone does not control the contribution of $\mathcal H_R^c$ to $\mathbb E_*T^2$. Nor does a count such as (8) justify discarding rare links if the score used to tilt the field varies with the sampled link.

## 6. A single ordinary Rayleigh quotient

Put $T_0=n-1$ and stack the normalized readings on the ordinary field alone,
$$
 B=\sum_{i=1}^{n-1}\int_0^1
                 \mathbb E_N[U_{i,s}/\sqrt{m_{i,s}}]\,ds.
$$
For a time link $l$ at an intervening step set
$$
      w_l=\frac{\sqrt\beta}{1+\beta\sum_{p\ni l}(1-\Re U_p)}.
$$
Define $\mathcal E(B)$ to be the ordinary expected squared gradients over **all spatial links except the anchor**, plus the temporal-link terms multiplied by $w_l$. Include all temporal links, since those not in the observations have zero derivative. The reciprocal weights have means $O(1/\sqrt\beta)$ by the ordinary face bound. Then
$$
 \boxed{\displaystyle
    \|B\|_2^2\ \ge\ \frac{T_0^2}{1+\mathcal I/4}-T_0,\qquad
    \mathcal E(B)/\beta\ \le\ (1+1/(4\sqrt\beta))\mathcal I .}       \tag{11}
$$
Consequently
$$
       \boxed{\displaystyle m_{\rm phys}\ \ge\
         \limsup_P\limsup_D\frac{D\sqrt{\mathcal E(B)}}{\sqrt\beta\,\|B\|_2}.}
                                                                    \tag{12}
$$
The denominator is uncentered and the test is on this particular averaged reading. In comparison with [the alternating spectral test](WILSON_SHIFT_SPECTRAL.md#1-a-test-on-the-ordinary-cube), this uses the direct first gradient, including its high-frequency part. No Hessian or spectral projection of the reading is required.

### The two-cut lower bound

For moving cuts $a=(i,s)$ and $b=(j,t)$ with $i<j$, use independent Gaussian bridges conditional on the ordinary field. They are in different ticks. The kernel with both insertions composes across the intermediate region. At fixed later cut and anchor, the conditional mean of the earlier likelihood ratio is the later likelihood ratio. Indeed multiplying the earlier incoming ordinary weight by its ratio replaces just that weight by the shifted one, which composes up to the later cut. The gauge changes are legitimate here because the input and output of each completed step are gauge invariant. Equivalently one can use two Gaussian factorizations on the original positive product, keeping all time links integrated. Convexity and nonnegativity of the positive part give
$$
        \mathbb E_0 U_a U_b\ge m_b,\qquad
        \mathbb E_0 \frac{U_a U_b}{\sqrt{m_a m_b}}
               \ge e^{-|h_a-h_b|/2},\qquad h_a=-\log m_a .
$$
In the last bound $h$ is nondecreasing and lies in $[0,\mathcal I]$. These products give exactly the cross terms of $B^2$ after conditional averaging. For the same tick we only use nonnegativity, losing at most $T_0$ in the double integral of the comparison kernel. A measure of mass $T_0$ on $[0,\mathcal I]$ has energy at least $T_0^2/(1+\mathcal I/4)$ for $K(h,h')=e^{-|h-h'|/2}$. Indeed the measure with half a unit atom at each endpoint and density $1/4$ inside has potential exactly one, and $K$ is positive semidefinite by its exponential integral representation. Apply Cauchy–Schwarz. This proves the first part of (11).

### Differentiating the ordinary field

Let $p_e=\mathbb E_N[\nabla_{z_e} U_{i,s}]/\sqrt{m_{i,s}}$ at fixed raw field. For fixed $s$ differentiating the bridge average gives the two endpoint gradients by tangent projection and frame isometries with weights $1-s,s$. A raw spatial link contributes to at most two successive steps. Its weights integrated over both occurrences sum to at most one. Jensen followed by summing the two endpoints of each slot therefore costs at most
$$
       \sum_i\int_0^1\sum_e\mathbb E_0 |p_e|^2\,ds
                             \le\beta\mathcal I .
$$
For a time link $l$ at a vertex, write $\Phi_y$ for the infinitesimal pairing of the $p_e$ with the six incident slots of $y$ under a gauge rotation at this vertex. This uses $h y_e$ at outgoing edges and $-y_e h$ at incoming edges for an imaginary generator $h$. The temporal derivative is $s\Phi_y$. The simultaneous gauge action on $x,y$ leaves the averaged reading unchanged by invariance of the input slab and the Gaussian noise. Thus $(1-s)\Phi_x+s\Phi_y=0$ and the derivative equals $s(1-s)\Phi_{y-x}$. Its squared norm is at most
$$
    2s^2(1-s)^2\left(\sum_{p\ni l}(1-\Re U_p)\right)
                   \left(\sum_{e\ni l}|p_e|^2\right)
$$
where the second sum runs over the six incident slots. Use Cauchy–Schwarz for each unit generator and $|y_e-x_e|^2=2(1-\Re U_p)$. Multiply by $w_l$, use Jensen in $s$, and count each slot at its two ends. The extra cost is at most $1/(4\sqrt\beta)$ times the preceding bound. All derivative calculations may first restrict $s$ to a compact interior subinterval. The tail integrals converge in the gradient form by the finite dissipation bound, and in $L^2$ by normalization, proving (11).

If the selected mass is below a fixed $m_*>0$, the necessary one-shift profile gives $\mathcal I<m_*P$ for sufficiently large retained $P$ and then sufficiently late retained $D$. At fixed such $P$ the subtracted $T_0$ in (11) is negligible. The upper limit of the squared quotient in (12) is at most the upper limit of $4m_*P(1+m_*P/4)/P^2$, namely $m_*^2$. Decrease $m_*$ to prove (12).

### Both ends and no frozen spatial links

There is also a version of (12) using **all** spatial links, with a factor $1/2$ multiplying its right side. Start from a pair at separation $r=1$ if $n$ is odd, $r=2$ otherwise. At stage $j$ use endpoints $-j,r+j$ and advance both outwards by one tick. Use the same parameter $s$ and independent bridges on both steps. For the old pair $x,x'$ the incoming weights are
$$
 v(x)v(x')Q^{r+2j}(x,x'),\qquad v(x)v(x')Q^{r+2j}(Hx,x').
$$
Convolve in both coordinates. On completing the two steps these become the next ratio by composition and commutation with $H$. The terminal separation is $n$, with second moment $1-\chi$, and the initial one is at most one. The same forward and backward heat calculation applies in the doubled Euclidean dimension. In (11) use $T_0=(n-r)/2$ and form $B$ from these two-ended readings instead. The conditional-expectation comparison still holds by integrating both moving arms. No spatial link belongs to both arms, so the identical endpoint gradient count works, now including the original two end slices. Thus (11) holds with this $T_0$, giving the factor $1/2$ since $T_0\sim PD/4$. No centering of this positive reading is supplied by moving both cuts.

## 7. A centered alternative on all links

Use the odd event differences $J$ and paired cuts from [the radial spectral test](WILSON_SHIFT_SPECTRAL.md#4-an-alternative-with-no-kernel-component), with the [bounded-reading and selection hypotheses](WILSON_RADIAL_OBSERVATION.md#5-from-the-decay-of-predictions-to-physical-energy) used there. Start from the two boundaries of the local slab, advance for $T_0=kD$ steps with $P$ sufficiently large, and take $f_{i,s}$ to be the conditional mean of $J$ on the simultaneous two-ended bridge cut. In the incoming convolution the signed density in the numerator uses the insertion of $J$ in the slab, and the denominator uses the unchanged slab. The ratio is bounded by one in absolute value. Write $v_{i,s}=\mathbb E_0 f_{i,s}^2$, and use $v_0,v_{T_0}$ at the initial and terminal pairs.

If $v_{T_0}>0$, set $R'=\log(v_0/v_{T_0})$ and
$$
 B'=\sum_{i=0}^{T_0-1}\int_0^1
                     \mathbb E_N[f_{i,s}/\sqrt{v_{i,s}}]\,ds .
$$
This reading is odd under time reflection, since both arms use the same $s$ and independent isotropic bridges averaged out. It has mean zero even conditionally on all temporal links by [the $SU(2)$ holonomy argument](WILSON_SHIFT_SPECTRAL.md#4-an-alternative-with-no-kernel-component). The heat calculation now uses the ordinary square of a smooth signed ratio, with no clipping. It gives total normalized gradient cost $R'$. Composition between ticks gives exact normalized pair products $e^{-|\log v_{i,s}-\log v_{j,t}|/2}$. Same-tick terms in the squared norm are nonnegative after the two integrations, because each tick gives a squared norm. Therefore
$$
 \|B'\|_2^2\ge T_0^2/(1+R'/4)-T_0,\qquad
 \mathcal E_{\rm all}(B')/\beta\le(1+1/(4\sqrt\beta))R'.
$$
Here $\mathcal E_{\rm all}$ includes all spatial links and the weighted temporal links of (11). It suffices to have
$$
       \limsup_k\liminf_P\liminf_D
            \inf_J\frac{D\sqrt{\mathcal E_{\rm all}(B')}}
                       {\sqrt\beta\,\|B'\|_2}\ \ge m              \tag{13}
$$
for every fixed box size with the same $m>0$ to deduce a selected mass of at least $m$. Use $+\infty$ for $v_{T_0}=0$ or $B'=0$. Indeed for a strict intermediate rate $m_1<m$ and successful $k$, sufficiently late retained indices force $R'\ge 2km_1-2$ whenever $v_{T_0}>0$. Otherwise the displayed bounds imply a quotient below $m_1$ in the inner upper limit along such exceptions, since $\sqrt{R'(R'+4)}\le R'+2$ and $T_0=kD$. The zero-vector exception with bounded $R'$ is impossible by the norm lower bound. Thus $v_{T_0}\le e^{2-2km_1}$. Apply the reflected spectral pairing and odd-event reduction of [the radial argument §§5 and 7](WILSON_RADIAL_OBSERVATION.md#7-testing-only-the-direction-of-time), then let $m_1$ increase to $m$. A lower quotient using just the spatial terms also suffices.

The direct quotient in (13) differs from an inverse-form or uniform spectral lower bound. The tests are the specified smoothed predictions. None of (1), (5), (7), (11) establishes the missing positive rate on the refining cubes.

## 8. Checks and limits

~~~sh
OPENBLAS_NUM_THREADS=1 VECLIB_MAXIMUM_THREADS=1 python3 -B -W error scripts/check_wilson_shift_pair_force.py
~~~

The numerical replay integrates (3) for $a=b=5n_0$, $n_0=1$, using the two polar angles $\theta,\varphi$. The relative direction of the two imaginary parts integrates with factor $\sinh(q)/q$, $q=\beta\sin\theta\sin\varphi$, and its conditional mean cosine is $\coth q-1/q$. The probe functions are $\sqrt\beta\,x_1$ in a transverse coordinate and $\beta(1-x_0)$ in the pole coordinate. The projected fractions $j/d$ at $\beta=1048576$ were $.99999973$ and $.05405402$, compared to the limits $1$ and $2/37$ from (5). These are quadrature diagnostics with a scaled angular truncation at 11 and two orders 72 and 104. The replay also checks the one-link form on finite polynomial trial spaces, the exponential kernel bound, and the complementary gradient weights. These computations test a conditional pair and algebraic estimates. They do not supply a lower bound for the likelihood scores on the sequence of refining lattices.
