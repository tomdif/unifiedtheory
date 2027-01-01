# Optimal total cost for local resampling on bare Wilson cubes

28 December 2026 · Proof for review · [Physical target](WILSON_LINK_INFLUENCE_BUDGET.md) · [Time comparison](WILSON_LINK_RATE_SCALING.md) · [Per-link estimate](WILSON_UNIFORM_MODE_GRADIENT.md)

## 1. Result and size of the obstruction

Use the ordinary homogeneous four-dimensional $SU(2)$ Wilson law with coefficient $\beta$ on the real quaternion part, $B=\sqrt\beta$, $B\le m\le B^{1+1/2000}$ and periods greater than $400m$. Let $l=m+1$ and $F$ be the links touching the $m^4$ interior vertices. As in [the conditional rate theorem](WILSON_CONDITIONAL_RATE_QUANTIZATION.md#1-statement) average over the actual exterior. Use $V$ for the expected variance given that exterior, and $E_i$ for mean one-link conditional variances. Bars denote averages over arbitrary finite probability mixtures of real interior-gauge-invariant tests of absolute value at most one. Write
$$
       \tau_D=(-\Delta_{(0,1)^D,\mathrm{Dir}})^{-1}1,\qquad
           J_D=\int \tau_D .
$$
Taking the earlier conditional Wilson estimates as inputs, the **least** constant $K$ permitting the uniform inequality
$$
           \boxed{\displaystyle \bar V\le K l^6\max_i\bar E_i+o(1)}
                                                                        \tag{1}
$$
is $24J_3$. This holds also with dependence restricted to the free links and their plaquette collar. If $m/B\to\infty$ it holds on all tests without imposing invariance. Equivalently this is the optimal asymptotic total coefficient divided by $l^6$ in a weak one-link variance inequality with arbitrary deterministic nonnegative weights, by [finite minimax](WILSON_LINK_INFLUENCE_BUDGET.md#2-exact-duality-and-the-total-budget).

The difference between the two coefficients matters.
$$
        0.483<24J_3<0.485,\qquad 0.423<32J_4<0.424 .
$$
The [rational checks](scripts/wilson_link_resolvent_checks.py) enclose these sums. In the physical test one needs a coefficient strictly **below** $32J_4$. Thus no choice of weights, even unbounded or highly nonuniform ones, attains that target on these smaller Wilson boxes. The coefficient would have to decrease by over 12 percent relative to the bare result. This is an obstruction to a direct extrapolation. It gives no lower bound on that coefficient at physical side length.

## 2. Controlling the sum with transverse weights

Set $A=(m^2/\beta)\mathcal L$ with $\mathcal L=\sum_i L_i$ the positive conditional diffusion, $L_i=D_i^*D_i$. This $A$ uses the diffusion normalization of the earlier rate theorem. For a link $i$ in direction $j$, put
$$
       t_i=\tau_3(x_{\perp j}/l),\qquad w_i=t_i+\epsilon
$$
where the three transverse coordinates are at the link midpoint and $\epsilon>0$ is fixed. We first prove
$$
                V(h)\le 6m^2\sum_i w_i E_i(h)+o_\epsilon(1).         \tag{2}
$$
The torsion function is continuous and bounded on the closed cube. For instance the sine expansion is absolutely uniformly convergent by bounding the contribution with largest frequency $n$ by $C\log^2(2n)/n^3$. It is positive in the interior by the maximum principle.

Take any sequence of the allowed single tests. Write $P$ for exterior expectation. For $T>0$ fixed set
$$
             v=\int_0^T e^{-tA}(h-Ph)\,dt .
$$
Then $|v|\le2T$, $Av=h-e^{-TA}h$ has absolute value at most two, $\|Av\|^2\le V(h)$, and $\langle v,Av\rangle\le 2T$ by spectral calculus. We need two estimates, proved below,
$$
 \begin{split}
   \frac{m^2}{\beta}\mathbb E\sum_i w_i^{-1}|D_i v|^2
                               &\le V(h)+o_{\epsilon,T}(1),           \tag{3}\\
   \sum_i w_i^{-1}\|L_i v\|^2
         &\le 6\beta\,\mathbb E\sum_i w_i^{-1}|D_i v|^2
                                  +o_{\epsilon,T}(\beta^2/m^2).     \tag{4}
 \end{split}
$$
Pair $Av$ with $h$, replacing $h$ by $Q_i h$ in the $L_i$ term since it has zero mean off $i$. Weighted Cauchy gives
$$
      \langle h,Av\rangle^2\le m^2\sum_i w_i E_i(h)
                                        \big(6V(h)+o_{\epsilon,T}(1)\big).
$$
The left pairing before squaring is at least $V(h)-e^{-cT}-o_T(1)$ for a fixed $c>0$ by [the conditional diffusion decay estimate](WILSON_CONDITIONAL_WILSON_MIXING.md#1-exponential-estimate-with-a-uniform-floor). Along any sequence violating (2) by a fixed margin, $V(h)$ is bounded away from zero and the scaled sum stays bounded. Extract limits, then take $T\to\infty$ to get a contradiction. This proves uniformity in (2). Average over the mixture and use $l^{-4}\sum_i w_i\to4(J_3+\epsilon)$. Let $\epsilon\downarrow0$ after the mesh limit. Since a positive deficit for (1) requires $l^6\max\bar E_i$ bounded, this proves sufficiency at $24J_3$ itself.

## 3. The inverse weight on finite modes

We prove (3). Approximate $v$ in the scaled gradient norm by a finite expansion in conditional Hermite readings. Choose a large fixed $R$ outside the limiting diffusion rate list. Denote the spectral projection of $A$ on $[0,R]$ by $P_R$, let $g(x)=(1-e^{-Tx})/x$ with $g(0)=T$, and use the [conditional Hermite expansion (2)](WILSON_CONDITIONAL_RATE_QUANTIZATION.md#1-statement). With $H_{\alpha,B}$ the realized Hermite polynomials and $r_\alpha$ their limiting rates, set
$$
 v_R=\sum_{0<r_\alpha<R} b_\alpha H_{\alpha,B},\qquad
 b_\alpha=g(r_\alpha)P(H_{\alpha,B}(h-Ph)).
$$
These exterior coefficients are bounded at each fixed $R,T$ by the conditional moment estimates. The same spectral expansion applies to continuous multipliers on $[0,R]$ with the upper cutoff. This follows by step approximations with endpoints off the rate list, using uniform boundedness of the finite set of conditional polynomials in $L^2$. Include a neighborhood of zero with the constant coefficient, which vanishes after centering. Thus
$$
 \begin{aligned}
      \|P_Rv-v_R\|_2&=o(1),\\
      \|A P_R v\|^2&=\sum_\alpha r_\alpha^2\mathbb E b_\alpha^2+o(1),\\
      \langle P_R v,A P_R v\rangle&=\sum_\alpha r_\alpha\mathbb E b_\alpha^2+o(1).
 \end{aligned}
$$
The sums here and in this section use the displayed finite list. The conditional Gram matrices converge on the good exteriors and the other exteriors have vanishing probability.

The energy of $v_R$ has the same last expansion. Indeed use the chain rule, the derivative of normalized Hermites and [the smooth mode gradients](WILSON_CONDITIONAL_SLOW_READINGS.md#2-variances-distributions-and-gradients), with their fixed-order moments. Since $\|A P_Rv\|\le1$, the mixed energy of $P_R v$ and $v_R$ differs from that of $P_R v$ by $o(1)$. Consequently the scaled gradient norm of $v-v_R$ is at most $R^{-1/2}+o(1)$, the first term coming from $\|Av\|\le1$ on the high part.

To compute the weighted norm use the [continuum relative modes](WILSON_CONDITIONAL_MAXWELL_MODES.md#2-a-continuum-normalization) $\Phi_a$ with one-particle rates $r_a$. On each exterior take independent standard normals $G_a$ and form the random one-form
$$
      Y(x)=\sum_\alpha b_\alpha
            \sum_{a:\alpha_a>0}\sqrt{\alpha_a r_a}\,
                       H_{\alpha-\mathbf e_a}(G)\,\Phi_a(x).
$$
Here the notation $\alpha_a$ is an occupation, and the rates add as $r_\alpha=\sum_a\alpha_a r_a$. For $v_R$ the left side of (3) equals, up to $o(1)$,
$$
    \mathbb E\sum_{j=1}^4\int_{(0,1)^4}
                  \frac{|Y_j(x)|^2}{\tau_3(x_{\perp j})+\epsilon}\,dx.
$$
Indeed in representative frames the scaled gradient of each normalized reading is its discrete normalized mode times $\sqrt{r_a}$ up to vanishing error in every fixed moment of the Euclidean list norm. Multiplication by $w^{-1}$ costs at most $1/\epsilon$. Use the conditional Gaussian moment convergence for the finite products, followed by the Riemann sums for the modes. All errors integrate over the exterior since the coefficients are bounded, and the frames preserve each link norm.

For $u$ vanishing on the transverse faces,
$$
         \int \frac{|u|^2}{\tau_3+\epsilon}\le \int |\nabla_\perp u|^2 .
$$
Test $-\Delta\tau_3=1$ against $|u|^2/(\tau_3+\epsilon)$ and complete the square. Apply this on every transverse slice to each component of $Y$, then include the nonnegative derivative along its axis. Orthogonality of the modes in the full Dirichlet form with free axial endpoints gives
$$
      \mathbb E\int|\nabla Y|^2
         =\sum_\alpha \mathbb E b_\alpha^2\sum_a\alpha_a r_a^2
         \le\sum_\alpha \mathbb E b_\alpha^2 r_\alpha^2\le V(h)+o(1).
$$
For each $a$ the remaining Hermite indices after differentiation are distinct, explaining the diagonal sum. In the weighted norm the error for returning to $v$ is at most $\epsilon^{-1/2}(R^{-1/2}+o(1))$. Send $R$ to infinity after taking the mesh upper limit to prove (3).

## 4. Why link weights may change with orientation

For (4) use the **full** Bochner identity first, without any weights. On the unit sphere the Ricci term is 2 per direction. With $S$ the negative log density and all derivatives on free factors,
$$
 \|\mathcal L v\|^2
    =\mathbb E\big[|\operatorname{Hess} v|^2+2|Dv|^2+
                                   \operatorname{Hess}S[Dv,Dv]\big].
$$
The formula is valid for $v$ in the operator domain by smooth approximation on the compact fibers. One may regularize by conditional heat and pass in the graph norm at fixed mesh. The identity bounds the Hessian differences as well, since the action Hessian is bounded at each fixed mesh.

The diagonal action Hessian at link $i$ is $\beta\sum_{p\ni i}\operatorname{Re}P_p$ times the identity. The [signed mixed estimate](WILSON_LINK_RESOLVENT_COMPARISON.md#3-a-signed-face-calculation) therefore gives $\operatorname{Hess}S\ge-6\beta(\eta+\eta^2/2)$ when the maximum incident chord is at most $\eta=B^{-1/2}$, and $\operatorname{Hess}S\ge-24\beta$ everywhere. The gradient integral on the exceptional set is $O_T(B^{-\infty})$. Indeed repeat [the cutoff energy test](WILSON_LINK_RATE_SCALING.md#2-rare-faces-and-bounded-resolvents) with $v,\mathcal L v$ and unit mobility. They are bounded by $2T,2\beta/m^2$, and (3) of that argument controls the ramp support. Since $\|\mathcal L v\|\le\beta/m^2$ and $\mathbb E|Dv|^2\le2T\beta/m^2$, we conclude
$$
               \mathbb E|\operatorname{Hess} v|^2
                                           =o_T(\beta^2/m^2).
$$
Now apply Bochner on just link $i$, multiply the integrated identity by $w_i^{-1}$, and sum. The pure second derivatives are covered by the last bound times $1/\epsilon$. The diagonal potential and Ricci terms are at most $(6\beta+2)|D_i v|^2$. This proves (4) with no derivatives or differences of the weights.

## 5. A witness against every smaller total cost

Let $b$ be a fixed finite product sine polynomial on the transverse unit three-cube, bounded by one. Use one color and in **each** direction $j$ take the transverse list
$$
                     a_i=l^{-2} b(x_{\perp j}/l).
$$
This is a sum of fixed normalized modes with zero axial frequency. It is divergence-free, vanishes tangentially on the boundary, and its curl has sup norm $O_b(l^{-3})$. On the same section and with the same cutoff $\chi$ as the smooth mode readings, take
$$
             Y_B=\chi\, l^{-1}\langle a,X-PX\rangle,\qquad
             h_K=\tanh(Y_B/K)
$$
with the readings set to zero on the exceptional exteriors. For fixed $b$, $Y_B$ is a finite linear combination of normalized readings with bounded convergent coefficients. By their conditional convergence its limiting normal variance is
$$
              \sigma_b^2=4\langle b,(-\Delta_{3,\mathrm{Dir}})^{-1}b\rangle .
$$
The four axial choices give orthogonal modes. In particular $\lim_{K\to\infty}\lim_{B\to\infty}K^2 V(h_K)=\sigma_b^2$.

The [per-link differential estimate](WILSON_UNIFORM_MODE_GRADIENT.md#1-statement) gives, uniformly over links, on the successful region with cutoff identically one,
$$
                K|D_i h_K|\le (1+o_b(1))B/l^3 .
$$
The polynomial derivative bounds on the remaining region and its arbitrary-power small probability preserve the squared bound in mean. On the staple event $r_i\ge6\beta(1-\eta^2/2)$ apply [the single-spin gap](WILSON_LINK_RESOLVENT_COMPARISON.md#2-sharp-tilted-spin-estimate), charging variance at most one on its complement as in the [form comparison](WILSON_LINK_RATE_SCALING.md#3-two-form-bounds-and-continuous-functions). Hence at each fixed $K$,
$$
             \limsup_B K^2 l^6\max_i E_i(h_K)\le 1/6 .
$$
Approximate 1 by such $b$ in $L^2$ using products of Fejér means of the odd periodic extension of the constant on the interval. The positive kernel preserves the sup bound. Then $\sigma_b^2\to4J_3$. Given any proposed cost below $24J_3$, choose $b$, then $K$ large and fixed, to obtain a strictly positive limiting deficit. A uniform $o(1)$ error cannot cover it.

To restrict to the collar, sample the rest of the exterior given the collar with a public uniform seed. Conditional independence gives exactly the average of $V$ and of **each** $E_i$ for the seeded readings. At fixed mesh approximate this expectation vector by a finite mixture to error $o(l^{-6})$ in every component, possible by finite-dimensional convex approximation. No single seed is required to preserve all the influences. This also explains why the maximum in (1) is taken after averaging. For unrestricted readings when $m/B\to\infty$, gauge averaging costs at most $(1+16\beta)|F|\max_i\bar E_i=o(1)$ on positive deficits by the star estimate.

The new argument uses the existing conditional section, mode and spectral estimates on their stated **bare** window. It neither proves those inputs in Lean nor extends them to a fixed physical window.
