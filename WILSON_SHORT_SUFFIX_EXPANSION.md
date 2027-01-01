# The derivative at the tested face on a long transport

29 December 2026 · Proof for review · [Two comparisons](WILSON_LONG_PARTNER_DERIVATIVE.md) · [Final transfer](WILSON_LARGE_FRAME_TRANSFER.md)

## 1. Estimate and a locality rule

In the notation of [the two comparisons](WILSON_LONG_PARTNER_DERIVATIVE.md#1-the-two-comparisons), for a fixed color unit $u$ let $V_{i,u}$ be the corrected local velocity. Put
$$
     D_{V_{i,u}}H_i=\sum_e D_{e,V_{i,u}(e)}H_i .
$$
Here the derivative is linear in the inserted velocities, with the scale $g$ already included. For any deterministic weights $|w_i|\le C s^{-4}$ in the stated box we claim
$$
              \boxed{\displaystyle
  \sum_i w_i(D_{V_{i,u}}H_i)u=O_{p,\ell}(B^{-1/10}s^{-2}).}          \tag{1}
$$
This is the coefficient from differentiating the multiplier in the same factor that used the adjoint.

Take $d_*=\lfloor B^{1/8}\rfloor$. We repeatedly extract a deterministic **linear** expression in the link logs of either one of the two sections, with the following properties before multiplying by $g^2$. At each $i$ its sum of absolute coefficients is bounded, and all its inputs have distance at most $C d_*$ from $i$. For every such expression $A_i$, even with arbitrary bounded deterministic dependence on the shape of the paths, one has
$$
        \left\|\sum_i w_i A_i\right\|_p\le C_p d_*^4 m/s.           \tag{2}
$$
Indeed there are at most $C d_*^4$ bounded-size orientation and offset choices, and for each choice the remaining coefficient is a deterministic test on the shifted box. Apply [the local estimate (2)](WILSON_INNER_FORCE_IN_LARGE_CHART.md#1-scales). For inputs absent in a chart set their coefficients to zero. The sections use the fixed roots selected for the comparisons. No random multiplier is included in the use of (2).

We give estimates for the complement of these linear terms. The common total bound after averaging with the weights will be
$$
 C_p\ell^C\left\{
 g^2\big(d_*^4 m/s+d_*^{-1}+\theta+s^{-1}\big)
            +g^3+g\theta/s^2\right\}.                             \tag{3}
$$
By $s\asymp B^{99/100}$, $\theta=B^{-2/5}$ and $m=B^{1/20}$ this implies (1). The basic tail bound used below is $\sum_{|e-i|>d_*}K_5(i,e)\le C/d_*$; along each segment its analogue is the tail of $K_2$. The latter bound also holds on a shifted line, by separating the $O(d_*)$ positions with longitudinal offset at most $d_*$ and the two further tails.

## 2. The leading velocity in a path

The leading insertion at $e$ is $\beta_{i,R}(e) r_e^{-1}u$. Freeze the working frame first. A hit on an ordinary or normalized midpoint factor of the adjoint path, divided by $g$, has the expansion
$$
                     c\,\operatorname{ad}_u+g\,D_1(a)+O_p(g^2),
$$
where $c$ is its signed coefficient at identity and $D_1(a)$ is deterministic linear in its bounded list of local logs with bounded coefficients. This is Taylor expansion of a smooth local function in $g a$. The preceding factors act by a rotation. The suffix acts on $u$ and differs there from $u$ by $O_p(g(1+|i-e|))$, since the remaining number of steps satisfies the suffix condition. Thus the norm of a hit including the $g$ factor costs $C_p g^2(1+|i-e|)$ by $\operatorname{ad}_u u=0$. For $|i-e|>d_*$ the total cost after multiplication by $\beta$ and line summation is $O_p(g^2/d_*)$.

For a closer hit put $t_e=1+|i-e|$. Replace the prefix rotation by identity after the cancellation just used, at cost $O_p(g^2\theta t_e)$ by the subproduct bounds. Expand the suffix to first order, with deterministic linear coefficient of absolute sum at most $C t_e$ and remainder $O_p(g^2 t_e^2)$, by telescoping and the local Taylor bounds. The surviving term is $g^2$ times a linear expression as in (2), since all transfers in the suffix are within $C d_*$ of $i$ and $\sum_e K_3(i,e)t_e$ on the path is bounded. The additional remainder costs $O_{p,\ell}(g^3)$ after summation, since the sum of $K_3(i,e)t_e^2$ on the path is at most logarithmic.

## 3. Endpoint rotations in either comparison

Let $J$ be the mean-zero inverse gradient for the applicable section. In the working section the generator on the right of $P_i$ is the signed difference of the two parameters at $i,o$, multiplied by $g$. Before this multiplier use
$$
 \zeta_y(e,u)=J(y,e)u+g\sum_k J(y,k) B_{ke}(a_k;u)
                                      +O_p(g^2 K_1(y,e)),\qquad
             |B_{ke}|_{\rm coef}\le C K_3(k,e).                    \tag{4}
$$
This follows from [the large frame estimates (5)](WILSON_LARGE_FRAME_DERIVATIVE.md#3-raw-derivatives-on-the-large-chart) and the local derivative Taylor expansion. Indeed using the absolute $K_3$ bound for the slots, Taylor expansion of the log derivative error $E$ on link $k$ to first order leaves $O_p(g^2 K_3(k,e))$. In the linear coefficient replacing the endpoint slots by $J$ uses the $O_p(g K_2)$ estimate, giving a further error $O_p(g^2 K_2(k,e))$. Apply $J$ and $K_3*K_2\le C K_1$. Formula (4) holds as a linear map on the input color, by the estimates on a basis.

The leading scalar direction in (4) acts on $u$ on the right and hence drops out. For the next term at $y=i$ the summed absolute coefficient at $k$ after weighting by $\beta$ is bounded by
$$
       C K_3(i,k)\sum_e K_3(i,e) K_3(k,e)\le C' K_5(i,k).
$$
Thus its distant contribution costs $C_p g^2/d_*$. In the remainder of that linear term we may replace $P_i$ by identity at cost $C_p g^2\theta$ and apply (2). At $y=o$ the absolute sum instead costs $C K_1(i,o)$ by $K_3*K_2$, which averages to at most $C/s$ against $|w_i|$. The last term of (4) multiplied by $g$ and summed against $\beta$ costs $O_{p,\ell}(g^3)$ by the product sum of $K_1,K_3$. For a path the initial vertex is the root, so no other generator occurs.

For a relative frame there is also a generator on the left for inputs in the second cube, with argument $P_e u$. Its second-order terms are treated exactly by these absolute estimates, replacing both $P_e$ and $P_i$ by identity in the near linear term at cost $C_p g^2\theta$ by Hölder. In the leading bracket we must estimate $[P_e u,P_i u]$ multiplied by $g(J'(i,e)-J'(o,e))$. The root part costs $C_p g\theta K_2(i,o)$, hence $C_p g\theta/s^2$ on average. In the other part write
$$
                [P_e u,P_i u]=[(P_e-P_i)u,P_i u].
$$
The difference is $O_p(g t_e)$ by a path inside the intersection of length $O(t_e)$. Hence the distant sum against $\beta J'$ costs $C_p g^2/d_*$. At closer inputs use the exact identity $P_e=(R'_{\mathcal P})^{-1} P_i R_{\mathcal P}$ on such a path from the base of $i$ to the tail of $e$, with $R_{\mathcal P},R'_{\mathcal P}$ its adjoint products in the two frames. Subtract $P_i$, expand both products to first order and replace the middle and final $P_i$ by identity in the linear terms only. The result for the bracket is $g$ times deterministic linear expressions of coefficient sums $O(t_e)$, with errors $O_p(g\theta t_e+g^2 t_e^2)$. After the $g$ and $\beta J'$ the linear terms qualify for (2), and the errors cost $O_{p,\ell}(g^2\theta+g^3)$ since $K_6 t_e^2=K_4$. This also works when the tested face is on a wall of the smaller section.

## 4. Correcting velocity

Write the remaining input as $g r_e^{-1} w^{i,u}_e$ as in [the localized force](WILSON_INNER_FORCE_IN_LARGE_CHART.md#2-local-versions-of-the-adjoints). For a moving input $h$, the derivative of $H_i$ has leading matrix $g c_{ie}\operatorname{ad}_h$ with deterministic $|c_{ie}|\le C b_i(e)$, and errors in each basis direction bounded in fixed moments by
$$
       C_p\big(g\theta b_i(e)+g^2(K_2(i,e)+K_2(o,e))\big).
$$
Use (1) of the partner proof for $b_i$, expand the hit of a local factor at identity, replace both surrounding rotations by identity and use the first line of the large-frame estimates (5) at the endpoints. The same reasoning works for two frames with the missing inputs omitted. Thus after multiplication by the factor $g$ in the correction and its field bound $C_p K_2(i,e)$, the errors cost $O_{p,\ell}(g^2\theta+g^3)$ by line summation and the $K_2$ square sum.

The leading term now has the two factors of $g$. Its root coefficient paired with $K_2(i,e)$ costs $C K_1(i,o)$ before those factors, again admissible on average. For the other terms, occurrences and $K_3(i,e)$, first discard $|i-e|>d_*$ at cost $C_p/d_*$. At closer $e$ the inputs $a_k$ with $|k-i|>2d_*$ cost $C_p/d_*^2$ per $e$ by the coefficient bound $C K_3(i,k)K_3(k,e)$, enlarging the cutoff by bounded offsets. Summing $b_i(e)$ on that ball costs at most $C d_*$. The remaining linear expression has bounded total coefficient by the $K_2$ product sums with $b_i$ and is within the support convention of (2). These are all the derivatives of the tested multiplier, since the adjoint already contains the differentiation of its own velocity. This gives (3), proving (1).

