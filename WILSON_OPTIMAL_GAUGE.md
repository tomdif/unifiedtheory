# A regular gauge at the optimal adjoint energy

27 December 2026 · Proof for review · [Overlapping frames](WILSON_OVERLAPPING_COLOR_FRAMES.md) · [Local moments](WILSON_TILE_MOMENT_LAW.md) · [Transverse approximation](WILSON_TRANSVERSE_APPROXIMATION.md)

## 1. Statement in one common gauge

Let $h=b^{-1/2}\to0$. On the homogeneous four-dimensional $SU(2)$ Wilson torus use a cube of $m$ sites per side, $m h\to L\in(0,\infty)$, with the shortest of the four periods greater than $100m$. Work in $d=4$ or on one spatial slice with $d=3$. All estimates use the internal links. There is a choice of vertex quaternions $g_x$ so that with $u_e=g_x U_e g_{x'}^{-1}$ and $X_e=h^{-1}\operatorname{Im}u_e$,
$$
 \boxed{\begin{aligned}
             \max_e |1-u_e|&\xrightarrow{\Pr}0,\\
              m^{-d}\sum_e |X_e|^{64}&=O_{\Pr}(1),\\
              m^{-d}\sum_e |X_e|^2
                    &\xrightarrow{\Pr}3(d-1)G_4 .
 \end{aligned}}                                                       \tag{1}
$$
The middle line means tightness. The claims hold jointly. The exponent 64 is convenient and can be increased to any fixed larger finite exponent. We use a larger cube when a calculation needs a buffer of links beyond a given test region. This entails the same size condition on that larger cube. In this note $L$ is fixed. In particular constants are allowed to depend on an upper and positive lower bound for $m h$.

## 2. Higher moments in the joining procedure

For coordinate rectangles of longest side $1\le r\le 12m$, the [higher strip estimate (11) and §9](WILSON_LONG_STRIPS.md#7-higher-moments-of-a-rectangle-at-a-weak-boundary) gives
$$
                       \|1-U_{\rm rect}\|_{64}\le C h r^{5/8}.       \tag{2}
$$
For clarity, take exponent loss $1/16$ there and use the homogeneous case. If the margin $2r\log H$ exceeds the shortest period, tile both axes into intervals of lengths at most $\lfloor m/(2\log H)\rfloor$, where $H=C(1+b)^3$. There are $O(\log^2 H)$ pieces, each costing at most $Ch r^{9/16}$, and in this case $r\ge c m/\log H$ so $\log^2 H\le C r^{1/16}$. Chord distances add under cuts after conjugation. In all applications $12m\le b/16$ eventually. Otherwise, when the period margin holds directly, one application suffices.

Use precisely the [frame recursion (2)](WILSON_OVERLAPPING_COLOR_FRAMES.md#2-recursion) with base radius $s_0$ increasing sufficiently slowly as there. At each fixed base radius the projected patch frames have
$$
 \begin{aligned}
 \limsup_{b\to\infty}h^{-1}\max_x
        \|A_{s_0}(x,y)-P(x,y)\|_{L^{64}({\rm HS})}
                                &\le C\sqrt{s_0\log(2s_0)},\\
 \limsup_{b\to\infty}\max_{e} h^{-1}
          \|D_U A_{s_0}(e;y)\|_{L^{64}({\rm HS})}
                                &\le C .                            \tag{3}
 \end{aligned}
$$
In fact the fixed-patch limits in [the projection argument §2](WILSON_PROJECTED_PATCH_FRAMES.md#2-construction-by-the-open-projection) are Gaussian with convergence of all fixed moments for the leading coordinates. Use the bound for a segment in §3 there for the first line. For the second line use (2) there and the **diagonal** of the one-form Green kernel. In each direction this diagonal is at most
$$
     C\int_0^\infty e^{-ct/l^2}
                     ((1+t)^{-1/2}+l^{-1})^d\,dt\le C,\qquad l=2s_0+1 .
$$
For the Dirichlet factor, use the exponential decay from the first eigenvalue on half the time and bound the remaining diagonal by the infinite line diagonal by killing at the ends. For the free factors use the folded line estimate. The integral is bounded for $d>2$. Each Gaussian variable's 64th norm costs only a fixed multiple of its second norm. All moments here refer to scaled changes of rotations and are controlled by the corresponding logarithm or imaginary-part bounds. Increase the diagonal thresholds for $s_0$ to include both estimates.

In the recursion (2) and the product rule (4) of the overlapping frame argument use $L^{64}$ in place of $L^2$, and (2) above for path exchanges. The path discrepancy at radius $s$ is at most $Chs^{5/8}$ by summing over previous doublings. The first part of the product rule is an average with right orthogonal multipliers, so it preserves a bound on the supremum of the individual edge norms. The change of weights contributes at most $Chs^{-3/8}$ to this bound at a doubling, with summable dyadic costs. At the final radius this proves
$$
       \sup_x\|A_b(x)-P(x,y)\|_{L^{64}({\rm HS})}\le C h m^{5/8},
       \qquad
       \sup_e\|D_U A_b(e)\|_{L^{64}({\rm HS})}\le C h.                \tag{4}
$$
The second-moment energy estimate uses the original proof with the sharper perimeter times logarithm, unchanged by slowing the diagonal choice.

## 3. Passing to genuine rotations

A union bound on (4) gives $\max_x\|A_b(x)-P(x,y)\|\to0$ in probability since $m^d(hm^{5/8})^{64}\to0$. Write $p_x$ for the original quaternion coordinate path from $y$ to $x$, with $P(x,y)=\operatorname{Ad}_{p_x^{-1}}$. The same union bound gives $\max_e|1-p_x U_e p_{x'}^{-1}|\to0$ in probability. Indeed sorting the path and one additional step needs only a bounded number of rectangle exchanges at cost (2).

On the event of uniformly small frame discrepancy let $O_x$ be the orthogonal polar factor of $A_b(x)$, necessarily a rotation. If $M=O S$, $N=V T$ are two such polar decompositions with both positive factors at least $\sigma I$ then
$$
                 \sigma\|O-V\|_{\rm HS}\le\|M-N\|_{\rm HS}.
$$
Indeed pair $M-N$ with $O-V$. The two traces have factors $S,T$ against the positive matrix $I-(O^TV+V^TO)/2$ and give at least $\sigma\|O-V\|_{\rm HS}^2$. Cauchy proves the claim. Use $M=A_b(x)$, $N=\operatorname{Ad}_{U_e}A_b(x')$, $\sigma=1-o_{\Pr}(1)$ uniformly. Lift $O_x=\operatorname{Ad}_{g_x^{-1}}$ choosing the sign of $g_x$ closest to $p_x$, possible by the double cover with a continuous local inverse at identity. Then $\max_x|g_x-p_x|=o_{\Pr}(1)$. On the event where this procedure is undefined or the discrepancy exceeds $1/4$, just take $g_x=p_x$.

These choices give the first line of (1), including its quaternion sign. On the good event, (4), the polar bound and
$$
                    \|D_U O(e)\|_{\rm HS}^2=8h^2|X_e|^2
$$
give tightness in the second line by Markov. They also give an upper bound $3a+o_{\Pr}(1)$ on $h^{-2}m^{-d}\sum_e\|D_U O(e)\|_{\rm HS}^2$ by [saturation (4)](WILSON_ADJOINT_SATURATION.md#3-saturation-of-the-trace-gives-the-tensor-law), $a=8(d-1)G_4$. For a matching lower bound apply the Neumann bottom result [on this cube](WILSON_MESOSCOPIC_SPECTRUM.md#1-cubes) to each unit column of $O$ in the original frames. Division by eight proves the last line of (1).

The construction is measurable using deterministic trees, finite averages, polar factors near rotations and the prescribed local sign choice. It does not assume that the law of a globally selected representative is Gaussian.
