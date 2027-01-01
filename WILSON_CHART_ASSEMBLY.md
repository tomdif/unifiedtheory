# A single small gauge beyond the inverse bare coupling

29 December 2026 · Proof for review · [Local row input](WILSON_SMOOTHED_PATCH_BOUNDS.md) · [Joining lemma](WILSON_COARSE_FRAMES.md) · [Differential](WILSON_LARGE_FRAME_DERIVATIVE.md)

## 1. Size and assertion

Use the ordinary four-dimensional isotropic $SU(2)$ Wilson probability with coefficient $b=B^2$ multiplying the half trace, $g=1/B$. Fix $0<\delta<1/4$ and take
$$
   s=\lfloor B^{1-\delta/4}\rfloor,\qquad
             13s\le L\le C B^{3/2-\delta},\qquad M=1+\lceil(L-1)/s\rceil .
                                                                    \tag{1}
$$
Use a whole-lattice periodic Gibbs state or an even periodic rectangle allowing the cube and the local estimates, for example with shortest period at least $C_* L\log(2b)$. Write $\ell=\log(2B)$, $\epsilon=\delta/500$. A negligible event has probability $O_N(B^{-N})$ for every fixed $N$. A fixed open cube of side $L$ in vertices uses only its internal links. On it $D_0$ denotes the vertex gradient and $T=d^*\Delta_2^{-1}$ the open inverse curl.

Outside a negligible event there exists a representative with
$$
 \boxed{\begin{aligned}
       U_e^C&=\exp(g a_e),\qquad D_0^*a=0,\\
       \|a\|_\infty&\le 2 B^\epsilon,\qquad
       \|T^*a\|_\infty\le C M^2\ell^2 B^\epsilon,\\
       a_e&=O_p(1),\qquad F_i=B\operatorname{Im}U_i^C=O_p(1).
 \end{aligned}}                                                       \tag{2}
$$
Use any fixed root $o$, choosing the gauge transformation there to be identity. Take zero outside the chart for moment estimates. The representative is unique up to constant conjugation among those with unscaled log and unscaled canonical primitive sup norms both below $4B^{-\delta}$ and satisfying the divergence condition. The transformation with specified value at $o$ is unique in that region. In fact both unscaled norms in (2) are $o(B^{-\delta})$. All claims are for sufficiently large $B$ with constants allowed to depend on $\delta$.

## 2. Simultaneous small gauges

Use the deterministic cubes $P_i$ of [the joining construction](WILSON_COARSE_FRAMES.md#1-cover-and-inputs). By the [smoothing estimates (1)](WILSON_SMOOTHED_PATCH_BOUNDS.md#1-result-and-curvature-recurrence) at $\sigma=\delta/4$, each has a local Coulomb section with scaled logs $a^i$ of bounded individual moments and
$$
 \sup_{y,r,w} r\left\|\sum_e w_e a_e^i\right\|_p\le C_p ,
    \qquad |w_e|\le r^{-4},\quad \operatorname{supp}w\subset B(y,r)
$$
for deterministic rows. This notation denotes a cube in grid distance. Hence each entry of $(T_i)^*a^i$ has $p$-norm at most $C_p\ell$ by dyadic annuli of its $K_3$ kernel. Indeed a shell of radius $r$ costs at most $C r$ times the test bound $C_p/r$. Here $T_i$ belongs to $P_i$, oriented so that $d_i^*(T_i)^*a^i=a^i$. The argument is valid all the way to the boundary. For fixed finite $p$ all constants are independent of the chosen deterministic center and patch.

Taking arbitrarily high fixed moments and a union bound over polynomially many patches, links and faces gives, off a negligible event, all the local representatives and
$$
                  \max_i\max(\|a^i\|_\infty,\|(T_i)^*a^i\|_\infty)
                                                       \le B^\epsilon.
$$
These are magnitude tests and are independent of the constant left multipliers of the sections. The estimates used here concern single deterministic patches. They require no independence on overlaps. The small-chart cutoff exponents in their construction may always be taken less than $\epsilon$.

## 3. Applying the joining lemma

Use [formula (6) of the joining proof](WILSON_COARSE_FRAMES.md#4-consequence) with $t=g B^\epsilon$. In (1),
$$
       M\le C B^{1/2-3\delta/4},\qquad
       M^2\ell^3 t\le C B^{-3\delta/2+\epsilon}\ell^3=o(B^{-\delta}),
       \qquad M/s\le C B^{-1/2-\delta/2}.
$$
Consequently the correction is allowed. Dividing (6) by $g$ proves the sup estimates in (2). For any specified link $e=yz$ choose one fixed local index $i$ with nonzero $\chi_i(y)$. In the final gauge, before the constant choice of root, we have
$$
             |a_e-\operatorname{Ad}_{\tilde h^i_y}a^i_e|
                               \le C\ell^2 M B^\epsilon/s=o(1).
$$
This gives the individual moment assertion from that of $a^i_e$ since rotations preserve magnitude. The face moments are also independent of the frame. Moment estimates on the smaller good set pass to any bounded polynomial cutoff convention by negligible probability of its complement.

Use $d^* T^*a=a$ and [the uniqueness proof](WILSON_PRIMITIVE_GAUGE.md#2-uniqueness-without-diameter-times-the-link-norm) on the large open cube, which uses no length factor on the sup bounds. The overlap transformation of two putative representatives has zero gradient, proving both uniqueness claims. [The derivative argument](WILSON_LARGE_FRAME_DERIVATIVE.md) gives smoothness in the enlarged chart. Thus the auxiliary choices in the assembly do not enter derivatives of the rooted section, which is a function of the internal links only.

At smaller sides where the global construction is unnecessary one may use the local result directly, including the bound on the canonical primitive by the same annulus argument. The conclusion (2) for $L$ above $\sqrt b$ is a control on a gauge and its coordinates. To extend the continuum energy or physical-scale conclusions one needs additional control of products and prediction errors in this chart.

