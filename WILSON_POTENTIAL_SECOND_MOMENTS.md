# Second moments of the potential given the exterior

29 December 2026 · Proof for review · [Large patch](WILSON_LARGE_PATCH_TRANSPORT.md) · [Force comparison](WILSON_CORRECTED_FORCE_SQUARE.md)

## 1. The local coefficients to be used

Use $g=B^{-1}$, $B=\sqrt b$ and
$c_0 B^{1/2}\le R\le C_0 B^{2/3}$ on the open patch $P$ of side $L\asymp R$ with [the frame and hypotheses here](WILSON_LARGE_PATCH_TRANSPORT.md#1-scales-and-chart). The raw scaled derivative is $D$, its divergence adjoint $\delta$, the open vertex gradient $D_0$, the transverse link projection $P_1$ and the ordinary curl $d$. Denote by $\mathcal E$ any information from links outside the patch with at least one extra layer of separation. Use the cutoff convention there. An interior link has a fixed positive fractional margin to the walls. For interior links $l,l'$ and color units $u,v$ we prove
$$
 \left\|\mathbb E[(u\cdot a_l)(v\cdot a_{l'})\mid\mathcal E]
                        -(u\cdot v) C_{ll'}\right\|_p
                                    \le C_p R^{-1}.                 \tag{1}
$$
Here $C_{ll'}$ are uniformly bounded deterministic numbers given in §3. Only the patch and stencil choices enter. In particular one may use the same numbers for several bare coefficients with the same patch size and the same smaller stencil. All estimates hold for every fixed finite $p$. This is a second-moment comparison, with no assertion of independence of the different potentials.

## 2. A smoothed potential

First, a deterministic scale-$L$ average of the $a_l$ with interior weights of size $C L^{-4}$ and first differences at most $C L^{-5}$ has $L^p$ norm at most $C_p L^{-1/2}$. For precision we give the argument that avoids a small power loss at $L\asymp B^{2/3}$.

On the entire patch, for weights on one face type bounded by $C L^{-4}$ with first differences $C L^{-5}$ between available faces, we have
$$
                     \|F(w)\|_p\le C_p(L^{-3/2}+g).                \tag{2}
$$
These weights may extend to the walls. Use the two parity masks on each crossing as in [§4 of the patch argument](WILSON_COULOMB_PATCH_MOMENTS.md#4-from-counting-norms-to-a-uniform-chart). On the spatial step choose a frame minimizing the sum of fourth powers of chords on the untested normalized noisy midpoints, using just those midpoints. In this frame put the scaled tested faces into the three-dimensional grid of bases, with zero on the other parity, calling the vector $X$. For deterministic scalar coefficients every fixed probability moment of the vector sum is bounded by a constant times the coefficient Euclidean norm by [the one-step inequality](WILSON_MIDPOINT_DOMINATION.md#1-what-is-conditioned-on). Write
$$
       X=\bar X+D_3^* J,\qquad J=D_3\Delta_{0,3}^\dagger X ,
$$
on that grid with the free gradient. Thus $\bar X=O_p(L^{-3/2})$ and each entry of $J$ is $O_p(1)$ by the [bounded row norms in three dimensions](WILSON_SQUARE_ROOT_GAUGE_MOMENTS.md#3-three-dimensional-inverses-with-some-links-reserved).

Let $O$ rotate this frame to the four-dimensional representative on the initial slice. In the latter frame the chord of each untested midpoint is $O_p(g)$ by the link moments and the Gaussian noise. Hence the spatial counting fourth norm of the gradient of $O$ on the step is $O_p(g L^{3/4})$ by minimality and the triangle inequality. The missing edges use three-link detours with bounded congestion. This argument uses the already established pointwise moment bounds on $a$. No independence from the change of frame is asserted.

On one step multiply $w$ by $L$ to get weights $v$ bounded by $C L^{-3}$ with spatial differences at most $C L^{-4}$. Subtract the spatial mean rotation matrix $\bar O$, of norm at most one. The constant term $\bar O\sum v X$ is $O_p(L^{-3/2})$ by the deterministic test estimate. The $\bar X$ part of the remainder costs the same by boundedness. Sum by parts in the rest. The spatial counting second norm of $O-\bar O$ is $O_p(gL^{5/2})$ by the ordinary grid Poincaré inequality and that of $D_3 O$ is $O_p(gL^{3/2})$. The second norm of $J$ is $O_p(L^{3/2})$. The two terms from $D_3(v(O-\bar O))$ thus cost at most $C_p g$. The grid Poincaré constant in norm is $O(L)$, for example by telescoping along each of the three coordinates separately and applying Cauchy–Schwarz. Adding the two masks and averaging over the $O(L)$ steps proves (2).

The exact open inverse $T=d^*\Delta_2^{-1}$ satisfies $Td=P_1$ and $a=Td a$. Also $d a=F+O_p(g)$ per face by the local Taylor estimate. For an interior weight $w$ on links as above the row $wT$ has entries at most $C L^{-3}$ and differences at most $C L^{-4}$. This uses [the open kernel bounds](WILSON_COULOMB_PATCH_MOMENTS.md#2-open-grid-operators). The size follows by summing $K_3$. For a difference move it to the extended-by-zero weights on the translation-invariant term of the doubled-grid formula. The other images are separated from the weights by $cL$ and the $K_4$ estimate suffices. Thus $wT$ is $L$ times a permitted weight in (2). This proves
$$
                      \|a(w)\|_p\le C_p(L^{-1/2}+gL)
                                     \le C'_p L^{-1/2}.             \tag{3}
$$

## 3. Squaring a deterministic kernel

Choose a compact stencil of radius a small fixed fraction of $L$ around each relevant $l$ so its support retains room for the stencil (3) of [the transport proof](WILSON_LARGE_PATCH_TRANSPORT.md#1-scales-and-chart). With the compact scalar Green kernel $G_s$ at that radius, put
$$
       H_{li}=(d G_s(\cdot-l))_i,\qquad
       q_l(e)=\sum_i H_{li}\beta_{i,r}(e).
$$
The source inside $G_s$ has the orientation of $l$. The divergence condition $D_0^*a=0$ on the open cube implies
$$
  a_l=(\phi_s*a)_l+\sum_i H_{li}(da)_i
     =\sum_i H_{li} F_i+O_p(L^{-1/2}).
$$
Here $\phi_s=\delta_0-\Delta G_s$ is the smooth terminal weight, so (3) applies. The replacement of $da$ costs $O_p(gL)$ by the absolute row sum of $H$. Applying the shorter force approximation costs another $O_p(gL)$. Hence with a common inner cutoff $\psi$ and $V_l^u(e)=\psi q_l(e)r_e^{-1}u$,
$$
     \psi\,u\cdot a_l=\delta V_l^u+O_p(R^{-1/2}),\qquad
        |q_l(e)|\le C K_2(l,e),\quad \|q_l\|_2^2\le C\log(2R).       \tag{4}
$$
The pointwise kernel bound follows from $K_3*K_3\le C K_2$. All $q_l$ are divergence-free since the compact rows $\beta_{i,r}$ are. In particular $P_1 q_l=q_l$ on the open patch.

For any sum of at most two such scalar readings write $Y$ for the cutoff sum and $V$ for the sum of the corresponding fields. Put the vector-valued deterministic row $q=\sum q_l u$ with the chosen signs. Let $a_0$ denote the linear functional with the same coefficients as the scalar reading on a link list. Then
$$
        \langle D Y,V\rangle=a_0(q)+O_p(g\log(2R)).
$$
In fact apply the rooted link derivative formula (2) in [the compact force proof](WILSON_COULOMB_FORCE_SQUARE.md#2-local-estimates-and-the-initial-error) with moving input $r_e^{-1}u$. The error uses the bounded sum of $K_2(l,e)K_3(j,e)$ for arbitrary centers, including $j=o$. Also
$$
      \nabla^2 S(V,V)=\|d q\|^2+O_p(g\log(2R)),\qquad
      \||V|^2+|\nabla V|_{\rm HS}^2\|_p\le C_p\log(2R).
$$
Here $S$ is the sum of unscaled face prices. In the frozen representative the Hessian at identity is the curl square, and bounded incidences and first link errors $O_p(g)$ bound the difference by $C_p g\|q\|_2^2$. The ordinary frame derivatives have uniformly bounded squared rows by (2) of the compact force proof after removing the scale factor. This includes the root term. The derivative of a basis vector on the sphere has bounded connection coefficients. These facts give the stated norm bound.

Apply the [conditional square identities (3)–(4)](WILSON_COMPACT_PLAQUETTE_PREDICTION.md#2-squaring-a-local-adjoint). The residual in (4) above enters with its **square**. Since $g\log(2R)\le C R^{-1}$, the resulting conditional second moment is
$$
                  2a_0(q)-\|dq\|^2+O_p(R^{-1}).
$$
Remove the cutoffs and polarize. This proves (1) with
$$
               C_{ll'}=q_l(l')+q_{l'}(l)
                                    -\langle d q_l,d q_{l'}\rangle . \tag{5}
$$
The uniform moment bounds on $a$ and (1) imply the uniform bound on these coefficients by choosing the same color on each side. Only the comparison at fixed stencil choices will be needed. There is no need to approximate a particular infinite-volume kernel in (5).
