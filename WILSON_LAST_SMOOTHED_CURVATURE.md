# The final smoothed curvature has second moment smaller than the square of the expansion parameter

29 December 2026 · Proof for review · [Patch moments](WILSON_COULOMB_PATCH_MOMENTS.md) · [Energy expansion](WILSON_SECOND_PRICE_COEFFICIENT.md)

Take the law, notation and chart of [the patch argument](WILSON_COULOMB_PATCH_MOMENTS.md#1-estimates). Thus $b=B^2$, $g=1/B$, $L\asymp B^{7/10}$. For any deterministic four-dimensional scale-$L$ test, uniformly over its location inside the patch and its weights with fixed bounds, we claim
$$
                  \boxed{\displaystyle \|F(w_L)\|_{L^2}=o(g).}    \tag{1}
$$
In particular this holds for the last remainder of a compactly supported inverse-Laplacian expansion. The estimate $O(g B^{2\epsilon})$ in the patch argument alone would be insufficient here.

## 1. Two spatial grids and their averages

Treat one orientation $\mu\nu$ and one of the two parity masks at a time. Use the completed untested midpoint gauge of [§5 of the patch argument](WILSON_COULOMB_PATCH_MOMENTS.md#5-a-frame-controlled-pointwise). On each crossing there is a grid of spatial vertices for the gauge change, and a slightly shorter grid of face bases for the measured curvature. Write $D_v,D_f$ for their spatial gradients, $\Delta_v,\Delta_f$ for the positive scalar Neumann Laplacians. The same notation with subscript 1 on a Laplacian denotes the corresponding Hodge operator on spatial edges. Use
$$
  J_v=\Delta_v^\dagger D_v^*,\quad \Pi_v=D_v J_v,\quad
  J_f=D_f\Delta_f^\dagger X,\qquad X=D_f^*J_f+\bar X .
$$
Here $X$ is scaled measured curvature, zero on the other parity, in the midpoint frame with the common rotation adjusted as in that argument. Then $O X$ is the masked $F$, with $O_x=\operatorname{Ad}_{\exp(-g\zeta_x)}$ on the old vertices. With $M$ the scaled spatial logs of the completed midpoint links **in the four-dimensional frame**, we have
$$
                D_v\zeta=\Pi_v M+o(1),\qquad
                     \|\zeta\|_\infty\le C L B^{2\epsilon}         \tag{2}
$$
outside a negligible event, with uniform error in the first relation from the contraction estimate. $\zeta$ is mean zero at each step. In formulas below one can set all chart variables to zero on the negligible exceptions. All powers lost there are harmless by the sup estimates, polynomial-size grids and fixed moments of Gaussian noise. The sub-Gaussian estimates on $X$ for the norm of a deterministic scalar-coefficient linear form are retained as upper bounds after restriction, since they were proved before the common rotation adjustment.

Write $\|Y\|_{\bar p}$ for the $p$-norm on probability times the **uniform spatial and crossing average**, using the grid for that variable. A bounded number of types or shifts changes estimates only by a constant. Every component of $M$ has bounded moments at each site. Indeed on a retained slot its local expansion is
$$
       M_e=a_e+F_{\mu\lambda}(x)/2+\xi_e/2+o_{L^p}(1),              \tag{3}
$$
where $\lambda$ is the slot direction, and $\xi_e$ is the imaginary part of a rotated standard normal four-vector. In (3) use the face starting with direction $\mu$. This follows by writing the transported new link as the face product times the old link and differentiating normalization at the identity. A missing slot has the signed sum of (3) along its three-edge detour to the same precision. The independent midpoint noise remains standard and independent of the original links and the free frame rotation by orthogonality. Thus at interior points with fixed parity, $M,X$ have the joint local moment limit of the corresponding linear stencils of a centered three-color Gaussian field, with the parity masks and signed detours retained. Use $g\|\zeta\|_\infty=o(1)$ for $X$. In particular every color is treated equally. Choose the detour in the positive spectator direction except at the last layer, so the interior stencils have period two.

The limiting field on a spatial plane has integrable spectral density before the masks, by [the local limit](WILSON_COULOMB_PATCH_MOMENTS.md#6-the-potential-and-its-local-limit). Its covariances tend to zero at large separations by Fourier integration. Finite periodic stencils thus have vanishing distant covariances, also for centered products of fixed degree by the Gaussian pairing rule. These are statements about the limiting field. We use them by first taking fixed stencil sizes and then increasing those sizes.

## 2. Approximation by finite stencils

Put $P_j=I-\Delta_j/16$ on either of the spatial grids and degrees in use. The spectrum is in $[0,1]$ by separation of coordinates, and $D$ intertwines the corresponding powers. The following estimates are uniform in the large-box limit:
$$
 \begin{split}
 &\lim_{N\to\infty}\limsup_{B\to\infty}
                 \|P_{v,1}^{N} M\|_{\bar p}=0,\\
 &\lim_{N\to\infty}\limsup_{B\to\infty}
       \|\Pi_v M-\Pi_v(I-P_{v,1}^{N})M\|_{\bar p}=0,\qquad
                    \|\zeta/L\|_{\bar p}=o(1).                   \tag{4}
 \end{split}
$$
To prove the first line, for fixed $N$ this is a local stencil with uniformly bounded moments, including the boundary. The boundary fraction vanishes. In the infinite grid the same scalar averaging kernel acts separately on the components. It has mass one and maximum tending to zero by its Fourier symbol. Since the centered limiting fields have uniformly vanishing distant covariances, their averaged variances tend to zero. The limit is Gaussian for each parity, so this gives every fixed moment. This proves the first assertion, including for arbitrary sequences of ambient sizes $n\ge b$.

The gradient projection $\Pi_v$ is uniformly bounded on spatial $\ell^p$ for $1<p<\infty$. One proof is the doubled-torus argument of [the open-grid estimate](WILSON_SQUARE_ROOT_GAUGE_MOMENTS.md#2-an-open-grid-estimate) in dimension three. The second-difference kernels have size $C K_3$ and first-difference size $C K_4$, with uniform $\ell^2$ norm as operators. The usual mean-zero cube decomposition gives weak type $(1,1)$ by summing the difference bound outside tripled cubes. Interpolation and duality give the stated bounds, unchanged for normalized counting norms. Hence the second assertion follows. For the third, $L^{-1}J_v$ has bounded norm on all $\ell^p$ by its absolute sums. Apply it to $P_{v,1}^N M$ and use the first line. The complementary contribution tends to zero at fixed $N$ because $J_v(I-P_{v,1}^N)$ is a bounded finite stencil. Finally $\zeta=J_v D_v\zeta$ and (2) completes (4). The operators with $I-P^N$ used here are finite stencils by factoring $I-P$ in the polynomial difference and observing that $D^*$ lands in the mean-zero space.

On the grid of face bases,
$$
      \lim_{N\to\infty}\limsup_{B\to\infty}
           \|J_f-D_f\Delta_f^\dagger(I-P_f^N)X\|_{\bar p}=0 .      \tag{5}
$$
For detail, bound a row of $D_f\Delta_f^\dagger P_f^N$ in squared Euclidean norm. The product cosine eigenfunctions have maximum $C L^{-3/2}$, a first difference costs at most $C|m|/L$ times this bound, and the nonzero eigenvalues are comparable to $|m|^2/L^2$. Thus the row bound is
$$
          C L^{-1}\sum_{0<|m|\le C L}|m|^{-2}
                  e^{-cN|m|^2/L^2}\le C(N^{-1/2}+L^{-1}).
$$
The fixed-row sub-Gaussian estimate from §1 gives (5) for each fixed moment. In particular $\|J_f\|_{\bar p}\le C_p$. The approximant in (5) is again a finite stencil.

## 3. The potentially leading term

Write $w=w_L$. The sum of $w X$ over the four-box costs $O_p(L^{-3/2})$ by the step bound and triangle inequality. The same is true for $w(O-I)\bar X$. Both are $o_{L^2}(g)$ because $L^{-3/2}\asymp B^{-21/20}$. The remaining term summed over the steps is
$$
       \sum_x w(x)(O_x-I)(D_f^*J_f)_x
                 =\sum_{(x,y)} [D_f(w(O-I))]_{xy}(J_f)_{xy}.
$$
Use the actual free bonds on each step. The term with a difference of $w$ is $o_{L^2}(g)$ by $|D_fw|\le C L^{-5}$, (4) and the fourth moment bound on $J_f$. The remaining factor has expansion
$$
             g^{-1}(D_f O)_{xy}
                   =-\operatorname{ad}_{(\Pi_v M)_{xy}}+o_{\bar 4}(1).
$$
Here $\operatorname{ad}_u v=[u,v]$ in imaginary quaternions. This follows from the first derivative at zero of the adjoint exponential, (2), $g\|\zeta\|_\infty=o(1)$ and the uniform fourth moment in (4). The edges of the face-base grid are a subset of the vertex-grid edges.

It suffices therefore to prove that
$$
              \left\|\sum_{(x,y)}w(x)
                   [(\Pi_v M)_{xy},(J_f)_{xy}]\right\|_{L^2}
                         \longrightarrow0 .                       \tag{6}
$$
Replacing both factors by the finite stencils in (4) and (5) gives an error tending to zero in the indicated iterated limits, by the fourth moment bounds and $|w|\le C L^{-4}$. For each fixed stencil radius the bracket in the limiting interior law has mean zero for each parity and direction. The two inputs are linear in a jointly color-isotropic Gaussian field with scalar coefficients, so their cross-covariance is proportional to the identity in color. Its contraction with the skew bracket vanishes.

To see convergence in mean square, divide each spatial step into blocks of side $k$, discarding the incomplete boundary strips and sites within a stencil width of the boundary. At fixed stencil and $k$ this loses a vanishing fraction, with bounded moments. Replacing $w$ by its value at a block corner costs $O_k(1/L)$ in $L^2$. The remaining norm is bounded by a constant times the largest $L^2$ norm of one normalized block sum away from the boundary, up to a vanishing error. More precisely discard also a wall layer of thickness $\lfloor\sqrt L\rfloor$, so every retained sequence of blocks has an interior local limit at fixed $k$. Pass to that limit first. In each of the finitely many limiting parity types the mean is zero and the block average variance tends to zero as $k$ increases, by the distant covariance property of §1. This proves (6) for fixed stencils. Then take the stencil radii to infinity. No joint independence between spatial blocks or between crossings was used.

Together with the two parity contributions this proves (1). The cancellation is essential in the product in (6). Pointwise fourth moment bounds without its zero limiting mean would have given only an $O(g)$ error.

