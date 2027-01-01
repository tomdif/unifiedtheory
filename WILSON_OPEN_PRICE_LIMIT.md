# Identifying the periodic second coefficient by a fixed open box

29 December 2026 · Proof for review · [Periodic expansion](WILSON_SECOND_PRICE_COEFFICIENT.md) · [Evaluation](WILSON_SECOND_PRICE_VALUE.md)

The [periodic argument](WILSON_SECOND_PRICE_COEFFICIENT.md#1-statement) produced a universal $c$ in the expansion of $b\mathbb E A$ per site with $n\ge b$. Here the order of limits is changed for the purpose of **evaluating that coefficient**. We prove equality by comparing absolutely summable Gaussian expressions. We do not suppose uniformity of a fixed-box steepest descent expansion.

## 1. Open law

Take the entire open cube $\Lambda$ of side $m$, with all its internal links and all faces that they bound. Write $V=m^4$ and $E$ for the number of links. For this section let $m$ be fixed. Use $g=b^{-1/2}$ as before. Write $\mathbb E_\Lambda$ for the Wilson expectation on that cube with free boundary. Define $c_\Lambda$ by
$$
      b\mathbb E_\Lambda A
       =\tfrac32(E-V+1)+V c_\Lambda\,g^2+o_\Lambda(g^2),\qquad
                          A=\sum_{f\subset\Lambda}X_f.
                                                                    \tag{1}
$$
We show
$$
                          \lim_{m\to\infty} c_\Lambda=c.              \tag{2}
$$

In fixed volume the minima are flat configurations, all gauge equivalent to identity by simple connectivity of the cubical complex. Near these minima use the Coulomb chart $\exp(g a)$ with $D^*a=0$. One can fix a root for the gauge transformations to eliminate common rotations. At the identity the linear gauge change is $-D$ on rotations vanishing at the root. Thus the local chart is nonsingular by the inverse function theorem, and one may also average over a free common rotation. More explicitly the map from small divergence-free logarithms times rooted transformations to the links is a local diffeomorphism along the entire flat orbit. It is one-to-one there, so by compactness it is injective with bounded smooth Jacobian on a sufficiently small tube at fixed $m$.

The Hessian transverse to the flat orbit is $d^*d$, strictly positive there by exactness on the cube. Outside any fixed tube the price has a strictly positive minimum. Consequently the fixed-box scaled fields have joint moment limits
$$
         a\to a^0,\qquad F\to F^0=d a^0,\qquad
  \operatorname{Cov}(a^0,a^0)=T T^*,\quad
  \operatorname{Cov}(a^0,F^0)=T,\quad \operatorname{Cov}(F^0,F^0)=P,
                                                                    \tag{3}
$$
per color, independently in the three colors, with a centered Gaussian limit. Here $T=d^*\Delta_2^{-1}$, $P=dT$ on the open cube. Indeed $Td=\Pi$ projects onto $\ker D^*$ and $T T^*$ inverts $d^*d$ there. The claims follow by rescaling the smooth finite integral, with domination by a fixed Gaussian times any required polynomial on the tube. One may cut off at $|a|\le B^\epsilon$, $B=1/g$, with errors smaller than any power at fixed $m$.

## 2. Recovering a coefficient from the full inverse

Use [the link score and the three-cell identity](WILSON_LOCAL_ACTION_SCORE.md) on this entire open cube. In the link score sum only the incident faces that are in the cube. All arguments apply also at its boundary since these are exactly the interactions of the open law. Now use the actual open operators in (6) there. For any particular face $f$, take
$$
       \kappa=\Delta_2^{-1}\delta_f,\qquad
       \eta=d^*\kappa,\quad \xi=d_2\kappa,\quad h=\delta_f .
$$
There is no harmonic two-form on the open cube. Use $Q(\eta,\xi)$ and $R(\eta,\xi)$ for the quadratic term and remainder of that identity. Denote the limiting color trace error from [equation (3)](WILSON_LOCAL_ACTION_SCORE.md#2-the-trace-improvement-and-the-score) by $\mathcal T_{fe}$ to distinguish it from the inverse operator. Let $Q^0,R^0$ denote the corresponding Gaussian limits, and write
$$
 \mathcal N_e(\eta,\xi)=
      \lim_{g\downarrow0}g^{-1}\sum_j
             \mathbb E_\Lambda[u_j\cdot L_{e,j} Q(\eta,\xi)].
$$
This is a finite Gaussian expression by cancellation of the leading derivative of each cross product. The [two integrations by parts](WILSON_SECOND_PRICE_COEFFICIENT.md#3-first-integration-by-parts) at fixed $m$ give
$$
\begin{split}
 \mathbb E_\Lambda |F_f|^2&=3P(f,f)+g^2 K_\Lambda(f)+o_\Lambda(g^2),\\
 K_\Lambda(f)&=\sum_e\eta_e\,\mathbb E\mathcal T_{fe}
     +\mathbb E[R^0(\eta,\xi)\cdot F_f^0]
     +\sum_e\eta_e\,\mathcal N_e(\eta,\xi)
     +\mathbb E|Q^0(\eta,\xi)|^2 .                                   \tag{4}
\end{split}
$$
In (4) the expectations on the right side are Gaussian. This argument only takes a limit of Taylor coefficients after the leading term has been extracted by integration by parts.

## 3. Absolute domination up to the boundary

Use the distance kernels $K_j$ and $H$ of the local score analysis, uniformly in $m$. We have
$$
 |\eta_x|+|\xi_x|\le C K_3(f,x),\qquad
 |T(x,y)|\le C K_3(x,y),\qquad |P(x,y)|\le C K_4(x,y),
 \qquad |T T^*(x,y)|\le C K_2(x,y).
$$
Cell types in one expression stand for the corresponding bounded list of possibilities. These estimates follow by [open-grid reflection](WILSON_COULOMB_PATCH_MOMENTS.md#2-open-grid-operators), and convolution for the last one. Any fixed entries at diverging distance from the walls tend to their infinite-grid versions. We describe the bounds for (4) separately.

* The trace correction costs $C K_2(f,e)$ in first moment by the [derivative bounds](WILSON_LOCAL_ACTION_SCORE.md#2-the-trace-improvement-and-the-score), using (3) here for uniform moments. Thus the sum against $\eta$ is dominated by $C K_5(f,e)$.
* The local pieces of $R^0$ are polynomials in $a^0,F^0$ at bounded shifts, with bounded coefficients, by Taylor expansion at fixed inputs. Their expectations against $F_f^0$ cost $C K_3(x,f)$ for a piece at $x$, since at least one Gaussian contraction connects to $F_f^0$. The other piece is the link-frame divergence. In the notation of [the derivative calculation](WILSON_LOCAL_ACTION_SCORE.md#1-lift-and-derivatives) its coefficient is a contraction of $J_0(E/g)$ at the link tail with the input directions. In the limit at link $x$, the summand of $E_l/g$ is linear in $a_l^0$ with coefficients bounded by $C({\bf1}_{l=x}+K_3(l,x))$, by the leading $\zeta=J_0(\cdot,x)v$. Multiplication by the return kernel gives $C K_6(x,l)$. Thus the expectation against $F_f^0$ costs at most $C\sum_l K_6(x,l)K_3(l,f)\le C'K_3(x,f)$. In either case the outer weights yield an absolutely summable bound.
* A differentiated local product at $x$ in $\mathcal N_e$ costs $C H(x,e)$ after the color cancellation, by (1) of the score analysis and (3) here. The full double sum is bounded by
$$
         C\sum_{x,e} K_3(f,x) H(x,e) K_3(e,f)<\infty.
$$
  For instance $H(x,e)\le C K_{5/2}(x,e)$, and convolution of $K_{5/2}$ with $K_3$ is at most $C K_{3/2}$ by dyadic summation.
* Each local cross product has Gaussian mean zero by color symmetry. In its expectation against a second such product the two surviving pairings cross between the two centers. Every product contains at least one $F^0$. Hence the bound is $C K_6(x,y)$ by (3), using $K_2 K_4$ or $K_3^2$ or faster decay. The two outer factors are bounded by $K_3(f,x),K_3(f,y)$. The double sum converges by $K_3\in\ell^2$, $K_6\in\ell^1$.

Thus $K_\Lambda(f)$ is bounded uniformly including the boundary, and has a single limit along faces going deep into growing cubes. For the convolution kernels in the derivative corrections one can first truncate the inner sums, with tails controlled as in [the local derivative proof](WILSON_LOCAL_ACTION_SCORE.md#1-lift-and-derivatives). This gives the limit by dominated convergence term by term.

## 4. Matching the two orders

It remains to check that the last limit equals $K$ in [the periodic series (7)](WILSON_SECOND_PRICE_COEFFICIENT.md#4-second-integration-by-parts). Take the partial sums through scale $S$ there, leaving out the smoothed terminal index. For fixed $S$ these are the limit of the coefficient for the **square** of the single field with test
$$
        h^{(S)}=\delta_f-\phi_{2S},\qquad
        \kappa^{(S)}=G_{2S}.
$$
Indeed the double sum with the diagonal counted once is precisely the square by bilinearity. Apply both integrations by parts to that one test before taking the limit. All derivatives have the same limiting Gaussian coefficients as in (4) with infinite-grid kernels, by [the joint limit argument](WILSON_LOCAL_ACTION_SCORE.md#1-lift-and-derivatives) and (3). In the first two terms the last face slot is now averaged against $h^{(S)}$. In the last two terms only the outer kernels $\eta,\xi$ change.

The cut-off first derivatives of $G_{2S}$ have the same $C K_3$ bound and tend pointwise to those of $G$. Thus the last two terms converge by the preceding domination. For the first two terms use the same domination on the $\delta_f$ part. Against $\phi_{2S}$, the absolute bound is at most $C S\cdot S^{-2}$ for the trace and $C S\cdot S^{-3}$ for the remainder, by the $\ell^1$ cost of the cut-off first derivatives and the $K_2,K_3$ ball sums respectively. They vanish. This identifies the interior limit of $K_\Lambda(f)$ with $K$.

Finally, the price expansion and the three Gaussian colors give
$$
      V c_\Lambda=\sum_{f\subset\Lambda}
                  \big(\tfrac12 K_\Lambda(f)+\tfrac{15}8 P(f,f)^2\big).
$$
The leading term uses $\operatorname{Tr}P=E-V+1$. The boundary fraction tends to zero, $P(f,f)\to1/2$ in the interior and the face count per site tends to six. This proves (1)–(2) with $c=3K+45/16$.

