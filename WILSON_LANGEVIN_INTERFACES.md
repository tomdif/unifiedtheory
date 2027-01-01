# A surface area test on a fixed physical Wilson grid

27 December 2026 (New York) · Conditional proof for review · [Diffusion estimate](WILSON_LANGEVIN_PROPAGATION.md) · [Scale choice](WILSON_FIXED_LOOP_SCALE.md) · [Physical conclusion](WILSON_NEUTRAL_CUBE_GRID.md)

## 1. An isoperimetric condition in finite dimensions

Use the hypotheses and size list of [the fixed resolution argument](WILSON_FIXED_LOOP_SCALE.md) and the score bounds in [the diffusion estimate](WILSON_LANGEVIN_PROPAGATION.md). The generator acts on the intermediate output $Y$ at **one fixed** $h$ with side $r=P D_h$. Choose $h$ large enough at the outset for the size requirements below. For a smooth domain $\Omega$ in $(S^3)^{4r^4}$ put
$$
    \nu^+(\Omega)=
         \frac{1}{(2\pi^2)^{4r^4}}\int_{\partial\Omega}e^{-V}\,dS ,
                \qquad d\nu=e^{-V}d\sigma .
$$
The area is for the unit product metric and $\sigma$ is probability Haar. Consider only domains invariant under all vertex gauges and the three global spatial center seams. All these transformations are isometries preserving the marginal.

At a listed size in doubling $j$, take
$$
         d_j=\frac{10^{-18}}{j(1+\log j)},\quad
           u=\log(100/d_j^2),\qquad \tau=e^{-u}.
$$
With $A=C_2 b^2 R^6$ from [the propagation proof](WILSON_LANGEVIN_PROPAGATION.md#1-hypotheses-and-bound), a sufficient **open input** on a subsequence defining the indicated thermal limits is
$$
 \boxed{\quad \tau\le \nu(\Omega)\le1/2
               \quad\Longrightarrow\quad
       \frac{\nu^+(\Omega)}{\nu(\Omega)}
                       \ge 24\sqrt A\,\frac{u}{r} .\quad}           \tag{1}
$$
At a fixed resolution the right side is $O_h((\log r)^3(1+\log\log P)/r)$ as $P$ grows. There is no hypothesis for arbitrarily small sets below $\tau$ or on a conditional law pinned to an adversarial field. No uniform positive curvature assumption enters this criterion.

Alternatively require (1) only for **one limiting density** of the actual output fields at each listed size. A priori the chosen limiting densities can differ with the box size. The common-coefficient and common spectral hypotheses still apply. If (1) holds as indicated, the selected theory has positive gap above its zero space under the field and extraction hypotheses. The last step of the argument uses transfer positivity of the original fine Wilson law.

## 2. From surface area to the covariance

Take any smooth invariant $F$ with $|F|\le1$ and median $a$. For $G=(F-a)_+$ or $G=(a-F)_+$ put $v=\int G^2\,d\nu$. The positive set has probability at most half. Almost every positive level of $G^2$ has smooth boundary by Sard's theorem. Write $H_*$ for the right side of (1). Coarea and Cauchy–Schwarz give
$$
   H_*(v-4\tau)\le
      \int_0^4\nu^+(\{G^2>t\})\,dt
        =2\int G|\nabla G|\,d\nu\le 2\sqrt{v\int|\nabla G|^2\,d\nu}.
$$
The loss uses that the omitted probabilities in the integral are below $\tau$. For $v\ge4\tau$ square and use $(v-4\tau)^2/v\ge v-8\tau$. The same resulting lower bound is trivial for $v<4\tau$. Add the two parts to obtain
$$
       \int|\nabla F|^2\,d\nu\ge
                   \frac{H_*^2}{4}(\operatorname{Var} F-16\tau).   \tag{2}
$$
The heat semigroup preserves all the required invariances by the weighted Dirichlet form. It preserves the interval $[-1,1]$ as well. Thus (2) applies to $F=S_v f,S_v g$ from [the recovered tests](WILSON_LANGEVIN_PROPAGATION.md#4-arbitrary-decisions-of-the-fine-fields). The derivative of variance is minus twice the energy. With $\theta=16u/r$ and $t=2u/(A\theta^2)$,
$$
     \operatorname{Var}(S_{t/2} f)
                  \le e^{-H_*^2 t/4}+16\tau\le17e^{-u}
$$
since $H_*^2t/4=(9/8)u$. This also holds for $g$.

By [propagation (3)](WILSON_LANGEVIN_PROPAGATION.md#1-hypotheses-and-bound) and posterior recovery,
$$
                 D_{s/4}\le25e^{-u}+C r^{-10}\le d_j^2.           \tag{3}
$$
Here $D_{s/4}$ uses independent center invariance on the four fine cuts in the ordinary law. Choose $P_*D_h$ large enough for the error term to be at most $d_j^2/2$, for $u\le\log r$, and for $\theta R\le1$ throughout the list. This is possible by $r\ge2^{j-1}P_* D_h$ and $b\le C\log(2r)$ with the uniform calendar controls. Equation (3) gives [the sparse neutral implication](WILSON_NEUTRAL_CUBE_GRID.md). One can also impose (1) only for the regular level sets in the above proof and their complements of admissible mass.

## 3. Passing to one macroscopic density per box

Fix the tested $P,h$ before refining. The mixture law in [the first hypothesis](WILSON_LANGEVIN_PROPAGATION.md#1-hypotheses-and-bound) is parametrized by predictor vectors and concentrations in a compact set of finite dimension. Extract their weak limit. The output densities and every fixed order of their derivatives converge uniformly on the product of spheres since the component densities and all these derivatives are jointly continuous on a compact set. The limiting density is strictly positive. In particular we have uniform density ratios $1+o(1)$ on this fixed manifold. No bound on the rate, uniform in $P$, is needed.

Suppose (1) for the resulting limiting $\nu$. It gives (2) there for **all** bounded smooth invariant functions. For any such function, possibly changing with the fine spacing, both the variance and energy comparisons follow by integrating nonnegative functions. For the variance use its expression as the infimum over constants of the integral of the squared difference. Thus along this subsequence we may use $(1-o(1))H_*^2/4$ instead of $H_*^2/4$ and $17\tau$ instead of $16\tau$ in (2) at the finite cutoff. The factor $9/8$ leaves strict slack, and $26e^{-u}+Cr^{-10}\le d_j^2$. The proof of (3) passes unchanged with that bound. This use of the limiting isoperimetric estimate requires no convergence of boundaries chosen at different cutoffs.

In particular, a failure of the selected gap under the other assumptions forces **some** listed box at which every such limiting density admits an invariant set of appreciable mass with smaller normalized surface area than (1). This is a geometric alternative, without a choice of an effective transfer operator on the blocked links.

## 4. A fine-grid variant and its limitation

If the inputs are just ordinary Wilson tori without blocking, the off-diagonal Hessian blocks involving one link have norm at most the bare coefficient $\beta>0$ and are supported on at most 18 other links. This follows by differentiating each incident plaquette at two distinct links using unit quaternion tangents. Their time distances are at most one. In the propagation identity use $A=72\beta$, with no far error, $\theta=8u/s\le1$, distance $s/4$, $t=2u/(A\theta^2)$. The propagation term is at most $4e^{-u}$. No initial derivative bound is needed in the homogeneous argument. One can first use smooth invariant tests on cuts and approximate any bounded one in $L^2$ by smoothing on its own cut variables with the product heat kernel, which preserves the invariances and the range.

On the **fine** product manifold, a sufficient surface area ratio in (1) is now $12\sqrt{72\beta}\,u/s$. The variance exponent is again $9u/8$. The same inequality with $\tau$ and these ratios along a mesh subsequence gives the covariance input with no history assumptions. In this variant passing to the fine limit asks for a lower bound on a sequence of different manifolds with changing $\beta$. In particular the scaling of [Langevin time](WILSON_LANGEVIN_TIME.md) can present a serious obstacle. The fixed output version avoids this scaling requirement but still needs the open isoperimetric bound on the true output law.
