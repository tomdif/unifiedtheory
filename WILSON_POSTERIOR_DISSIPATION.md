# Transporting a squared update generator through a posterior map

27 December 2026 (New York) · Conditional proof for review · [Variance comparison](WILSON_BOX_PREDICTION_SANDWICH.md) · [Increasing radii](WILSON_INCREASING_BOXES.md) · [Mass application](WILSON_PADDED_CUBE_CRITERION.md)

## 1. Adding independent variables preserves the coefficient

Let $Y$ be any spatially indexed random field, possibly restricted to a **finite patch**. Take a list of $m$ update regions $B_i$ there. Write $D_i$ for identity minus conditioning on the remaining patch, and $K=\sum_i D_i$. Suppose on all real $|f|\le1$,
$$
              \|Kf\|^2\ge\gamma\langle f,Kf\rangle-\epsilon,
                   \qquad 0<\gamma\le1 .                            \tag{1}
$$
Add any finite number of independent uniform variables at prescribed locations, also independent of $Y$, updating all coordinates located inside each $B_i$ at the same time. Then (1) continues to hold with **the same** $\gamma,\epsilon$.

Indeed decompose orthogonally by the product means of the uniforms inside the union and their complements. This decomposes the space into invariant subspaces for the augmented projections. On the subspace with at least one active uniform coordinate, some $D_i$ acts as the identity, so $K\ge1$ there, giving $K^2\ge K$. More precisely the active subset is specified in each subspace, so one such $i$ can be chosen throughout it. On the remaining subspace first average out all the uniforms in the union. This preserves the sup bound. Apply (1) with the exterior uniforms as parameters and integrate. No bound on the individual nonconstant components of the orthogonal decomposition is needed.

## 2. From a squared norm on one grid to the other

Use the laws and radius $\delta$ in [the two-direction construction](WILSON_REVERSIBLE_POSTERIOR_MAP.md). Take each $B_i$ a cube and $B_i^\pm$ the two radius changes by $2\delta$. On the fine field $U_N$ let $D_i^\pm$ be the corresponding residual projections, conditioning on the full exterior. Use a bounded patch containing the union of all $B_i^+$, their exterior plaquette collar, and any other support needed for a local fine reading $f$. On $Y=U_h$ use that patch enlarged further by at least $2\delta$ and updates on the $B_i$. The patch can be larger still. Assume (1) on this **patch marginal**, with no conditioning on remote data.

Write $K^+=\sum_i D_i^+$. Define
$$
        \Delta_i(f)=\|D_i^+f\|^2-\|D_i^-f\|^2
                       =\|(D_i^+-D_i^-)f\|^2 .
$$
The projections are nested, giving the identity. For $|f|\le1$ and $\eta$ the TV error in [the comparison](WILSON_BOX_PREDICTION_SANDWICH.md) for the enlarged common region, one has
$$
  \boxed{\displaystyle
        \|K^+ f\|^2\ge\gamma\langle f,K^+ f\rangle-\epsilon
                          - C_m\sqrt{\eta+\sum_i\Delta_i(f)} .}      \tag{2}
$$
Here one can take $C_m=32(m+1)^2$.

For the proof use $f'=f(\Psi_N(Y,\omega))$ under the independent uniform law of experiment $\mathsf A$. It reads only the enlarged patch. Give it the augmented residuals $\widetilde D_i$ on that patch. The two-sided result (1) of [the comparison](WILSON_BOX_PREDICTION_SANDWICH.md#1-enlargement-in-the-two-directions) holds for these restricted projections. The upper bound uses the simulated true predictor, whose finite reads are all included in the patch. The lower bound even holds when all the other exterior data are supplied to the predictor.

The functions $p_i=f-D_i^+ f$ are the true exterior predictors. $p_i(\Psi_N)$ uses only auxiliary variables outside $B_i$. Orthogonality of conditional expectation and both sides of the comparison give
$$
 \begin{aligned}
 \|\widetilde D_i f'-(D_i^+ f)(\Psi_N)\|^2_{\mathsf A}
      &=\|f'-p_i(\Psi_N)\|^2_{\mathsf A}
                                -\|\widetilde D_i f'\|^2_{\mathsf A}\\
      &\le\|D_i^+ f\|^2+4\eta-\|D_i^- f\|^2+4\eta\\
      &=\Delta_i(f)+8\eta .
 \end{aligned}
$$
In particular the vectors inside the squared sum agree in norm up to the square-root error. The summed vectors on the auxiliary space have norms at most $2m$ each. Replacing the squared norm of $(K^+ f)(\Psi_N)$ by its true value costs at most $4m^2\eta$. For the right side of (1) the conditional energies are at least $\sum_i\|D_i^+ f\|^2-\sum_i\Delta_i(f)-4m\eta$. Apply (1) on the augmented space from §1 and use $\eta\le1$, $\Delta_i(f)\le1$. This gives (2) with the stated constant.

For an arbitrary global $f$ use [the exterior substitution](WILSON_LOCAL_CUBE_CRITERION.md#2-boundary-readings-and-two-updates) on the union of $B_i^+$ and its one-plaquette collar. The common exterior is generated using a single independent seed from this collar. All the $D_i^\pm$ at once are preserved by the substitution because none changes this exterior or collar. Apply (2) to each fixed seed and integrate, using concavity of square root on the error. This proves (2) with the very same terms on global readings. For $|f|\le H$, apply to $f/H$ when $H>0$ and scale by $H^2$.

The last term in (2) cannot simply be dropped using the small width of the collar. A bounded test may read only a link in that collar. [The increasing-box argument](WILSON_INCREASING_BOXES.md) treats this term on the particular trajectories used in the mass implication.
