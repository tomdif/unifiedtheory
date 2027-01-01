# Changing frames after taking a smoothed curl

29 December 2026 · Deterministic argument · [Overlap](WILSON_OVERLAP_ROTATION.md) · [Products](WILSON_BEYOND_ROOT_PRODUCTS.md)

## 1. Estimate

Take overlapping Coulomb sections on open boxes as in [the overlap estimate](WILSON_OVERLAP_ROTATION.md#1-the-estimate). Let the intersection be of bounded aspect and side a sufficiently large fixed multiple of $r\ge1$. One box may be much larger. Suppose the logs $a,a'$ are **scaled** by $1/g$, with
$$
   a=d^*\Theta,\quad a'=d^*\Theta',\qquad
     \|a\|_\infty+\|a'\|_\infty+\|\Theta\|_\infty+
                   \|\Theta'\|_\infty\le A,\quad g A\log(2r)\le c .
$$
Let $M$ be a scalar convolution kernel on each direction supported within distance $C r$, with differences of orders $j=0,1,2$ bounded by $C r^{-4-j}$. Use the same kernel on links and faces. At a tested face $f$ all these stencils and a fixed fractional margin must lie inside the intersection. For $R_0$ the adjoint of the transition at its base,
$$
    \boxed{\displaystyle
      r^2 |(d M a')_f-R_0(d M a)_f|\le C g A^2 .}                  \tag{1}
$$
Only fixed geometry constants enter. The finite filter $M_{\log_2 r}$ of [the shell calculation](WILSON_SMOOTH_LINK_SHELLS.md#2-bounds) meets these hypotheses.

## 2. Three parts of the change

Let $h_y e^{g a_e}=e^{g a'_e}h_z$ for $e=yz$ in the overlap. On the margins at issue [the transition bound (2)](WILSON_OVERLAP_ROTATION.md#1-the-estimate) gives $|h_z-h_y|\le C g A/r$. Thus for $O_y=\operatorname{Ad}_{h_y}$, $|D O|\le C g A/r$ and $|O_y-R_0|\le C g A$ throughout the stencils. Let $v_e=g^{-1}\log(h_y h_z^{-1})$. Then
$$
       a'_e=O_y a_e+v_e+E_e,\quad |v_e|\le C A/r,\qquad
                              |E_e|\le C g A^2/r .                  \tag{2}
$$
Indeed $\log(e^X e^Y)-X-Y$ is bounded by $C|X||Y|$ on a fixed neighborhood, by the mixed derivative bound and vanishing on either axis. The last term in (2) therefore costs $C g A^2/r^2$ after $d M$ by the first-difference row sum.

The links $e^{g v_e}$ are flat, since their product on each face telescopes. The four-factor log at identity yields $|(dv)_i|\le C g A^2/r^2$. Hence $d M v=M d v$ has the desired bound.

For the remaining difference apply [the open product rule (1)](WILSON_PRIMITIVE_GAUGE.md#1-a-product-rule-on-an-open-cube) on the initial box, using only the required incidences. We obtain
$$
           (O-R_0)a=d^*((O-R_0)\Theta)+E',\qquad
                             |E'|\le C g A^2/r.
$$
The two-form has size at most $C g A^2$. When applying $d M$, the adjoint curl moves a second difference onto $M$, giving $C g A^2/r^2$ by the second-difference row sum. The error costs the same by the first-difference sum. This proves (1).

If the overlap and the room required by the kernel are larger, it suffices to have an interior region of diameter $O(r)$ containing the stencils, with the transition difference bound $C g A/r$ there. In the [large-chart application](WILSON_SUPERLINEAR_LOG_ROWS.md#2-reusing-the-improved-scale-in-the-chart) take $A=C B^\epsilon$ for any fixed sufficiently small $\epsilon>0$. The bound holds off events with arbitrarily small inverse-power probability. It applies to squared norms after arbitrary rerooting, since $R_0$ is orthogonal.

## 3. Obtaining all smaller charts from a large chart

Here is a deterministic restriction argument to use when only the large chart has been constructed. Suppose on the initial box
$$
                  u=d^*\Psi,\qquad
                \|u\|_\infty+\|\Psi\|_\infty\le t,
$$
in unscaled variables. On any smaller cube of side $n\ge2$ restrict the link logs. They have the form $d^*\Psi_{\rm in}+b$ there, with $b$ supported in the one-layer boundary, $|b|\le C t$, by the missing face incidences. All subsequent operators use the smaller cube. Write $\lambda=\log(2n)$ and $\rho(e)$ for one plus distance to the boundary. If $t\lambda^3$ is sufficiently small, there is a rooted small Coulomb representative on this smaller cube with unscaled sup norms of logs and canonical primitive at most $C\lambda^2 t$.

Indeed use the transformation $\exp(\zeta)$ in [the correction proof](WILSON_PRIMITIVE_GAUGE.md#3-removing-an-approximately-transverse-error) on mean-zero vertex logs, now in norm
$$
                N(\zeta)=\sup_e\rho(e)|D\zeta_e|.
$$
We have $\|\zeta\|_\infty\le C\lambda N(\zeta)$ by connecting vertices to the center. One can move each coordinate towards its central value in rounds, taking at most four steps in a round until the vertex is central. In round $j$ all remaining distances from the walls are at least a constant times $\min(j,n)$ up to bounded shifts. Thus the reciprocal distances sum to $O(\lambda)$. The transformed link logarithm is
$$
        d^*(O(\zeta)\Psi_{\rm in})-D\zeta+
                               O(\zeta)b+R(\zeta)+N_1(\zeta),
$$
where $O_y(\zeta)=\operatorname{Ad}_{\exp\zeta_y}$, $R$ is the product-rule error, and $N_1$ the Taylor remainder from that proof. On $N(\zeta)\le A_0 t$ with fixed $A_0$ and $\delta=N(\zeta-\tilde\zeta)$ we have
$$
 \begin{aligned}
  |R_e|+|(N_1)_e| &\le C_{A_0}\lambda t^2/\rho(e),\\
  |\Delta_\zeta R_e|+|\Delta_\zeta(N_1)_e|
             &\le C_{A_0}\lambda t\,\delta/\rho(e),\\
  |\Delta_\zeta(O b)_e|&\le C\lambda t\,\delta\,{\bf1}_{\rm boundary}.
 \end{aligned}
$$
Here $\Delta_\zeta$ means difference between the two arguments. For the first two lines use the bounded incidence product rule and the fact that $N_1$ vanishes at zero gradient, with gradient derivative bounded by $C(t+\|\zeta\|_\infty)$ and joint shift derivative bounded by $C|D\zeta_e|$. Neighboring $\rho$'s are comparable.

The map $\zeta\mapsto J(O b+R+N_1)$ now has norm at zero at most $C t$ and Lipschitz constant at most $C_{A_0}\lambda^2 t$ in this norm, by [the boundary sums (3)](WILSON_OVERLAP_ROTATION.md#2-boundary-kernels-on-the-intersection) for $D J$. Choose $A_0$ sufficiently large and then $t\lambda^3$ small. The map contracts its ball and its fixed point gives transversality. For the transformed primitive use $T^*D=0$, the logarithmic absolute row sum of $T^*d^*$, and those same boundary sums for $T^*$ with kernel $K_3$. The result costs $C_{A_0}(\lambda t+\lambda^3 t^2)\le C'_{A_0}\lambda^2 t$. The transformed logs are $O(t)$. Uniqueness upon rooting follows from [the small primitive argument](WILSON_PRIMITIVE_GAUGE.md#2-uniqueness-without-diameter-times-the-link-norm), and rerooting only conjugates the link logs.

In particular in a large chart of side comparable to $S=B^{51/50}$ satisfying [the improved sup bounds](WILSON_SUPERLINEAR_LOG_ROWS.md#2-reusing-the-improved-scale-in-the-chart), all the smaller rooted charts have both scaled sup norms at most $B^\epsilon$ off a negligible event for any fixed $\epsilon>0$. Use the large bound at exponent $\epsilon/2$ first. The smaller representatives on the event depend just on their own cube by uniqueness. The cutoffs and derivatives in them are consequently valid for conditional integration. The conclusion uses a single large chart for the probability estimate.

