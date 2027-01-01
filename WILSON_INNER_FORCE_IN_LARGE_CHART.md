# A compact force supported well inside a much larger gauge section

29 December 2026 · Proof for review · [Chart](WILSON_CHART_ASSEMBLY.md) · [Curvature](WILSON_SUPERLINEAR_CURVATURE.md)

## 1. Scales

Use the ordinary isotropic four-dimensional $SU(2)$ Wilson law with $b=B^2$, $g=B^{-1}$ as in [the chart construction](WILSON_CHART_ASSEMBLY.md#1-size-and-assertion). Here take
$$
 \delta=1/25,\quad \epsilon=\delta/500,\quad
 s=\lfloor B^{99/100}\rfloor,\quad
  13s\le L\le C B^{51/50},\quad
  \ell=\log(2B),\quad m=B^{1/20},\quad \theta=B^{-2/5}.             \tag{1}
$$
All large cubes are of sides comparable to $L$, with room for fixed enlargements inside the periodic volume as there. For clarity $m$ is just a slack factor in this note, unrelated to mass. In [the chart formulas](WILSON_CHART_ASSEMBLY.md#3-applying-the-joining-lemma) $M\le C B^{3/100}$, hence $\ell^C M B^\epsilon=O(m)$ for any fixed logarithmic power. From [the local tests](WILSON_LONG_PATCH_MOMENTS.md#1-statement) we may use on every box of radius $1\le t\le C s$
$$
      F(w)=O_p(t^{-2}),\qquad a(w)=O_p(m/t),\qquad
       \sum_l w_l\,a_l\times a_{j(l)}=O_p(m/t)                     \tag{2}
$$
for deterministic $|w_l|\le C t^{-4}$. The bounds apply to empty extension at the walls. All logs and faces have bounded individual moments. Use $D_e$ for a raw left derivative scaled by $g$ and $\delta_D$ for the adjoint of this gradient.

Every coordinate path of the kind in [the long segment estimate](WILSON_LONG_SEGMENT_PRODUCTS.md#1-result) and every subpath has product $1+O_p(\theta)$ inside the large frame. Indeed $g L/\sqrt s=O(B^{-19/40})$. Also for two large frames rooted at the same vertex, their relative rotations $P_i$ in the intersection satisfy $I-P_i=O_p(\theta)$ by a path comparison in their intersection. The roots and paths are chosen deterministically. On the cutoffs the individual derivative estimates are [the large-frame bounds (5)](WILSON_LARGE_FRAME_DERIVATIVE.md#3-raw-derivatives-on-the-large-chart), with their $O_p$ convention and the separate absolute $K_3$ bound for the frame generator. All sums in what follows use the smooth chart cutoffs, with negligible errors as explained there.

## 2. Local versions of the adjoints

Let a fixed box of diameter $C s$ have room for fixed multiples of $s$ in a working patch $P$ of side $O(L)$. At its faces we have
$$
 \begin{aligned}
  u\cdot F_i&=\delta_D(\beta_{i,s_0} r^{-1}u)+O_p(g),\\
  u\cdot F_i&=\delta_D V_{i,u}+O_{p,\ell}(m s^{-2}),\\
  V_{i,u}(e)&= r_e^{-1}(v^{i,u}_e+g w^{i,u}_e),\quad
  v^{i,u}_e=\beta_{i,R}(e)u,\quad
  w^{i,u}_e=\sum_k c_{ik}\beta_{k,R'}(e)(u\times A_k).             \tag{3}
 \end{aligned}
$$
Here $s_0$ is a small fixed dyadic fraction of $\sqrt B$ up to factors of two and $R,R'$ are successively smaller **fixed fractions of $s$**. The coefficients and types are those of [the comparable force formula](WILSON_COMPARABLE_FORCE.md#1-formula). All insertion coordinates and all logs entering the moving velocity are in a fixed enlarged box $Q$ of side $O(s)$ within $P$. The rotations themselves need the whole working patch. The coefficient bounds
$$
 \begin{aligned}
 |v_e^{i,u}|&\le C K_3(i,e),&
 |(dv^{i,u})_j|&\le C K_4(i,j),\\
 |w^{i,u}_e|_{\rm coef}&\le C K_2(i,e),&
 |(dw^{i,u})_j|_{\rm coef}&\le C\ell K_3(i,j)
 \end{aligned}                                                       \tag{4}
$$
use sums of absolute coefficients in front of the log entries. Each individual two-kernel coefficient with log at $k$ is bounded by $C K_3(i,k)K_3(k,e)$, with bounded offsets.

We detail the localization because $g L$ need not be small.

* The compact curl and cube identities are unchanged. In [the short stencil proof](WILSON_COULOMB_FORCE_SQUARE.md#2-local-estimates-and-the-initial-error) the initial terminal at $s_0$ already costs $C_p s_0^{-2}$ by (2), so the initial error $O_p(s_0^{-1})$ follows directly. Improve the quadratic term as in §4 there. The fixed derivative input $e$ ranges over the short stencils, and $\sum K_3(o,e)\le C s_0$ there even for a distant root. All the other absolute product sums are bounded as before with $\ell=O(\log(2s_0))$. This gives the first line of (3).
* [The reordered sums (1)](WILSON_REORDERED_CUBIC.md#1-statements-and-derivative-bounds) hold in $Q$ with $A_q$ replaced by $C_q m$, since the signed tests on that box obey (2). In particular the third sum costs $O_{p,\ell}(m)$. The derivative input in each moment proof is again in $Q$, and all occurrences of the side in the sums (2)–(5) there are now $O(s)$, including the absolute sum of $K_3$ around an arbitrary root when restricted to $Q$. The logarithm from a convolution over the full chart is still $O(\ell)$.
* For the expansion of the gauge derivative to first order in $g$, [the moving formula (2)–(4)](WILSON_SECOND_FORCE_TAIL.md#2-linear-part-of-the-derivative-error) uses $|\zeta_y(j,u)|\le C K_3(y,j)$ and $\|\zeta_y-J(y,j)u\|_p\le C_p g K_2(y,j)$, both available in (5) of the large-frame calculation. The Taylor estimates and absolute convolutions then hold on $P$ with $\lambda=O(\ell)$. In [the proof of the comparable force](WILSON_COMPARABLE_FORCE.md#2-one-expansion-before-the-product-rule) the non-root linear sums in the divergence and differentiated multiplier have coefficient at a log $k$ bounded by
$$
 C\sum_{l\in Q} K_3(i,l) K_6(l,k).
$$
For $k$ in a fixed enlargement of $Q$ use (2) dyadically with the bound $C K_3(i,k)$. For $k$ farther away sum absolutely, at cost $C s\cdot s^{-2}$, using individual log moments. The root terms cost bounded absolute sums by $K_2*K_3$. Thus no unrestricted signed test at scale $L$ has been assumed. The divergence error before the compact sum costs $O_p(g^3)$ by the same bounded $K_3*K_2$ convolution.
* Finally apply the comparable force expansion with both radii comparable to $s$ and use $g s\le1$, (2) and the preceding bounds. The terminal costs $O_p(s^{-2})$, the inner terminal $O_p(g/s)$ and the remaining errors $O_{p,\ell}(g^2 m)$. This proves (3). The coefficient estimates in (4) are the original compact kernel estimates.

In (3) $Q$ may be enlarged further by any fixed factor needed for subsidiary stencils. It labels where the velocity is nonzero, without restricting the gauges to this smaller set.

