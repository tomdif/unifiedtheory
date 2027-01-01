# The Wilson density in transverse log coordinates in a rooted open chart

29 December 2026 · Proof for review · [Scales](WILSON_COMPACT_GAUSSIAN_FLOW.md) · [Local expansion](WILSON_SHORT_GHOST_CYCLES.md)

## 1. Coordinates

Use an open cube $P$ of side $L$ with all internal links and plaquettes. Use $D$ for the gradient (head minus tail), $d$ for the curl, $J=(D^*D)^\dagger D^*$, and $S z$ for the endpoint sum $z_y+z_{y+\mu}$ on a positive link $e=(y,\mu)$. Write $g=B^{-1}=b^{-1/2}$. Use the rooted small [Coulomb gauge](WILSON_CHART_ASSEMBLY.md) on the links of the cube, writing
$$
           U_{yz}=h_y^{-1}\exp(g a_{yz})h_z,\qquad
                  D^*a=0,\quad h_o=1 .
$$
The logs are imaginary quaternions with Euclidean coordinates. Use a smooth cutoff as in [the chart derivative](WILSON_LARGE_FRAME_DERIVATIVE.md#3-raw-derivatives-on-the-large-chart). We work where the two sup norms of $a$ and $T^*a$ are at most a constant times $B^\epsilon$, with $T=d^*\Delta_2^{-1}$. Here $\epsilon$ can be any sufficiently small fixed positive number on the [improved size range](WILSON_SUPERLINEAR_LOG_ROWS.md#2-reusing-the-improved-scale-in-the-chart), by that estimate and the analogous link estimates at smaller sides. The cutoff can be made one outside events with probability smaller than each fixed inverse power. The sides considered are polynomial in $B$, and $g B^\epsilon\log(2L)=o(1)$.

For one link put
$$
 A w=g a_e\times w,\qquad H=I+\alpha(|g a_e|)A^2,\qquad
              \alpha(r)=(1-r\cot r)/r^2,\quad\alpha(0)=1/3 .
$$
Use $R$ for the exponential derivative in the convention $\dot U U^{-1}=g R\dot a$ at $U=\exp(g a_e)$. Thus $R^{-1}=H-A$ and $R^{-1}\operatorname{Ad}_U=H+A$ by the [one-link derivative](WILSON_LARGE_FRAME_DERIVATIVE.md#1-exact-first-differential), with
$$
                 \det R=(\sin |g a_e|/|g a_e|)^2 .
$$
Write
$$
                Q(a)=A S+(H-I)D
$$
as a map from vertex to link arrays. An infinitesimal frame change at speed $g z$ in moving coordinates adds $\operatorname{Ad}_U z_{\rm head}-z_{\rm tail}$ in the left multiplication variable, hence $(D+Q(a))z$ after applying $R^{-1}$.

## 2. Volume element

Relative to Euclidean volume on $\ker D^*$ and probability Haar coordinates on the unrooted vertex slots, product Haar on the internal links therefore has density, up to a field-independent constant,
$$
                    \prod_e\det R_e\ \det(I+J Q(a)).                \tag{1}
$$
Here the last determinant acts on mean-zero vertex colors. To verify it, first factor off the exponential derivatives and the rotations of the moving bases, ignoring constant scale factors. Project the vertex columns onto the orthogonal complement of the log directions by $D J$. In gradient coordinates the vertex matrix is $J(D+Q)$. A constant vertex vector is killed by this map since $D^*a=0$ and the $S$ term against a constant has divergence zero. Thus the change from root-zero to mean-zero coordinates has a constant Jacobian. In the latter coordinates the matrix is $I+J Q$. The identity component fixes the sign because the perturbation has norm less than one in the gradient sup norm. Indeed the [primitive product rule](WILSON_PRIMITIVE_GAUGE.md#1-a-product-rule-on-an-open-cube) yields
$$
             J Q=J\Lambda D,\qquad
      |\Lambda_{ek}|\le C g B^\epsilon{\bf1}_{|e-k|\le C}             \tag{2}
$$
on the stated cutoff. The row sum of $D J$ is $O(\log(2L))$. The rooted section is unique on the entire cutoff, so the local determinant computes the measure without a multiplicity depending on $a$.

## 3. Exact internal integration by parts

Define the interaction in the chart by
$$
 \mathcal I_0(a)=\sum_{f\subset P}
         \left\{g^{-2}(1-\operatorname{Re}U_f(a))-\tfrac12|(da)_f|^2\right\}
        -\sum_{e\subset P}\log\det R_e-\log\det(I+JQ(a)).             \tag{3}
$$
Here $U_f(a)$ is the ordered product of the four exponentials with orientations. For purposes of differentiation use the displayed formula also along ambient link coordinates near a point of the slice, taking the determinant on mean-zero vertices. No assertion about the density off the slice is needed. Let $F^{\rm ex}=\nabla_a\mathcal I_0$ denote this ambient derivative. Throughout this calculation $F^{\rm ex}$ refers to the interaction force, with no free quadratic part.

Let $v$ be a deterministic divergence-free link vector supported a layer away from the walls. For a polynomial $W(a)$ with polynomially bounded coefficients and a fixed number of derivatives and factors, and information $\mathcal E$ supported on raw links outside $P$, we have
$$
 \mathbb E\!\left[
      \big(\langle v,d^*d a+F^{\rm ex}\rangle W-\partial_v W\big)
                                     \,\middle|\,\mathcal E\right]
                          =O_p(B^{-\infty}).                         \tag{4}
$$
Here and below the identity has the smooth cutoff on the differentiated chart, and an arbitrary fixed power saving can be taken in its error. Velocities may have polynomially bounded size. To see (4), hold the $h$ coordinates and outside links fixed and differentiate the integral in direction $v$ on the linear slice. Plaquettes reaching outside do not change, since the support of $v$ is interior. Apply (1) to the remaining density. The cutoff derivative contributes negligibly by conditional Jensen and the probability of its support. The force itself is polynomially bounded on that support by (2) and the determinant derivative. This also works under the finite-region conditional density of a whole-lattice Gibbs law. One can condition first on all external links and then on the requested information.

In using (4) one can include extra independent Gaussian variables in the test, and polynomially many summands of fixed degree and polynomial coefficient size. All errors still obey the convention of (4). In particular the direction can be any column of $\dot C_t$ of [the shell construction](WILSON_SMOOTH_LINK_SHELLS.md#1-filters) with its full support interior. On that support the free term contracted with this column equals the corresponding component of $-\dot M_t a$. Indeed $\dot C_t d^*d=-\dot M_t P$ in the infinite symbol, and $D^*a=0$. One may extend $a$ by zero to the full lattice since the open divergence is zero also at the wall vertices.

