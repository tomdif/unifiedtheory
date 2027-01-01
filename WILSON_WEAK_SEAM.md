# The nearly open seam on a compact Wilson lattice

24 December 2026 AST · Proof for review · [Route D Wave 46](mass_gap_swarm_20261221/route_d_rg_bridge/WAVE46_LANGEVIN_71_AND_PARITY_HK_ECOVER.md) · [Seam criterion](WILSON_SEAM_CHARGE.md) · [Verifier](scripts/wilson_weak_seam.py) · [Numerical bounds](data/wilson_weak_seam.json) · [Lean](UnifiedTheory/Audit/WilsonWeakSeam.lean)

## 1. Result and interpretation

Consider the [two-seam experiment](WILSON_SCALAR_FLOW.md#4-only-the-symmetric-sum-of-two-seam-energies) on $2L\times(4L)^3$. Put $V=(4L)^3$, $L\ge 2$, $b>0$ and $g=bs$ for the temporal plaquette coefficient on both seams. Write $H_0,H_1$ for the two **unscaled** sums including $b$, $X_s=H_0+H_1-\mathbb E_s(H_0+H_1)$, $C_s=\operatorname{Cov}_s(H_0,H_1)$. Write $E_s$ for the scalar diffusion spectral projection on $(0,\lambda)$, in the full weighted space. Use unit length metrics on $SU(2)=S^3$ and on $U(1)=S^1$ and normalized real plaquette trace (cosine on the circle).

For either compact group, there is an explicit function $D_d(g_*)$, $0<g_*\le1/32$, where $d=4,2$ respectively, with
$$
    D_4(0+)=3/16,\qquad D_2(0+)=3/2 .
$$
For $0\le s\le s_*=g_*/b\le1$ and $D=D_d(g_*)$,
$$
 \boxed{\quad 0\le C_s\le b^2 V^2 D^2 (bs)^6,\qquad
       \int_0^{s_*}\sqrt{C_s}\,ds\le VDg_*^4/4 .\quad}                        \tag{1}
$$
No spectral estimate on the rest of the volume is needed for (1). The upper bound on the absolute covariance uses only independence of the seams after fixing the other variables.

There is also a direct bound on the integrated low spectral weight. Set
$$
 \kappa=
 \begin{cases}
  3-6g_* & (d=4),\\
  e^{-12g_*}-6g_* & (d=2),
 \end{cases}\quad
 p=\sqrt{24/\kappa},\qquad
 A=2VD,\quad
 B_1=\sqrt{72V/\kappa}\,\frac{p(1+pg_*/\sqrt{\kappa})\sqrt\lambda}
                               {\kappa-\lambda}.
$$
If $0<\lambda<\kappa$, then
$$
 \boxed{\quad
 \int_0^{s_*}\|E_s X_s\|^2\,ds
   \le b\left(\frac{A^2g_*^7}{7}+
           \frac{2AB_1 g_*^5}{5}+\frac{B_1^2g_*^3}{3}\right).\quad}             \tag{2}
$$
In particular at fixed $b$ and $\lambda=O(b(\log L/L)^2)$, **every** interval $0\le s\le c/L$ with fixed $c>0$ contributes $O(1/L)$ to the speed integral and $O(1/L)$ to the squared low-mode integral. Both still vanish for $b$ growing like $\log L$. More generally at fixed $b$ the speed integral tends to zero for $g_*=o(L^{-3/4})$, and (2) vanishes for $g_*=o(L^{-6/7})$. The first statement permits a longer interval because it bounds a different quantity.

This addresses the noncompact photon calculation of Wave 46. A jump of unbounded Gaussian coordinates can produce a large response at $s\sim 1/L$. Direct extrapolation of that mechanism to a compact Wilson lattice misses the gauge integration of the temporal links. Even for compact $U(1)$ the indicated layer cannot supply a positive limiting weight. This makes **no assertion** about the total response from larger strengths or about a mass in compact $U(1)$. The same cancellation for $SU(2)$ removes part of a sufficient test for a Wilson gap. It does not prove that test on the remaining interval.

## 2. Integrating a single seam

Fix all variables except the temporal links $u_v$ crossing one seam. These are unit vectors in $\mathbb R^d$. Each spatial edge $e=(v,w)$ produces one interaction $g u_v^\top O_e u_w$, for an orthogonal matrix determined by the two spatial slices. This follows by multiplying on the left and right by fixed unit quaternions or phases, and taking the real inner product. Reversal transposes the matrix. The following bound holds for **arbitrary** such orthogonal matrices.

Let $Z_d(g)=\int \exp(g u^\top v)\,dv$ for one fixed unit $u$, with probability area. Divide each edge kernel by $Z_d(g)$, writing
$$
 k_e=\exp(g u_v^\top O_e u_w)/Z_d(g),\qquad F_e=k_e-1,\qquad
 Z_{\mathcal E}=\int\prod_{e\in\mathcal E} k_e\prod_v du_v .
$$
Integration over either endpoint kills $F_e$ and $\partial_g F_e$. For the full spatial graph $\mathcal E$ our central claim is
$$
                  |\partial_g\log Z_{\mathcal E}|\le V D_d(g_*) g^3.          \tag{3}
$$
The conditional expectation of the original seam reading is
$b(3V\partial_g\log Z_d+\partial_g\log Z_{\mathcal E})$. The first term is deterministic. On the two opposite seams, the conditional spin families are independent given the exterior. Thus the covariance reduces to the covariance of the two conditional expectations, each of variance at most $b^2 V^2 D^2 g^6$ by (3). Its sign follows from the normalized transfer derivative, [equation (8) of the scalar note](WILSON_SCALAR_FLOW.md#4-only-the-symmetric-sum-of-two-seam-energies). Integration proves (1).

### Exact marked component identity

Expand the finite product as $\prod(1+F_e)$ and differentiate, marking one occupied edge. Group by the connected edge component $G$ containing that edge. Put $n=|G|$, let $U$ be its vertex set, and let $I(U)$ consist of all edges of the original graph incident to at least one vertex in $U$. If $w_G=\int\prod_{e\in G} F_e$, then
$$
       \partial_g\log Z_{\mathcal E}
           =\sum_{G\ \mathrm{connected},\ G\ne\varnothing}
                   w'_G\,\frac{Z_{\mathcal E\setminus I(U)}}{Z_{\mathcal E}}.   \tag{4}
$$
In fact the remaining factors have disjoint variables and sum back to the indicated partition. Every term with a degree-one vertex vanishes identically, including when the differentiated edge touches that vertex. Hence $|U|\le n$. The spatial graph is simple and bipartite and the first surviving component has at least four edges.

For fixed spins off $U$, integrate the incident factors against product Haar on $U$. The sum of the bare bilinear forms has mean zero, so Jensen gives an integral at least $Z_d(g)^{-|I(U)|}$. In particular
$$
          \frac{Z_{\mathcal E\setminus I(U)}}{Z_{\mathcal E}}
           \le Z_d(g)^{6n}\le \exp(3ng^2/d).                                \tag{5}
$$
For the last inequality use the series $Z_d(g)=\sum_{j\ge0}(g^2/4)^j/(j!(d/2)_j)$, with rising factorial, bounded by $\exp(g^2/(2d))$. This step avoids a loss exponential in the total cut volume.

### Simple cycles

On a single edge with $O=I$, the nonconstant eigenvalues of $k$ on the sphere are
$$
       m_j(g)=I_{\nu+j}(g)/I_\nu(g),\qquad \nu=d/2-1,\quad j\ge1,
$$
with multiplicity $(j+1)^2$ for $d=4$ and 2 for $d=2$. For the circle use the Fourier series of $e^{g\cos t}$. On $S^3$ the zonal harmonic of degree $j$ is $U_j(\cos t)=\sin((j+1)t)/\sin t$, the $SU(2)$ character of dimension $j+1$. The integral with Haar angular weight $(2/\pi)\sin^2 t$ against this character equals $I_j-I_{j+2}=2(j+1)I_{j+1}/g$. Dividing by dimension and by the constant term gives the formula by character orthogonality. Orthogonal changes of the spin preserve each degree. The product along a simple cycle therefore has integrated weight given by the trace on each nonconstant degree times $m_j^n$, summed over $j$. The absolute trace is at most the dimension.

The ratios $I_{r+1}/I_r$ are means of a coordinate tilted by $g$ on $S^{2r+1}$ and increase by the variance identity. Dividing them by $g$ gives decreasing functions, by the same convergent continued fraction as in [the unequal-link proof](WILSON_UNEQUAL_LINKS.md#3-summation-and-the-extra-information-in-staple-directions), starting at $2r+2$. Multiplication gives
$$
               0\le m_j\le (g/d)^j,\qquad 0\le g m_j'\le j m_j .
$$
This also justifies differentiated absolute convergence. For $u=(g/d)^4$ let
$$
                   P_4(u)=\frac{4+2u}{(1-u)^4},\qquad
                   P_2(u)=\frac{2}{(1-u)^2}.
$$
These are $\sum_{j\ge1} j\,\dim_j\,u^{j-1}$. Thus a cycle with $n$ edges contributes in absolute value at most $P_d(u)n x^n/g$ in (4), with $x=(g/d)e^{3g^2/d}$.

There are $3V$ unoriented squares. The number of simple cycles of even length $n\ge6$ is at most $6V 5^{n-2}/(2n)$ by a starting vertex, first step, nonbacktracking choices and forced last step. The spatial periods are $4L\ge8$ here. A majorant for the per-vertex ordinary cycle series is consequently
$$
 G(x)=3x^4+\frac{625}{2}\frac{x^6}{1-25x^2},\qquad
                  \mathcal D_x=x\frac{d}{dx}.
$$
The total cycle contribution to (3) is at most $VP_d(u)(\mathcal D_x G)(x)/g$.

### Connected components with branching

Use $|F_e|\le g e^g$ and $|\partial_g F_e|\le(1+g/d)e^g$. For the negative part of $F_e$, use $1-e^{-g}/Z_d\le g+g^2/(2d)$. The derivative bound follows from $(\log Z_d)'\le g/d$. Put $z=g\exp(g+3g^2/d)$. By (5), one component of $n$ edges costs at most $(1+g/d)n z^n/g$.

Choose a shortest cycle of length $k$ in this component. If it is not the whole component there are at least **three** other edges. To see this, any portion outside the cycle contains a path between cycle vertices or another cycle, since no vertex has degree one. With only one or two extra edges there would have to be a chord or a two-edge shortcut. For $k\ge6$ either would produce a shorter cycle using the shorter arc. For $k=4$ bipartiteness excludes a chord. The two common neighbors of opposite corners of a unit square on this lattice already belong to the square. A length-two return on the same edge is barred by simplicity.

An upper counting series for the extra edges at a given cycle is $W(z)^{4k}$ with $W=1+zW^5$, the solution beginning at 1. Each cycle vertex has four unused edge slots, and an edge reaching a new vertex exposes five slots. A slot can be empty or occupied with five more slots. One can encode any connected set by inspecting slots in a fixed order starting at the cycle. If an edge reaches an already visited vertex, put it in its first inspected slot with empty children. When a slot for a previously recorded edge is encountered again, leave it empty. The fixed ordering and initial cycle recover the underlying edge union, so counting also inconsistent encodings only increases the bound. This argument does not assume that the attachments are trees.

After removing the terms of orders 0, 1 and 2 in the extra edges, a per-vertex majorant for all remaining components is
$$
 \mathcal M(z)=G(zW^4)-G(z)-4z\,\mathcal D_z G(z)-
                         z^2(18\mathcal D_z+8\mathcal D_z^2)G(z).             \tag{6}
$$
Indeed the first two nonconstant coefficients of $W^{4k}$ are $4k$ and $20k+\binom{4k}2=18k+8k^2$. The right side has nonnegative series coefficients and starts in degree seven. Counting the marked edge costs the Euler derivative $\mathcal D_z\mathcal M$. The derivative here marks an edge of a fixed component. It does **not** differentiate the upper bound on the partition ratio in (5).

### Explicit constant

Evaluate the following at $g=g_*$:
$$
 D_d(g_*)=
    \frac{P_d(u)\,\mathcal D_x G(x)+(1+g/d)\,\mathcal D_z\mathcal M(z)}{g^4}.  \tag{7}
$$
All terms after division have nonnegative power series, so this controls every $0<g\le g_*$. For $g_*\le1/32$, the first iterate of $1+zW^5$ at $9/8$ is smaller than $9/8$ and $5z(9/8)^4<1$. Increasing iterates from 1 define the converging series and decreasing iterates from $9/8$ give upper bounds. In the derivative use $\mathcal D_z W/W=(W-1)/(5-4W)$. In (6) the subtractions are independent of $W$, so the upper iterate can be used in the positive derivative term. The verifier uses ten iterations and interval arithmetic. The limits in §1 come from $12P_d(0)/d^4$. This proves (3), including $g=0$ by continuity.

## 3. The actual low spectral weight

Estimate (1) was obtained directly. Equation (2) asks for a different quantity. In general an upper bound on covariance gives no upper bound on the low projector in (2).

Let $P$ integrate all the temporal links on the two seams conditional on the remaining links, and $Q=I-P$. Denote the full nonnegative scalar diffusion by $\mathcal L$ and write subscripts $u,y$ for the integrated and the remaining variables. The conditional scalar gap on $u$ is at least $\kappa$ uniformly in $y$. In fact a conditional single-spin law has tilt at most $6g_*$ and gap at least 3 on $S^3$ by the [tilted one-link proof](WILSON_STAPLE_WALL.md#5-from-conditional-updates-to-diffusion). On the unit circle the uniform gap is 1, and comparison by the ratio of density extrema gives at least $e^{-12g_*}$. For the sum of the conditional single-spin diffusion operators $L_i$, the diagonal terms $\|L_i f\|^2$ are bounded below by these constants times the respective energies. For $i\ne j$, integration by parts gives
$$
 \langle L_i f,L_j f\rangle
  =\mathbb E\big[|\nabla_i\nabla_j f|^2+
        \operatorname{Hess}_{ij}S(\nabla_i f,\nabla_j f)\big]
$$
with $S$ the negative log density. The Hessian block has norm at most $g_*$ on neighbors and vanishes otherwise. Six neighbors give the loss $6g_*$. The conditional kernel consists of constants by strict positivity and connectedness. This proves the conditional gap and hence
$$
            \kappa\|Qf\|^2\le\|\nabla_u f\|^2.                               \tag{8}
$$

For an exterior tangent vector $\xi$ the derivative $\langle\nabla_y S,\xi\rangle$ has conditional variance bounded by
$$
 \operatorname{Var}_u(\langle\nabla_y S,\xi\rangle)\le
          \frac{24 g^2}{\kappa}\,|\xi|^2=p^2 g^2|\xi|^2 .                      \tag{9}
$$
Indeed each integrated link meets six interactions, each with two exterior spatial links, and each mixed Hessian block costs at most $g$. Squaring the sum in one row costs 12 times the sum of squares. Each relevant exterior spatial link occurs in two rows, giving 24. The opposite seams do not share these spatial links. Apply (8) in the conditional measure.

There are two uses for (9). On functions of the exterior only, the sole fluctuating contribution to $\mathcal L$ is the drift in $y$, so
$$
        \|Q\mathcal L P f\|\le p g\|\nabla_y P f\|.
$$
On differentiating the conditional mean the correction to $P\nabla_y f$ is a conditional covariance against the same drift. By (9) in every unit direction,
$$
         \|\nabla_y P f\|\le\|\nabla_y f\|+p g\|Q f\| .                        \tag{10}
$$
All these statements hold for smooth functions on a compact product. Low spectral vectors are smooth by ellipticity, and integrating against the smooth conditional density preserves smoothness.

Write $\delta=\|Q E_s\|$. For any unit $f$ in the low subspace, $\|\nabla f\|\le\sqrt{\lambda}$, $\|Q f\|\le\sqrt{\lambda/\kappa}$, and $\|Q\mathcal L f\|\le\delta\lambda$ since $\mathcal L f$ remains in that subspace. By the compression of the form to $Q$, $\kappa\|Q f\|\le\|Q\mathcal L Q f\|$, by testing against $Q f$. Combining with (10) and taking the supremum gives
$$
     (\kappa-\lambda)\delta\le p g(1+p g_*/\sqrt\kappa)\sqrt\lambda .             \tag{11}
$$
The extra factor $g$ is essential. A direct application of (8) alone would miss it.

Finally $\|P X_s\|\le 2 b V D g^3$ by (3) and centering. At each of $2V$ integrated spins the gradient of $H_0+H_1$ has norm at most $6b$. Thus $\|QX_s\|\le b\sqrt{72V/\kappa}$. By adjoints $\|E_s Q\|=\delta$, so
$$
                 \|E_s X_s\|\le b(A g^3+B_1 g).
$$
Integrating the square with $ds=dg/b$ proves (2). The estimates also explain the stated asymptotics. For fixed $b$, $A=O(L^3)$ and $B_1=O(\sqrt L\log L)$. The middle term of (2) can always be bounded by the sum of the other two. If $s_*=c/L$ and $b=O(\log L)$ with the same formula for $\lambda$, the outer terms are $O(b^8/L)$ and $O(b^5\log^2 L/L^2)$ respectively.

## 4. Finite test on the remaining interval

Take the $SU(2)$ values and circle parameters of [the charge test §5](WILSON_SEAM_CHARGE.md#5-conditional-numbers-and-replay), at $b=2.30$. Call the high-mode angle bound there $\sqrt{B_{\rm arc}}$, and let $\theta_*=\arccos(e^{-h_2(11)/4})$. Apply (1) up to $s_*$, then the scalar contour estimate only above that point. The high-mode error is still bounded by $\sqrt{B_{\rm arc}}$ since its positive majorant is integrated on a subinterval. A sufficient condition is
$$
  \int_{s_*}^1\|E_s X_s\|\,ds
    \le 2\big(\theta_*-\sqrt{B_{\rm arc}}-VDg_*^4/4\big).                      \tag{12}
$$
This yields $\gamma_M\ge 7.99/(2L)$ on every spatial cube $M\ge 4L$ under the sparse transfer hypotheses. One can use the charge decomposition on this remaining interval. The following values round the cost up and the allowance down. The first five rows take $g_*=1/L$. The last uses $s_*=1/L$.

| $L$ | $L g_*$ | Early angle upper bound | Remaining allowance in (12) |
|---:|---:|---:|---:|
| 1024 | 1 | 0.002930447 | 0.001044460 |
| 2048 | 1 | 0.001464893 | 0.002564941 |
| 4096 | 1 | 0.000732426 | 0.001641649 |
| 8192 | 1 | 0.000366212 | 0.001902421 |
| 65536 | 1 | 0.000045777 | 0.004096739 |
| 65536 | 2.3 | 0.001281011 | 0.001626270 |

At $L=8192,g_*=1/L$, (2) only gives $0.235002$ for the early unweighted spectral integral. The tighter angle cost in the table **does not** assert that the original small squared spectral budget has been verified at this size. The early angle bypasses that sufficient condition. The remaining interval in (12) is open.

~~~sh
python3 -B scripts/wilson_weak_seam.py --bits 192
python3 -B scripts/wilson_weak_seam.py --bits 320
~~~

The [record](data/wilson_weak_seam.json) includes all eight sizes, both choices of cutoff for each group, and the cycle and branching bounds. The [Lean file](UnifiedTheory/Audit/WilsonWeakSeam.lean) checks finite algebraic steps. The [axiom queries](scripts/CheckWilsonWeakSeam.lean) do not check the graph encoding, differentiation and spectral arguments, which are given above.
