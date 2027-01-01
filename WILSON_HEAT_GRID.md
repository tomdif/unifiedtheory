# The joint heat law on a finite Wilson grid

25 December 2026 AST · Proof for review · [Rectangle expectation](WILSON_PERIMETER_HEAT.md) · [Static score comparison](WILSON_STATIC_COULOMB.md) · [One conditional spin layer](WILSON_SPIN_LAYER.md)

## 1. Joint distribution

Consider the ordinary four-dimensional $SU(2)$ Wilson measure at coefficient $b$ against half-trace, with probability Haar. Embed a **fixed** finite rectangular grid of dimension two, three or four along coordinate axes. There is at least one grid cell in every active direction. Consecutive grid vertices along a line are separated by $L_e$ fine ticks, with $L_e/b\to t_e\in(0,\infty)$. Use each geometric edge once, in its positive direction. Require unused space at least $\eta b$ per axis for some $\eta>0$. The lengths can vary from interval to interval. Put
$$
       G_0=\int_{[-\pi,\pi]^3}\frac{1}{4\sum_i\sin^2(k_i/2)}
                                  \frac{d^3k}{(2\pi)^3}.
$$
Write $P_e$ for the straight product of the actual links from $x$ to $y$ along grid edge $e=xy$. The following experiment defines a reference law $\nu$.

1. Draw independent Haar $g_x$ at all grid vertices.
2. Independently draw independent $H_e$ on $SU(2)$ with central heat density specified by
$$
        \mathbb E D_j(H_e)=\exp(-j(j+2)G_0 t_e/2)\,I
$$
   for highest weights $j=0,1,\ldots$.
3. Output $g_x H_e g_y^{-1}$ for all edges.

For $\mathcal E$ any information on fine links at sup distance at least $r_b$ from the straight grid, where $r_b\to\infty$ arbitrarily slowly,
$$
 \boxed{\displaystyle
  \mathbb E\big\|\mathcal L((P_e)_e\mid\mathcal E)-\nu\big\|_{\rm TV}
                                \longrightarrow0.}                 \tag{1}
$$
Here we use the total variation norm with tests bounded in absolute value by one. The proof also gives convergence in expected uniform density norm with any fixed number of derivatives. In particular (1) applies to every bounded measurement of the grid simultaneously, and includes repeated uses and overlapping loops. Independence in the description applies **before** forgetting the vertex gauges.

We use only the fundamental limit
$$
  \mathbb E\operatorname{Re} U_{\partial f}
          \longrightarrow \exp\!\left(-\tfrac32G_0\sum_{e\in\partial f} t_e\right)
                                                                    \tag{2}
$$
for each elementary grid square or rectangle $f$, from [the perimeter calculation (1)](WILSON_PERIMETER_HEAT.md#1-statement). Besides giving a simpler condition to check, this allows all the other Fourier coefficients in the conclusion to follow from a single equality case.

## 2. A conditional product

Along each side retain the middle ticks, omitting $o(b)$ ticks at the two ends. At every retained tick integrate the parallel links on this tick in a set of transverse sites, including the central site on the path. Call this set a section. Condition on the remaining links and denote this information by $\mathcal H$. Take the sections so that distinct ones have no common incident elementary plaquette, the integrated links meet no grid vertex and none lie on another grid path. Require that the sections contain transverse cubes of radii tending uniformly to infinity about the central sites. One choice is the open sup cubes of radius $m_b$ with $m_b\to\infty$, $m_b=o(b)$ and $m_b+2<r_b$, omitting $4m_b+8$ ticks at each end. Then $\mathcal E\subset\mathcal H$. The results of §§2–4 do not need this particular choice of sections or $\mathcal E$.

The conditional laws in the sections are independent. Indeed two parallel fine links with different initial coordinates along their direction do not occur together in a plaquette. For the other pairs use the geometric separation. In a section let $Q$ be the central parallel link, and put
$$
         \mathbb E_{\mathcal H} Q=m L,\qquad
         0\le m\le1,\quad |L|=1,\qquad
         R=Q L^{-1},\qquad Y=\operatorname{Im}R .
$$
Use any fixed unit for $L$ at zero. The subscript $\mathcal H$ means conditional expectation. Thus $\mathbb E_{\mathcal H}Y=0$, $\mathbb E_{\mathcal H}\operatorname{Re}R=m$. Set $\Sigma=\mathbb E_{\mathcal H}YY^\top$.

We need a lower bound **in every color direction**. In the starting slice of this tick let $X$ denote the transverse links. For fixed $d$ let $K_d$ be the inverse Dirichlet Laplacian on the open sup cube of radius $d$ centered on the central site $o$ in dimension three. Write $g_d=K_d(o,o)$, so $g_d\uparrow G_0$. With probability tending to one uniformly for each prescribed tick,
$$
           \Sigma\succeq \frac{m^2}{b}\,
                    \frac{g_d}{1+C_d b^{-1/4}} I_3 .              \tag{3}
$$
Choose tree gauge so the $X$ links touching this fixed cube differ from identity by $\le b^{-1/4}$. The gauge can be rooted at $o$ with unit rotation there. The event has the asserted probability by the plaquette second moment and a finite tree as in [the static proof, §3](WILSON_STATIC_COULOMB.md#3-a-one-tick-comparison-and-an-eigenvector-estimate). The gauge and event only use fixed links. The same estimate holds for any orientation and any surrounding section containing the cube.

In that gauge vary the integrated parallel links $q_z$ by left multiplication by $\exp(s f_z u)$ for an imaginary unit $u$, where $f=K_d(\cdot,o)$ on the cube and zero off it. If the starting link is identity, the negative log-density second derivative per edge divided by $b$ is at most $(f_z-f_{z'})^2$, since the two generators are collinear. A link error adds at most $C b^{-1/4}(|f_z|^2+|f_{z'}|^2)$ there. Thus the score has second moment at most $b(1+C_d b^{-1/4})g_d$. The derivative of $u\cdot Y$ has conditional mean $g_d m$, keeping $L$ fixed. Haar integration by parts and Cauchy prove (3) on the same event for every $u$. Neither a choice of mixed-color covariance nor a smallness condition on the far boundary is needed.

Accordingly for all retained ticks $i$ choose $\mathcal H$-measurable $0\le k_i\le G_0$ so that
$$
       \Sigma_i\succeq (m_i^2 k_i/b)I_3,\qquad
          b^{-1}\sum_{i\in e} k_i\longrightarrow G_0t_e
                                            \quad\text{in }L^1.    \tag{4}
$$
For example use the right coefficient in (3) on the good event and zero otherwise, with $d\to\infty$ sufficiently slowly. This uses only the mean fraction of failures. We can take the same $d$ for the finite grid.

## 3. The equality case

Define $a_i=(1+3k_i/b)^{-1/2}$. Taking traces in (4) gives
$$
       1-m_i^2=\operatorname{Var}_{\mathcal H}(\operatorname{Re}R_i)
                             +\operatorname{Tr}\Sigma_i
                     \ge 3 m_i^2 k_i/b,\qquad m_i\le a_i .
$$
For unintegrated end ticks keep the actual unit links. Along edge $e$ form $L_e^*$, the ordered product of these end links and the $L_i$ on retained ticks. The star in this notation designates the chosen product, with inverses written explicitly. For a face $f$ let $T_f$ be the oriented product of its four $L_e^*$, using inverses when traveling backward. Conditional independence gives exactly
$$
          \mathbb E_{\mathcal H}\operatorname{Re} U_{\partial f}
                     =\left(\prod_{i\in\partial f}m_i\right)
                                            \operatorname{Re}T_f .
$$
The product of the upper bounds $a_i$ converges in $L^1$ to the strictly positive right side of (2), by (4) and a uniform log expansion. Therefore
$$
  \mathbb E\left[\prod_{i\in\partial f} a_i-
                   \left(\prod_{i\in\partial f}m_i\right)
                                      \operatorname{Re}T_f\right]\to0.
$$
The integrand is nonnegative. The product of upper bounds is bounded below by a positive constant since there are $O(b)$ terms. Hence $\prod (m_i/a_i)\to1$ and $\operatorname{Re}T_f\to1$ in probability. Using $1-u\le-\log u$ for positive $u\le1$ on the event where the product exceeds $1/2$, we have on the entire fixed grid
$$
         \sum_i(1-m_i/a_i)\xrightarrow{\mathbb P}0,\qquad
                 |1-T_f|\xrightarrow{\mathbb P}0\quad\text{for every }f .
                                                                    \tag{5}
$$
Every edge is in a face. In particular the estimates do not require controlling a product with a sign by taking its logarithm.

The unused variance on each tick is
$$
 \operatorname{Var}_{\mathcal H}(\operatorname{Re}R_i)
       +\operatorname{Tr}(\Sigma_i-m_i^2 k_i I_3/b)
                           = 1-(m_i/a_i)^2 .
$$
Both terms on the left are nonnegative. Also $\sum_i(1-m_i)=O_{\mathbb P}(1)$ and $\max_i(1-m_i)=o_{\mathbb P}(1)$ since $1-a_i=O(1/b)$. We conclude
$$
 \begin{split}
   \sum_i\|\Sigma_i-k_i I_3/b\|_{\rm op}&\xrightarrow{\mathbb P}0,\\
   \sum_i\mathbb E_{\mathcal H}|1-R_i|^4
     =4\sum_i\left(\operatorname{Var}_{\mathcal H}(\operatorname{Re}R_i)
                                  +(1-m_i)^2\right)&\xrightarrow{\mathbb P}0,\\
   \sum_i\mathbb E_{\mathcal H}|1-R_i|^3&\xrightarrow{\mathbb P}0 .    \tag{6}
 \end{split}
$$
For the last line use Cauchy and the second-moment sum $2\sum(1-m_i)$. This excludes hidden large jumps in the product without assuming small conditional moments on atypical data.

## 4. Conditional higher representations and the exterior

For $j$ fixed with generators $T_a$ in the imaginary coordinate axes, Taylor expansion on the unit quaternions gives
$$
 D_j(R_i)=I+\sum_a T_a Y_i^a+
                 \tfrac12\sum_{a,c}T_a T_c Y_i^a Y_i^c+O_j(|1-R_i|^3).
$$
This follows near one from the logarithm and holds away from one by compactness. By (6), zero mean of $Y_i$ and $\sum_a T_a^2=-j(j+2) I$, the sum over ticks of the operator norm errors in
$$
     \mathbb E_{\mathcal H}D_j(Q_i)
        =\exp(-j(j+2) k_i/(2b)) D_j(L_i)+\text{error}
$$
tends to zero in probability. Multiply in order along a path. All factors on both sides are contractions. Unintegrated ends act unitarily. Telescoping and (4) give
$$
  \mathbb E_{\mathcal H}D_j(P_e)
     =e^{-j(j+2)G_0 t_e/2}D_j(L_e^*)+o_{\mathbb P}(1).             \tag{7}
$$
The different edges are conditionally independent, so the same replacement holds for every finite tensor product.

On a rectangular grid every path to a given vertex can be compared with a fixed tree path by elementary interchanges and cancellations. By (5) there are vertex matrices $u_x$ with $\max_{e=xy}|L_e^*-u_x u_y^{-1}|=o_{\mathbb P}(1)$. For example take inverses of root-to-vertex products on the coordinate tree, and compare each edge by the face interchanges. The grid has no periodic identifications. Thus, conditional on $\mathcal H$, the matrices in (7) give the heat laws with these vertex rotations, up to vanishing errors. The rotations can depend on $\mathcal H$.

To see the uniform density assertion, a central fine link on a retained tick, given all other links, has a spherical exponential density of radial parameter at most $6b$. The [character estimate of §7](WILSON_PERIMETER_HEAT.md#7-from-characters-to-the-heat-law) bounds the operator norm of its conditional Fourier matrix by $\exp(-c j/b)$ also after averaging back to $\mathcal H$. Multiplication over independent ticks and edges gives an exponential tail $\exp(-c'\sum_e j_e)$ since $\min_e t_e>0$. Dimensions and derivatives cost polynomial factors on the fixed grid. Ordinary matrix coefficient orthogonality and uniform summability thus upgrade the conditional approximation to expected uniform convergence of densities with any fixed order of derivatives. Each finite coefficient error is bounded and goes to zero in probability.

Finally $\mathcal E$ is unchanged by vertex gauge transformations at the grid vertices. Its conditional distribution of the path matrices is invariant under those independent vertex actions. Project the preceding approximations to $\mathcal E$ and average over the vertex actions. This absorbs every $u_x$ in the independent Haar measure and proves (1). For derivatives use invariant derivatives or the equivalent invariant group norms. This argument concerns fixed finite grids with growing spacing. It gives no norm bound for conditioning the entire field on all the coarse grid products, and the direction of conditioning is essential.
