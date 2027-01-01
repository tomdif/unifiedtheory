# Local Gaussian expansion with a sharp cutoff on every link

26 December 2026 (New York) · Proof for review · [Pressure calculation](WILSON_GAUSSIAN_TILT.md) · [Gemini Wave 141](mass_gap_swarm_20261221/route_e_redteam/AUDIT_WAVE141_OPENAI_244_AND_PILLAR_II_MH4L.md) · [Verifier](scripts/wilson_gaussian_contact.py) · [Record](data/wilson_gaussian_contact.json) · [Finite comparisons](UnifiedTheory/Audit/WilsonGaussianContact.lean)

## 1. Result and scope

We give an absolute expansion of the logarithm of the [small-field integral (3)](WILSON_GAUSSIAN_TILT.md#3-the-integral-and-its-derivative-bounds). The terms have exponential decay in the length of a tree joining the insertions. This permits changing individual Wilson vertices and taking derivatives while holding the Gaussian law fixed. All volumes use the same constants. We state the numerical assumptions in detail because they are additional to the pressure proof.

Use a four-dimensional periodic cube of even side at least four, with the maximum distance on link starts and on plaquette bases. At each site allow the four positive link factors (sharp cutoff and Haar) and the six positive plaquette factors (Wilson nonlinear part after complete quadratic subtraction). Call these **labels**. Distinct labels at one site have distance zero. Write $v$ for a label and $x_v$ for its site. Let $X_e$ be the scaled three-dimensional Gaussian link variables. Assume
$$
 \begin{gathered}
 G=\operatorname{Cov}(X),\quad G_{ee}\preceq a I_3,\quad
 a=.22,\qquad \|G\|\le M=4.61,\\
  \sup_e\sum_f e^{\gamma d(e,f)}\|G_{ef}\|\le W=27,\qquad \gamma=.5 .
                                                                    \tag{1}
 \end{gathered}
$$
The matrix norms are Euclidean operator norms. We use Gaussian coordinates $Z$ consisting of a subset of the links, with covariance $C\succeq g I,\ g=10^{-8}$. Other links are deterministic linear functions of these. For each label its links can be computed from a set $S_v$ of at most 256 free links, whose starts are within distance three of $x_v$. Each free link occurs in at most 63 such sets. Choose the same expansion of each link wherever it occurs. These assumptions allow the odd-site gauge constraints of §3. No translation invariance of the covariance is required.

Allow plaquette multipliers $|c_p|\le5/4$ as in the pressure proof. For each of the following two radii $R$ we obtain a convergent expansion, with all estimates uniform in the real background links.

| Link cutoff $R^2$ | Lower bound on $b$ | $K$ in (2) |
|---|---:|---:|
| $8M\log b$ | $10^{26}$ | $8\cdot10^{15}$ |
| $8a\log b$ | $10^{230}$ | $2.5\cdot10^{207}$ |

The first row enlarges the integration region. The second uses the original radius in [MH4L §3](mass_gap_swarm_20261221/route_d_rg_bridge/MECHANISM_HUNT4L_BALABAN_1STEP_AF_AND_POLYMER_CONTRACTION.md). The large numbers illustrate an existence bound at weak coupling. In particular they give no control at the numerical crossover.

There is a series $\log I_{\rm sf}=\sum_\Gamma L_\Gamma$ indexed by finite clusters with nonempty label support $A(\Gamma)$. Each term uses only the single-label functions there and the covariance restricted to $\bigcup_{v\in A(\Gamma)}S_v$. With $\ell(A)$ the minimum total length of a tree on $A$ and $\mu=.02$,
$$
  \boxed{\displaystyle
   \sup_v\sum_{\Gamma:\,v\in A(\Gamma)}
          e^{\mu\ell(A(\Gamma))}|L_\Gamma|\le K/b .}                \tag{2}
$$
The estimate holds with the supremum over the allowed local plaquette coefficients and backgrounds **inside** the sum. The free coordinates and support sets are fixed. In particular the price at one label of all clusters reaching distance $D$ is at most $(K/b)e^{-.02D}$. For the same radius the [Gaussian tilt estimate](WILSON_GAUSSIAN_TILT.md) is much more efficient for a bound on the total pressure alone.

## 2. The cutoff in the tree expansion

[Wave 141 §2.2](mass_gap_swarm_20261221/route_e_redteam/AUDIT_WAVE141_OPENAI_244_AND_PILLAR_II_MH4L.md) identified the same vertex-degree issue as [the four-cubic example](WILSON_GAUSSIAN_TILT.md#2-four-cubic-vertices) and proposed Cauchy estimates on polydiscs. The degree factorials there do have a summable tree count. There is another issue at the hard wall. In a Gaussian covariance interpolation, differentiating by parts also differentiates the cutoff. Even two correlated real Gaussians with zero interior interaction show this. For standard normals with correlation $h$, the mixed probability of the two intervals $[-R,R]$ has second derivative at $h=0$
$$
 \left(\int_{-R}^R(x^2-1)\frac{e^{-x^2/2}}{\sqrt{2\pi}}dx\right)^2
              =4R^2\frac{e^{-R^2}}{2\pi}>0.
$$
This follows by differentiating the bivariate Gaussian density. Interior derivatives of the two constant weights vanish. Normalizing the restricted Gaussian also requires controlling its normalization and derivatives. The displayed interior Cauchy bounds in that patch leave this estimate open.

Here we keep every cutoff. We differentiate an independent part of the Gaussian **density** for disjoint groups. Overlap among terms in the same group is unrestricted.

## 3. Eliminating a gauge constraint locally

For the ordinary codimension-three constraints at all sites except those with four even coordinates, assume that $X$ lies in the kernel of the covariant divergence there. In this paragraph the divergence is the incidence sum on an edge with an orthogonal color transformation at either end, as for the adjoint action on a background link. Assume the range of $G$ is precisely this kernel and the eigenvalues on the range are at least $10^{-5}$. This last input would follow for the inverse of a positive transverse precision of norm at most $10^5$. It must be checked with the actual choice of quadratic law.

Partition into disjoint cells $2x+\{0,1\}^4$. Root each at $2x$. Give a nonroot vertex the parent formed by setting its first odd coordinate to even by subtracting one. Take all nontree links as $Z$. Solve the constraints from the leaves to the root. Each eliminated link is a sum of transports of free link incidences at vertices in its subtree. Each coefficient before combining repeated occurrences has norm one. A subtree below a tree edge has at most eight vertices, with at most eight incidences each. A free link is used in its own row and along two upward paths of length at most four. Hence the extension $X=JZ$ has absolute block row sums at most 64, column sums at most 9 and $\|J\|^2\le576$ by Cauchy–Schwarz. It has full column rank and spans the constraint kernel. The link starts in a row are within maximum distance two. Thus $S_v$ has the required radius and size, since a plaquette uses four links. Each free link occurs at most $9(1+6)$ times across the label supports.

In $G=JCJ^*$ the nonzero eigenvalues are those of $C^{1/2}J^*J C^{1/2}$, which is at most $576C$. This gives the asserted $g$. The weighted bound on free links is inherited from (1) by restriction. This argument also explains why a covariance on a gauge slice need not be inverted on the whole ambient link space. Additional linear constraints would require a separate coordinate argument.

## 4. Exact gas of label sets

Project $X_e$ radially to the closed ball of radius $R$ and call the projection $y_e$. Use the following factors, including their values off the integration domain,
$$
 \begin{split}
 f_p&=\exp(-c_p v_p(y))-1,\\
 f_e&={\bf1}_{|X_e|\le R}
       \left(\frac{\sin(|X_e|/(2\sqrt b))}{|X_e|/(2\sqrt b)}\right)^2-1.
 \end{split}
$$
Thus $I_{\rm sf}=\mathbb E\prod_v(1+f_v)$. Expand this finite product. In a selected nonempty set $A$ group labels by the connected components of the graph with all edges of distance at most $r=38$. Call these components $A_1,\ldots,A_n$. The free link sets for different components are disjoint. In the restricted covariance multiply the block from component $i$ to $j$ and its transpose by a variable $t_{ij}$.

We recall the forest formula in the form used here. In the expectation of $\prod_{v\in A} f_v$, sum over forests on the $n$ components, put one partial derivative in $t_{ij}$ on each edge, integrate the edge variables independently from zero to one, and evaluate every other pair at the minimum on the forest path between them, or zero if disconnected. Keep the diagonal blocks unchanged. This sum gives the expectation at all variables equal to one.

Indeed start lowering a common parameter on all pairs from one to zero. The fundamental theorem of calculus gives the value at zero plus the integral of a sum of first derivatives. In a derivative term keep the chosen pair joined at its current value, then lower only the entries between still separate groups. Recurse on the groups. This selects edges in decreasing order, joining groups until stopping at zero. Ordered simplices for the possible orders partition the edge cube up to null boundaries. The matrix of multipliers at every step is an integral over heights from zero to one of the matrices indicating equivalence in the clusters joined above that height. It is positive semidefinite with diagonal one. Consequently the modified covariance $C(t)$ is at least $gI$, by applying this entrywise multiplication to $C-gI$, lifting the multipliers to the coordinates. Small independent variations of the parameters at these points still give positive covariance, so the derivatives are defined by differentiating Gaussian densities. Bounded measurability of the factors at fixed $b$ suffices.

A forest separates the expectation, derivatives and integrals over its trees. Write $w(A)$ for the sum using a **single** tree on the strong components in $A$, including the undifferentiated expectation if $n=1$. Then
$$
 I_{\rm sf}=\sum_{\{A^{(1)},\ldots,A^{(k)}\}}
                             \prod_{j=1}^k w(A^{(j)}),              \tag{3}
$$
where the unordered sets are pairwise at distance $>r$, with empty product one. Conversely a compatible family in (3) preserves the strong components in each member, so the forest expansion has counted it exactly once.

## 5. The Gaussian derivative bound

Let $D_m$ bound $\|\prod_{v\in A}f_v\|_2$ on every interpolated covariance just described when $|A|=m$. Use the following edge weights on distinct labels:
$$
 K_{vw}=
 \begin{cases}
 1 & d(v,w)\le r,\\
 g^{-1}\sum_{\alpha\in S_v,\ \beta\in S_w}|C_{\alpha\beta}|&
                                     d(v,w)>r.
 \end{cases}                                                       \tag{4}
$$
In the second line sum over the three scalar coordinates of each listed link. Then
$$
 |w(A)|\le D_m \sum_{T\ {\rm tree\ on}\ A}
             \prod_{vw\in T} K_{vw}
             \prod_{v\in A}\sqrt{\deg_T(v)!}.                     \tag{5}
$$
To prove this, a derivative for a pair of components acts on the density by
$\sum_{\alpha,\beta} C_{\alpha\beta}\partial_\alpha\partial_\beta$, one coordinate from each component. The factor $1/2$ from the Gaussian heat equation cancels the two orders. This follows also by Fourier transformation. For a fixed choice of all derivative coordinates split the interpolated Gaussian into an independent $gI$ part and the residual $C(t)-gI$. Put **all** scalar derivatives on the $gI$ density. If the multiplicities are $k_\alpha$, Cauchy–Schwarz costs
$$
          D_m g^{-(n-1)}\prod_\alpha\sqrt{k_\alpha!}.
$$
Indeed the derivative polynomials in independent standard normals have squared norms $k!$ by comparing powers in $\mathbb E[e^{uX-u^2/2} e^{vX-v^2/2}]=e^{uv}$. This proof never differentiates a hard indicator.

Within each component assign a free coordinate to one fixed incident label. At each label the product of the factorials is at most the factorial of the sum of its multiplicities. Complete the chosen intercomponent edges to a tree on $A$ with a deterministic spanning tree inside each strong component. The degrees can only increase. The resulting labeled tree determines the component tree and the labels selected at the ends of its intercomponent edges. Summing the coordinate choices at each such edge is bounded by (4), including the factor $g^{-1}$. The integration cubes have unit volume. This proves (5).

## 6. Products of the factors

Under every interpolation the used $X_e$ have their original individual covariances and the matrix of their joint covariance is bounded by $M I$. Indeed each link uses free coordinates of just one component, so the effect on the used links is multiplication by the same block multipliers. Apply positivity to $MI-G$ on these links. Repeated occurrences of the same link are counted only once in this assertion.

Set $c=5/4$, $c_3=4c/3$, $\epsilon=c_3 R^3/\sqrt b$. By the [path derivatives](WILSON_GAUSSIAN_TILT.md#3-the-integral-and-its-derivative-bounds),
$$
 |f_p|\le e^\epsilon c_3 m_p(y)^3/\sqrt b,\qquad
 m_p(y)=\tfrac14\sum_{e\in p}|y_e| .
$$
The table ranges have $\epsilon<.05$. For one label the cubic mean vanishes, and expansion of the exponential with the fourth-order Taylor bound gives
$$
 |\mathbb E f_p|\le
   (10ca^2+\tfrac12e^\epsilon c_3^2\,105a^3)/b<4/b .
$$
Here the sixth moment of the norm of three independent centered Gaussians of variance $a$ is $105a^3$. Use Jensen over link occurrences and radial projection. For a link,
$|f_e|\le{\bf1}_{|X_e|>R}+{\bf1}_{|X_e|\le R}|X_e|^2/(12b)$
by the elementary sine inequalities on $[0,1]$. The Gaussian tail gives $|\mathbb E f_e|\le3b^{-2}+a/(4b)<4/b$.

For a set of $p$ different plaquettes take the stacked vector $Y$ of all their link occurrences, each scaled by $1/2$, using unprojected links. Its covariance has trace at most $3ap$ and norm at most $6M/4$ since each link has at most six occurrences. For $p\ge1$,
$$
 \mathbb E\prod m_j(y)^{12}
 \le\mathbb E (|Y|^2/p)^{6p}\le (3a+9M)^{6p}.                      \tag{6}
$$
The first step is arithmetic and geometric means. For the second, Gaussian integration by parts bounds moment $k+1$ of $|Y|^2$ by $3ap+3Mk$ times moment $k$. Take the product for $0\le k<6p$ and use the arithmetic mean of these factors. Thus
$$
    \left\|\prod f_j\right\|_4
                \le(e^\epsilon c_3(3a+9M)^{3/2}/\sqrt b)^p
                \le(500/\sqrt b)^p.                               \tag{7}
$$

For $h$ specified distinct links the probability they all exceed $R$ is at most
$$
         2^{3h/2}\exp[-hR^2/(4M)].                                \tag{8}
$$
Apply the exponential moment at $1/(4M)$ to their joint squared norm using the operator bound. Under the wider cutoff, taking a fourth root in (8) and expanding each link bound into a constant $R^2/(12b)$ plus the tail indicator gives an $L^4$ bound $(3/\sqrt b)^h$ on the product of the link factors. Combine with (7) by Cauchy–Schwarz.

For the smaller cutoff put $\alpha=a/M$. The single-link probability bound $2^{3/2}b^{-2}$ also bounds each nonempty joint tail. In terms with no tail use (7) and $R^2/(12b)\le1/\sqrt b$. In terms with at least one tail all other factors have supremum at most $b^{-\alpha}$, since $\epsilon e^\epsilon\le b^{-\alpha}$. On $h$ tail links the $L^2$ cost of their product of indicators is at most $2^{3h/4} b^{-\max(1,\alpha h)}$. Sum the choices using $1+2^{3/4}<3$. In summary, for $m\ge2$,
$$
 D_m=
  \begin{cases}
   (500/\sqrt b)^m &\text{wider cutoff},\\
   (500/\sqrt b)^m+3^m b^{-\max(1,\alpha m)}
                                       &\text{original cutoff}
  \end{cases}                                                     \tag{9}
$$
suffices. Keeping the single-tail estimate avoids losing the power $b^{-1}$ in the second row.

## 7. Tree count, hard exclusions and logarithm

Write $D_0=10(2r+1)^4=351530410$ for the maximum number of labels within distance $r$. By (1), (4) and the free support bounds,
$$
  \sup_v \sum_{w\ne v}e^{\mu d(v,w)}K_{vw}
  \le S=D_0 e^{\mu r}+
        \frac{9\cdot256\cdot63\,W}{g}
                e^{6\gamma-(\gamma-\mu)r}<846000000 .             \tag{10}
$$
Each block has nine entries and the two displacements from the free links to the label bases cost at most six. For $m\ge2$ fix a root label and sum (5) over $A$ of size $m$ containing the root. Multiply by $e^{\mu\ell(A)}$, bounded by the product of the exponential edge weights for each contributing tree. Order the other $m-1$ vertices and divide by $(m-1)!$. Drop distinctness when summing positions along the tree, using zero for the self edge. Successive leaf sums cost at most $S$ each. Bound the square root factorials by the full factorials. The Prüfer words have multiplicities $k_i=\deg(i)-1$, so
$$
 \begin{split}
  \frac{1}{(m-1)!}\sum_{T\text{ on }[m]}\prod_i\deg_T(i)!
    &=\frac{1}{m-1}[u^{m-2}](1-u)^{-2m}\\
    &=\frac{1}{m-1}{3m-3\choose m-2}
            \le (27/4)^{m-1}.
 \end{split}
$$
For the bound use the coefficient in $(1+x)^{3m-3}$ at $x=1/2$. Thus the anchored total at size $m$ is at most $D_m(27S/4)^{m-1}$.

Put $\eta=1/4$, $T=(27/4)S e^\eta$. Charge each member of (3) the weight $\widehat w(A)=|w(A)|e^{\mu(\ell(A)+r)}$, with the absolute estimate above allowed in place of $|w(A)|$. Then
$$
 \sup_v\sum_{A\ni v}\widehat w(A)e^{\eta|A|}
 \le H=e^{\eta+\mu r}\left(\frac4b+\sum_{m\ge2}D_m T^{m-1}\right)
                 \le K/b,\qquad D_0 K/b <\eta .                   \tag{11}
$$
For the numerical verification, $T<7333000000$ and $500T/\sqrt b<.367$ in the table. The first summand in (9) contributes at most $500^2T/(b(1-500T/\sqrt b))$ to the series. In the second row use $20\alpha<1<21\alpha$, so that the extra contribution multiplied by $b$ is
$$
    3\sum_{m=2}^{20}(3T)^{m-1}
           +\frac{3(3T)^{20} b^{1-21\alpha}}{1-3T b^{-\alpha}} .
$$
The ratio is less than $.233$ there. These bounds after multiplication by $b$ decrease with $b$. The auxiliary cutoffs used in §6 hold at each left endpoint and persist since $b^{-q}(\log b)^p$ decreases when $q\log b>p$ for positive $p,q$.

Here are details giving absolute convergence of the log in (2). For an ordered list $(A_1,\ldots,A_k)$ allow repetitions. Draw an incompatibility edge for every pair at distance at most $r$. In the log series use the coefficient
$$
 \frac{1}{k!}\sum_{\text{connected spanning subgraphs }F}
                                  (-1)^{|E(F)|}.
$$
The one-vertex graph contributes 1. This follows formally by expanding the product over pairs of $1-{\bf1}_{\rm incompatible}$ and grouping into connected components. The absolute value of the sum is bounded by the number of spanning trees of the incompatibility graph. Indeed order the edges and group connected graphs by their increasing greedy spanning tree. For each tree the optional edges are exactly those later than the maximum edge on their tree path. All subsets of the optional edges occur and the signed sum is zero or a single sign.

For a fixed first set $A$, the sum of weights of rooted trees with vertex weights $\widehat w$ and factorial $(k-1)!$ in the denominator is bounded by $\widehat w(A)e^{\eta|A|}$. To see this, impose a finite depth first. Attaching any number of subtrees at the root exponentiates the sum of their weights over incompatible roots. By (11) that sum is at most $D_0 |A|H\le\eta|A|$. Induct and pass to the limit by positivity. A marked label in the union permits rooting at any occurrence, changing the factorial to $(k-1)!$. The total lengths of the trees inside the sets plus $r$ per joining edge bound a spanning length for the union. Hence (11) gives (2). The estimates have strict slack, so a scalar multiplying all weights can have modulus slightly greater than one. The formal log exponentiates to (3) throughout this disk. At real positive integral data it gives the real logarithm by continuity from zero and reality of the series.

## 8. An actual derivative consequence

Fix the real Gaussian in (1), its linear extension, the free supports and the hard cutoff. At factor $p$ let the background links be multiplied by $e^{i\theta_p H}$ with traceless Hermitian $H$ of norm at most one, using the inverse convention on return. Different occurrences can have different generators. For $c_p=1$ the proof holds uniformly with all complex $|\theta_p|\le1/20$ simultaneously. Indeed the product of operator norm allowances for a plaquette is at most $e^{4/20}<5/4$. Taylor subtraction at zero fluctuation is made at the **varied background**. The bounds for the fluctuation derivatives carry this same allowance, since the Lie exponentials containing the real Gaussian field remain unitary. Analyticity uses the trace, extended without taking a real part. The complex parameters act only on the backgrounds. Each term in the log series is analytic in its own labels, with the common absolute majorant from (2).

In particular for two distinct plaquettes, evaluated at zero parameters,
$$
 \begin{split}
  |\partial_p\log I_{\rm sf}|&\le 20K/b,\\
  |\partial_p\partial_q\log I_{\rm sf}|&\le
                            400(K/b)e^{-.02d(p,q)},\\
  |\partial_p^2\log I_{\rm sf}|&\le800K/b.
 \end{split}                                                       \tag{12}
$$
Use Cauchy on the two complex disks. Both labels must occur for the mixed derivative. For a common parameter on any prescribed collection one may also vary them together on a single disk, counting clusters only at the labels in the collection. This gives $800K/b$ times its size for the second derivative. These statements treat the response of the nonlinear Wilson vertices. The covariance, projection, fluctuation frame and determinant in an actual renormalization step can themselves vary. Their derivatives would require additional terms. A uniform value of (1) on real backgrounds does not bound those derivatives.

### Verification scope

~~~sh
python3 -B scripts/wilson_gaussian_contact.py
~~~

The script checks the numerical inequalities given the inputs in (1) at 160 and 256 bits, the labeled tree sum through seven vertices, and the incidence geometry of the explicit cell on side eight. The latter check also counts repeated incidences. The geometric proof in §3 applies to all the indicated periods. The Lean file verifies selected finite inequalities. The expansion, interpolation and integral estimates are arguments for review.

The proof needs a positive lower bound on the free covariance, quantitative localization of its entries, and the displayed diagonal and operator bounds. The additional hypotheses for the actual projected Wilson fluctuation law, its other vertices and the chain of successive laws remain to be proved. The exponential weight in (2) measures distances **between inserted factors**. It does not by itself localize the dependence of the covariance on the exterior background.
