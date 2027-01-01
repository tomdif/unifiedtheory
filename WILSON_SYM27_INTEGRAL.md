# Integrating the nonlinear Wilson block at fixed depth

23 December 2026 · Research proof for review · [Global comparison](WILSON_SYM27_CURVED.md) · [Local quadratic action](WILSON_SYM27_LOCALITY.md) · [Gemini Route D](mass_gap_swarm_20261221/route_d_rg_bridge/WAVE14_BALABAN_MAYER_INDUCTION_AND_SLAB_EXIT.md)

## 1. Statement and limits of the estimate

Start with the four-dimensional periodic $SU(2)$ Wilson action and introduce $J\ge1$ levels of 27-path polar averages with penalties $4\le\alpha_l\le A<\infty$. Keep the final links $V=U^J$ fixed on a torus of $M$ sites. The finer periods are obtained by successive doublings. Put
$$
 \begin{aligned}
 \Phi(U,V)&=S_W(U^0)+
       \tfrac12\sum_{l=1}^J\alpha_l\sum_e |B_e(U^{l-1})-U^l_e|^2,\\
 I_b(V)&=\int e^{-b\Phi(U,V)}\,\prod_{l=0}^{J-1}dU^l .
 \end{aligned}                                                        \tag{1}
$$
All group integrals use probability Haar. The normalization of each pin as a probability density in its output adds only a constant independent of $V$. The averaging rule, chords and gauge conventions are those of [the nonlinear calculation](WILSON_SYM27_CURVED.md#1-which-action-is-being-controlled). Here $U^0$ denotes the original field.

**Fixed-depth assertion.** For every fixed $J,A$ there exist $\delta_*,c,\rho>0$ and $C,b_0<\infty$, independent of the periods, such that for $\delta(V)=\max_p |V_p-1|\le\delta_*$ and $b\ge b_0$, the following hold. In the simultaneous tree gauge of §2 there is a unique global minimizing field $U_*(V)$ with value $\mathcal T(V)$. Let $H(V)$ be its positive Hessian on the free links, using left exponential variations. With
$$
              m=49 M (16^J-1)/15,\qquad D=3m,
$$
the exact integral has the expansion
$$
 \boxed{\displaystyle
  -\log I_b(V)=b\,\mathcal T(V)+\tfrac12\log\det H(V)
       +\tfrac D2\log\frac b{2\pi}+m\log(2\pi^2)+\mathcal R_b(V).}       \tag{2}
$$
For derivatives in left exponential charts and distance in final lattice units,
$$
 \begin{aligned}
 |\mathcal R_b| &\le CM/b,&
 |\partial_e\mathcal R_b| &\le C/b,&
 |\partial_e\partial_f\mathcal R_b| &\le (C/b)e^{-\rho d(e,f)} .         \tag{3}
 \end{aligned}
$$
The log determinant has the same estimates with $1/b$ replaced by one. There is an analytic continuation of (2) to a uniform small complex coordinate neighborhood of every allowed real $V$, with the branch real at its center. In particular if the penalties are equal and $Q_J$ is the corresponding [quadratic kernel](WILSON_SYM27_SOFT.md#1-recursion-and-sharp-penalty-threshold), then
$$
     |b^{-1}\nabla^2(-\log I_b)-[Q_J]_V|_\rho
                                    \le C(\delta(V)+b^{-1})              \tag{4}
$$
in the exponential row and column norm of [the curved calculation](WILSON_SYM27_CURVED.md#3-local-operators-in-a-curved-field), decreasing $\rho$ if needed. Different penalties use the corresponding sequence of Gaussian steps. The expansion covers **all** integrated fine and intermediate fields. There is no regularity restriction on those integration variables.

The estimates are uniform in volume with **$J$ fixed**. No bounds on the dependence of $\delta_*,b_0,C$ on $J$ adequate for $J$ proportional to $b$ are obtained here. A fixed-depth expansion also leaves open the distribution of the final $V$ and its large-field part. A result uniform in $J$ for the classical quadratic kernels alone does not remove these two difficulties.

## 2. One gauge and one comparison for the entire stack

At each level below the final one use the [cell trees](WILSON_SYM27_CURVED.md#2-a-coordinate-system-which-leaves-the-pins-fixed). A gauge transformation at a vertex of the finest lattice acts on all the coarser lattices containing that vertex and is fixed to one at the final sites. Start at level $J-1$ and proceed towards zero. At each stage use the 15 vertices in each cell other than its root, acting simultaneously on every finer copy. They do not occur at any level already fixed. Conditional on the links used to choose these transformations, finer product Haar is unchanged. The pin terms are invariant under the simultaneous action. The resulting base measure is independent probability Haar on precisely $m$ links.

Start from the repeated cell pullback of $V$ and denote it by $\bar U^0$ for this paragraph. Every face and every pin mismatch there is $O_J(\delta(V))$. On the flat lattice the joint Hessian on the free links, with the last field fixed, has a positive lower bound for each fixed $J$ independent of the torus. Indeed eliminate fine levels successively by Schur complements. Each pivot on the tree slice has lower bound $1/1922$ by [the stationary calculation](WILSON_SYM27_CURVED.md#4-the-stationary-branch-and-its-precision), since the remaining quadratic action is the Gaussian recursion. The off-diagonal norms at each step are bounded. The finitely many triangular substitutions and inverses therefore have bounded norms depending only on $J,A$. The full original joint matrix has fixed finite range. Its inverse is uniformly exponentially local, for example by the convergent series in $I-H/L$ for $L$ an upper spectral bound, whose $n$th term has range at most $n$ times the original range.

The path comparison (3) of [the curved calculation](WILSON_SYM27_CURVED.md#3-local-operators-in-a-curved-field) applies to this joint matrix, identifying all levels with the appropriate vertices in the cover. The same contraction argument as there gives a stationary branch near $\bar U^0$, with $O_J(\delta(V))$ variations, exponentially local derivatives and uniform analytic neighborhoods at fixed depth. Its Hessian is bounded above and below by positive constants. Its classical output Hessian is $[Q_J]_V+O_J(\delta(V))$ by the same Schur complement argument. These statements so far concern a local minimum.

For the global estimate let $f_i$ run over the original face errors and all pin errors multiplied by the square roots of the penalties. Write $a_l$ for the array of link chords between $U^l$ and its stationary value, $d_l$ for the chords between corresponding face products, and $u_i$ for the chords between the values of $f_i$. Put $a_J=0$. Write $Nw$ for sums over fixed finite neighborhoods of the indicated nonnegative quantities, allowing the radius and multiplicity to increase a finite number of times depending on $J$. The closed-path argument in [§5 of the curved calculation](WILSON_SYM27_CURVED.md#5-comparing-every-field-with-the-wilson-saddle) gives
$$
 \begin{aligned}
 d_0&\le Nu,\qquad
 d_{l+1}\le C N(u+d_l+\Delta a_l),\\
 a_l&\le C N(u+d_l+a_{l+1}+\Delta a_l),\qquad \Delta=\delta(V).
 \end{aligned}                                                        \tag{5}
$$
For the first recurrence replace each link of a level-$l+1$ face by the level-$l$ block product. The discrepancy on the two configurations changes by at most the sum of the pin changes plus $C\Delta$ times the changes of the remaining factors, by telescoping the difference of the two products with one pin error marked. Each block product itself changes by at most $C N a_l$ relative to the regular reference, using the change-of-normalization inequality there. Compare the resulting product of four blocks with the four straight products. Each inserted polar factor times the inverse straight path is built out of bounded closed loops. Its variation costs $C N(d_l+\Delta a_l)$, including the change of its transport to the base point. The straight loop has the same bound. This proves the first recurrence. For the second, use the tree recovery of a link with the pin change now bounded by $C N(u+a_{l+1})$ for the change of the block. These arguments only compare the arbitrary configuration with the regular one.

Iterate first upwards for the $d_l$ and then downwards for the $a_l$. This gives $a\le C N u+C\Delta N a$ simultaneously, with constants depending on $J$. The proof of (2) and (8) in [the curved calculation](WILSON_SYM27_CURVED.md#6-spatially-varying-mixtures-with-the-quadratic-approximation) now applies to the full stack. It proves global uniqueness in the gauge, and the following comparison. In coordinates $U_e=\exp(X_e)U_{*,e}$ let $h_i$ be the local cost with its constant and linear terms removed at zero. Include the artificial costs $(|X_e|-\pi)_+^2$ outside the Haar chart. Let $q_i$ be their quadratic parts. For any weights $0\le\theta_i\le1$ induced by a function on final cells with small enough nearest-neighbor variation,
$$
 \sum_i\big((1-\theta_i)q_i(X)+\theta_i h_i(X)\big)\ge c\|X\|^2
                         \qquad (X\in\mathbb R^D).                       \tag{6}
$$
The constants hereafter may depend on $J,A$.

## 3. Analytic variations without differentiating a singular polar map

Fix a real background $V_0$ as in §1 and its real stationary field $\bar U$. Write $V'$ for a nearby final field and initially treat the shifts $Z_e$ of the free link centers as independent small parameters. They will be set to $\log(U_{*,e}(V')\bar U_e^{-1})$. Use parameters $\xi$ consisting of these $Z_e$ and the left coordinate changes of $V'$ from $V_0$. For each free link choose a smooth function $\chi_e(X)$ equal to one if all coordinates in a fixed neighborhood have lengths $\le r/2$ and zero if any has length $\ge r$. Include the link itself and every input of every polar average depending on that link. The small fixed $r>0$ is chosen so all such averages are bounded away from zero whenever the entire corresponding set of inputs is small. Make the substitution
$$
          U_e=\exp(X_e)\exp(\chi_e(X)Z_e)\bar U_e .                     \tag{7}
$$
For real changes of small enough supremum norm this is a change of variables on the product principal charts. In the old log chart it is the identity plus a correction of Lipschitz constant $O(\|\xi\|_\infty)$ in supremum norm. Indeed each moving component lies within a fixed compact subchart, where the exponential and inverse have bounded derivatives. Extend by the identity correction in each component when that component has length at least $r$. The corresponding map on all of $\mathbb R^D$ is bijective by the contraction principle for its inverse, and membership in the product principal balls is preserved in both directions. The chart boundaries have measure zero.

If a polar map contains a moved link with nonzero cutoff, all its inputs are near the regular reference and depend analytically on $\xi$ on a uniform complex polydisk. If every relevant cutoff is zero, its value is fixed as $\xi$ varies. In particular a zero polar denominator causes no differentiability problem in these variables. For each actual local summand in (1) after (7), subtract its value and first differential in $X$ at zero. Call the result $h_i(\xi,X)$ and its quadratic part $q_i(\xi,X)$. Artificial costs are unchanged. At the true stationary shifts the sum of the subtracted linear terms vanishes. These functions are local, and analytic in $\xi$ for every fixed real $X$. At the origin in $X$ their dependence on $X$ is analytic as well since the cutoffs are constant there.

Use the notation $|X|_i$ for the Euclidean norm of the coordinates in a fixed neighborhood of term $i$, enlarged to include all cutoff dependencies. Uniformly in a sufficiently small parameter polydisk,
$$
 \begin{aligned}
 |h_i(\xi,X)-h_i(0,X)|+|q_i(\xi,X)-q_i(0,X)|
      &\le C\|\xi\|_\infty |X|_i^2,\\
 |h_i-q_i|&\le C |X|_i^3,\qquad
 |h_i-q_i-p_{3,i}|\le C |X|_i^4 ,
 \end{aligned}                                                        \tag{8}
$$
where $p_{3,i}$ is the cubic Taylor part. Use Taylor's formula when $|X|_i$ is small and boundedness of the original summands and their parameter derivatives elsewhere, with the explicitly subtracted polynomials. For the artificial term the same bounds follow directly. Thus (6) persists for the real parts on this polydisk, reducing $c$ if necessary.

### The change in volume

In the left tangent frame the derivative of (7) is block diagonal in the unshifted exponential derivatives $L_e$ plus rows of rank one given by $(\operatorname{Ad}\exp X_e) Z_e\,d\chi_e$. Here $L_e Y=(d\exp)_{X_e}(Y)\exp(-X_e)$. Consequently the volume element on the free links is
$$
       (2\pi^2)^{-m}\left(\prod_e J(X_e)\right)\det(I+B)\,dX,
 \qquad
 J(x)=\mathbf1_{|x|\le\pi}\left(\frac{\sin |x|}{|x|}\right)^2 .          \tag{9}
$$
Here the matrix $B$ in the Jacobian is indexed by free links, distinct from the polar map. Its entries are
$$
 B_{ef}=\partial_{X_f}\chi_e\big[L_f^{-1}
                         (\operatorname{Ad}\exp X_f) Z_f\big].
$$
Indeed factor the diagonal derivatives and use $\det(I+UV)=\det(I+VU)$. The inverse $L_f^{-1}$ is needed only on a compact regular subchart on the support of that derivative. Define the entry to be zero elsewhere. The determinant is positive for small real shifts by closeness to the identity. The formula for $J$ is the ordinary radial volume form of the unit three-sphere normalized by $2\pi^2$. The matrix has bounded range and row sums $O(\|\xi\|_\infty)$ independent of volume. Rows vanish unless the neighborhood contains a transition away from the inner ball. Thus for any principal minor and $Y=\sqrt b X$,
$$
 |\det B_{T,T}|\le
         \prod_{e\in T}\left(C b^{-1}|Y|_e^2\right),\qquad
         |J(Y_e/\sqrt b)-1|\le C |Y_e|^2/b .                            \tag{10}
$$
The first inequality follows from the row norm bound and the lower bound on a neighboring $|X_f|$ at a transition. The principal minor factors across separated sets. These estimates hold for complex $\xi$ with $X$ kept real.

## 4. A finite family of local factors

Set $\sum_i q_i(\xi,Y)=Y^\top H(\xi)Y/2$ and $C(\xi)=H(\xi)^{-1}$. At zero parameters $H$ is a real, uniformly positive, bounded finite-range matrix. On the parameter polydisk it and its inverse change by $O(\|\xi\|_\infty)$ in a fixed exponential norm, by bounded local derivatives and the inverse identity. In particular all principal submatrices of $C(0)$ have eigenvalues in a common compact subinterval of $(0,\infty)$. Their complex perturbations have uniformly bounded inverses there, after decreasing the radius. Gaussian expectations with a complex covariance sufficiently close to these are the ordinary real integrals of the complex Gaussian density with analytic determinant branch from the positive real axis. The real part of the precision stays uniformly positive. Marginalization and factorization across direct sums hold by Gaussian integration or analytic continuation.

On the final cells take translates $w_a(i)$ of the normalized indicator of a large fixed box, evaluated at the cell assigned to term $i$. Periodize these functions and sum over all translates $a$. Then $\sum_a w_a(i)=1$ and the sum of **any** subset has the variation required by (6). Define
$$
 D_a(Y)=b\sum_i w_a(i)(h_i-q_i)(\xi,Y/\sqrt b),\qquad f_a=e^{-D_a}-1.
$$
Include also factors $g_e=J(Y_e/\sqrt b)-1$ and principal minor labels for the determinant in (9). A label has a fixed support of bounded size, consisting of the input links of its factor or of the row of $B$. Enlarge the supports to include all local parameter dependencies. At most a fixed number of supports cover a given coordinate, with all constants depending on the chosen box width. Set
$$
 W_S(Y)=\prod_{a\in S_1} f_a\prod_{e\in S_2}g_e\,
                                      \det B_{S_3,S_3},
$$
for a selected set of labels $S=(S_1,S_2,S_3)$ of the three kinds. Use one for an empty minor. This product factors over separated subsets of labels. Write $\mathcal P(S)$ for the union of the free-coordinate supports and $n=|S|$.

For true stationary shifts at real nearby fields, extracting the Gaussian integral, using (9) and expanding each factor and determinant gives
$$
 I_b(V')=e^{-b\mathcal T(V')}(2\pi^2)^{-m}
       (2\pi/b)^{D/2}(\det H)^{-1/2}\,\mathcal Z,\qquad
                \mathcal Z=\sum_S \mathbb E_{C(\xi)} W_S .             \tag{11}
$$
The same expression for $\mathcal Z$ makes sense for independent complex shifts. We control its logarithm before substituting the stationary shifts. All expansions in (11) are finite. The integrability of the individual terms, even after changing the relevant entries of the covariance, is established next.

## 5. A bound stable under partial Gaussian decoupling

Write $P=\mathcal P(S)$ for the selected coordinates. If a symmetric covariance $C'$ on $P$ is within a sufficiently small fixed operator norm distance of $C(0)_{PP}$, then
$$
       \int | W_S |\,|d\gamma_{C'}|\le (K/\sqrt b)^n .                \tag{12}
$$
For a one-label set the absolute value of the **expectation** is at most $K/b$. Constants are uniform for complex $\xi$ in a small fixed polydisk.

To prove (12), first use the real unperturbed marginal. Its quadratic exponent is the minimum of the full real quadratic form over the omitted variables by the Schur complement. For any $A'\subset S_1$, $D_a$ with $a\in A'$ depends only on $P$. At $\xi=0$ it follows by minimizing (6) over the exterior that
$$
   \tfrac12 Y_P^\top (C(0)_{PP})^{-1} Y_P+
               \sum_{a\in A'} D_a(0,Y_P)\ \ge c\|Y_P\|^2 .           \tag{13}
$$
Here $\theta_i=\sum_{a\in A'} w_a(i)$, and the scaling of (6) is by $b$. A small covariance change alters the inverse by a small fixed amount. Equation (8) and the bounded overlap of the summands imply that changing the parameters changes the last sum in (13) by at most $C\|\xi\|_\infty\|Y_P\|^2$. Thus (13) still holds with real parts and a smaller positive constant. Determinant prefactors of the marginal are bounded by $K_0^n$ since $\dim P\le C n$.

Use $|e^{-z}-1|\le |z|(1+e^{-\operatorname{Re}z})$, expand the last factors and apply (13) to every subset. The remaining $|D_a|$ are bounded by $K b^{-1/2}|Y|_a^3$ by (8). For the other labels use (10). Each local power of a norm is bounded by a constant times $\exp(\epsilon |Y|_a^2)$, with any chosen positive $\epsilon$. Choose it small relative to the bounded multiplicity and the remaining Gaussian decay. Integration now proves (12) including all factors exponential in $n$ in the constant $K^n$. The same proof allows one extra factor $1+\|Y_P\|^2$, at the cost of increasing $K$.

For a single exponential factor, expand once more:
$$
 |e^{-z}-1+z|\le |z|^2(1+e^{-\operatorname{Re}z}).
$$
The remainder costs $K/b$ by the same argument. The contribution of $b^{-1/2}\sum w_a p_{3,i}(\xi,Y)$ in $D_a$ vanishes against every centered Gaussian here by oddness. The fourth-order bound of (8) handles the rest. The other two kinds of singleton obey $K/b$ directly. This proves the improvement for expectations. It also explains why mere absolute values at first order would lose a power of $b^{1/2}$.

## 6. An exactly factorized expansion

Distances are measured on the final torus with finitely many types of label per cell. Give each label its base cell and enclose every support in a fixed ball there. Choose a large constant $L$ greater than twice the support radius. Connect any two selected labels whose base distance is at most $L$. The resulting components have disjoint supports. For every unordered pair of individual free coordinates $i,j$ belonging to different components, multiply the two matching covariance entries $C(\xi)_{ij},C(\xi)_{ji}$ by one complex variable $z_{ij}$. Do this only for the covariance marginal on $P$.

There is a fixed $\lambda>0$ such that throughout
$$
                    |z_{ij}|\le e^{\lambda d(i,j)}                     \tag{14}
$$
the modified marginal satisfies (12). Indeed the original kernel decays exponentially, and the two coordinates belonging to different components have distance at least $L$ less twice the support radius. Taking $\lambda$ less than a quarter of the decay exponent, the sum of absolute changes in any row and column tends to zero with $L$ uniformly in the volume and in $S$. Choose $L$ large enough for (12) with room to spare. The Gaussian expectation is analytic in these variables there, including slightly larger radii at each finite volume. Expand it at zero and evaluate at all ones. By the multivariable Cauchy bound a term with nonnegative powers $n_{ij}$ is at most
$$
           (K/\sqrt b)^n \exp\!\left(-\lambda
                                   \sum_{ij}n_{ij}d(i,j)\right).       \tag{15}
$$
There is only a finite number of variables at fixed volume, so this sum converges absolutely.

For each free coordinate in a component choose a containing label there by a fixed order. Assign every variable of positive power to the two chosen labels of its endpoints, adding an edge between those labels. The resulting graph contains all the previous edges of length at most $L$. Each Taylor coefficient factors over its connected components. In computing that coefficient we can first set all variables of power zero to zero. Between different components of the resulting graph the covariance now vanishes, the selected local factors split, and the principal minor is block diagonal. Marginalizing over any unused variables does not alter the other entries. Thus each factor is exactly the coefficient computed on its own set of labels. The original labels chosen for the two endpoints remain the same after this restriction because each entire short-edge component stays together.

Call a nonempty set of labels $X$ a polymer, with weight $a(X)$ equal to the sum of all terms on exactly that set giving a connected graph as above. The compatibility condition is that all distances between labels of different polymers exceed $L$. In particular no label is repeated. We have proved the exact identity
$$
                 \mathcal Z=\sum_{\text{compatible families}}
                                      \prod_X a(X),                   \tag{16}
$$
including weight one for the empty family. No independence assumption on the original Gaussian or on the Wilson action is being made.

### Summability with a distance weight

For a finite set of labels let $\ell(X)$ be the minimum total length of a spanning tree on their base cells, taking a singleton length to be zero. For some $s>0$ and any fixed $a>0$, after increasing $b_0$,
$$
       \sup_x \sum_{X\ni x}|a(X)|\,
                           \exp(s\ell(X)+a|X|)\le K_a/b.               \tag{17}
$$
Here $x$ is a label. We give the counting details to keep track of volume dependence.

In a connected term a short edge costs at most $L$ in length. An added edge between labels has length at most the distance in (15) plus twice the support radius. Choosing a spanning tree therefore allows the factor $e^{s\ell(X)}$ to be absorbed by a constant per label and half of the distance penalty in (15). Group the long variables by their assigned label pairs. Each pair has boundedly many variables, so summing all their powers with at least one positive exponent costs at most $K e^{-\lambda' d(x,y)}$ for fixed $\lambda'>0$. This follows by expanding the finite product of geometric sums with ratios $e^{-\lambda d(i,j)/2}$ and subtracting one. Short edges are already present. Sum the resulting connected graphs by bounding each by the sum over its spanning trees. For long edges outside the tree the product of the factors $1+K e^{-\lambda' d}$ is at most $e^{K' n}$ since the sum of these edge weights from any label is uniformly bounded. Short edges outside the tree are deterministic. Thus the total is bounded by
$$
        (K''/\sqrt b)^n\sum_{\mathcal A\ {\rm tree\ on}\ X}
                    \prod_{\{x,y\}\in\mathcal A}
             \left(\mathbf1_{d(x,y)\le L}+K e^{-\lambda'd(x,y)}\right).
$$
Summing the positions of a labeled tree from the leaves towards a root costs at most $C^{n-1}$. For sets of size $n\ge2$ containing the root, divide by $(n-1)!$ and use at most $n^{n-2}$ labeled trees. This is bounded by a constant to the $n$th power. The sum from $n=2$ upwards is $O(1/b)$. For the singleton use the last assertion of §5. This proves (17).

## 7. Logarithm and local derivatives

For clarity we give the convergence argument for (16). Let $X\sim X'$ mean incompatibility, including self-incompatibility. In the exponential generating series with ordered labels $X_1,\ldots,X_r$, the indicator of compatibility is the product over pairs of $1-\mathbf 1_{X_i\sim X_j}$. Expanding into graphs and grouping connected components gives the connected graph series for $\log\mathcal Z$, with factor $1/r!$. For each fixed tuple its absolute connected coefficient before this factor is at most the number of spanning trees in the incompatibility graph. To see this, strictly order the edges of that graph. Group its connected subgraphs by the minimum spanning tree found by adding available edges in that order. A subgraph in a group contains the tree, and the permitted extra edges are exactly those later than every tree edge on the path between their endpoints. Within the group they can be included independently, so the sum of alternating signs is zero or a sign.

Let $\mathcal D$ be the diameter of the union of all label bases in a connected tuple. Then
$$
                  \mathcal D\le\sum_i\ell(X_i)+(r-1)L .
$$
Absorb $e^{s\mathcal D}$ by replacing the absolute weights with $w(X)=|a(X)|e^{s\ell(X)+sL}$. From (17),
$$
             \sum_{Y\sim X}w(Y)e^{|Y|}\le |X|                         \tag{18}
$$
for sufficiently large $b$, since the neighborhood of one label has bounded size. There is room for a factor of two on the left by increasing $b_0$. The tree sum rooted at a specified polymer and truncated at height $h$ is bounded by the iteration $T_0(X)=w(X)$,
$$
 T_{h+1}(X)=w(X)\exp\left(\sum_{Y\sim X}T_h(Y)\right).
$$
The exponential accounts for unordered branches, equivalently the factorials after distributing the other ordered indices among them. This recursion bounds the sum with factor $1/(r-1)!$ after choosing the root index. Induction using (18) gives $T_h(X)\le w(X)e^{|X|}$. Summing over roots containing a specified label proves an $O(1/b)$ bound for all absolute cluster terms touching that label with the diameter factor. The argument remains true with a fixed additional exponential in the total label count by (17). The connected series converges absolutely even with all activities multiplied by a common complex number of modulus slightly above one. Its exponential agrees with (16) near zero by the graph identity and hence at one by analyticity. This proves the analytic choice of log and $|\log\mathcal Z|\le C M/b$.

### Dependence on the external parameters

A parameter coordinate $i$ is assigned its final cell. There is a common nonnegative majorant $A(X)$ satisfying (17) in place of $|a(X)|$ for which, on a smaller parameter polydisk,
$$
  |a(X)|\le A(X),\quad
  |\partial_i a(X)|\le A(X)e^{-s' d(i,X)},\quad
  |\partial_i\partial_j a(X)|\le
             A(X)e^{-s'\max(d(i,X),d(j,X))}.                          \tag{19}
$$
Here $d(i,X)$ is the distance to the nearest label of $X$. For nearby coordinates ordinary Cauchy estimates in the parameter suffice. For a parameter outside every factor's dependency set in $X$, only the Gaussian marginal varies. The matrix $\partial_i H$ is supported in a bounded neighborhood of $i$ with uniformly bounded entries for the **independent** parameters of §3. Consequently $\partial_i C=-C(\partial_i H)C$ has entries bounded by $K e^{-\rho(d(u,i)+d(v,i))}$ at $u,v$ for some $\rho>0$. Multiplication by (14) preserves an exponential bound by the triangle inequality, taking $\lambda<\rho/4$. On the selected coordinates the row and column norms of the resulting derivative are at most $K'e^{-s' d(i,X)}$.

The expectations in §5 are analytic also in an independent symmetric perturbation of the modified marginal of sufficiently small fixed operator norm, uniformly up to (14). Apply Cauchy's estimate along the direction of its derivative divided by the norm of that derivative. This gains the distance factor with (12), including the $K/b$ singleton improvement. Apply Cauchy in the graph variables as in (15) and repeat the same absolute counting bound. For two parameters first use the argument for the more distant one, then ordinary Cauchy in the other on a smaller polydisk. This proves (19), with $A(X)$ given by the tree majorants of §6 with increased constants.

Differentiating a product of $r$ polymer activities costs at most $O(r^2)$ choices, absorbed by the extra exponential in the count. For one derivative there is a factor $e^{-s'd(i,\mathcal U)}$ where $\mathcal U$ is the union of the tuple. For two there is at least
$e^{-s'\max(d(i,\mathcal U),d(j,\mathcal U))}$. With a smaller exponent we can extract $e^{-c d(i,j)}$ using the already bounded diameter moment, since $d(i,j)\le d(i,\mathcal U)+d(j,\mathcal U)+\mathcal D$. Retain a factor $e^{-c d(i,\mathcal U)}$ for summation, bounded by $\sum_{x\in\mathcal U} e^{-c d(i,x)}$. The rooted bounds and summation over positions thus give
$$
                  |\partial_i\log\mathcal Z|\le C/b,\qquad
      |\partial_i\partial_j\log\mathcal Z|\le (C/b)e^{-c d(i,j)} .
$$

Substituting $Z(V')$ now preserves these bounds. The first derivatives of the stationary map are exponentially decaying uniformly also on a smaller complex polydisk, by the differentiated contraction of §2. Its second derivative for an output at $x$ and inputs $e,f$ is bounded by $C e^{-c\max(d(x,e),d(x,f))}$ by Cauchy applied to the derivative in the farther input. The chain rule gives only summable convolutions, using a smaller exponent. For the log determinant in (2), the independent parameter argument is even shorter. The spectrum at the real center is bounded above and below, and the relative perturbation is small. Thus the analytic log determinant is $O(M)$. Its first derivative is $\operatorname{Tr}(C\partial_i H)$ and the second is
$$
 \operatorname{Tr}(C\partial_i\partial_j H)
                   -\operatorname{Tr}(C(\partial_j H)C(\partial_i H)).
$$
Locality of the differentiated input and decay of $C$ give the claimed estimates before and after substitution.

Finally at the true stationary shifts (11) holds on the real neighborhood. The original integral in (1) is analytic there in the final links, since at fixed integrated links the final pin is analytic in $V'$ with uniform bounds at fixed volume. The possible zero polar denominator involves only an integrated field. Thus the identity continues analytically to the smaller complex neighborhood. The Gaussian determinant and the convergent logarithm from (16) exhibit a nonvanishing right side. Taking the branch of the logarithm real at the center, $\mathcal R_b=-\log\mathcal Z$. This proves (2)–(3), and the classical Schur complement in §2 proves (4).

## 8. Consequences and the remaining uniformity problem

In particular this gives a derivation of the one-loop determinant for every fixed stack without a phase convention for the determinant of a gauge-singular operator. The independent tree Haar coordinates have no background-dependent density at the identity of the recentered chart. If one uses an orthogonal gauge one must retain the corresponding Jacobian. Equation (2) alone gives no sign or universal value for the running of a marginal coupling.

For clarity, a large-excursion bound at prescribed final background follows by the same proof. Fix $0<r<\pi$ and any set $A_0$ of distinct free links in the tree gauge. In the probability law of the integrated links at that background,
$$
    \Pr\bigl(|X_e|\ge r\ \text{for every }e\in A_0\bigr)
                           \le e^{-c_r b|A_0|}                         \tag{20}
$$
for sufficiently large $b$. To see this, work at zero shifts and insert the product of $1+(\exp(\epsilon b r^2)-1)\mathbf1_{\{|Y_e|\ge r\sqrt b\}}$ for $e\in A_0$. Each new marked label costs at most $e^{2\epsilon |Y_e|^2}e^{-\epsilon b r^2}$ on its support. Reserve part of the Gaussian decay of (13) for this cost, choosing $\epsilon$ small. The marked bound is uniform also with the covariance modifications (14). Thus each marked label supplies $O(e^{-\epsilon b r^2})$, which is smaller than $K/b$ for large $b$. In the difference between the logarithms with and without the insertion, only clusters containing a new label survive. The rooted estimate bounds this difference by $C |A_0|/b$. Exponential Markov gives (20) after reducing $c_r$. This controls simultaneous fluctuations at fixed $V$ and fixed depth.

The local inverse comparison in (5), the conditioning in the joint tree Hessian and the number of labels near a final cell all enter the constants. Nothing here proves that (3) or (20) stays useful when $J$ grows proportionally to the bare coefficient. Nor does a comparison conditional on regular $V$ control the integral of the complementary final backgrounds. Those are issues for a multiscale estimate, before any use of [the two-period mass-gap criterion](WILSON_SMALL_EXIT.md).
