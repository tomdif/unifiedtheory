# Earlier decay of conditional dependence for Wilson probes

30 December 2026 (New York) · Proof for review · [Previous endpoint](WILSON_DENSE_PROBE_TAILS.md) · [Distant bands](WILSON_REMOTE_PROBES.md) · [Path bound](WILSON_PROBE_PATHS.md) · [Checks](scripts/check_wilson_paired_probe_decay.py) · [Record](data/wilson_paired_probe_decay.json) · [Lean deductions](UnifiedTheory/Audit/WilsonPairedProbeDecay.lean)

**Update on the application.** At one fixed physical size the saving in (11) would [eliminate every finite excitation](WILSON_PROBE_SCALE.md#4-why-the-order-of-limits-matters) under the rough trace, common-coefficient and reconstruction assumptions. The [site calculation](WILSON_GAUGE_PROBE_COST.md) extends the obstruction to (6) of that note, using this endpoint or [the earlier endpoint on wider cuts](WILSON_GAUGE_PROBE_DECAY.md). See [the separate slab argument](WILSON_PAIRED_SLAB_INFORMATION.md) for a different test.

## 1. A bound at square-root order up to a logarithm

Consider the ordinary periodic isotropic $SU(2)$ Wilson four-cube of side $r\ge6$ and density proportional to $\exp(b\sum_f\operatorname{Re}U_f)$. Use probability Haar, $d=16r^4$, and the same binary measurements as in [the original experiment](WILSON_BINARY_POSTERIOR.md). In $j$ independent uniform draws of real coordinates with replacement the answers are conditionally independent signs with means half their selected coordinates. Let $t=j/d$ and $L$ contain all indices and answers. For two lists $A,C$ of links at periodic maximum distance at least $D\ge1$ between starting vertices write
$$
  \Delta(A,C)=\mathbb E\,{\rm TV}\big(
        \mathcal L(Y_A,Y_C\mid L),
        \mathcal L(Y_A\mid L)\otimes\mathcal L(Y_C\mid L)\big).
$$

There exist absolute constants $b_0,K,K',C_0$ such that, for $b\ge b_0$,
$$
 \boxed{\displaystyle
 K\sqrt{b\log b}\le t\le b,\quad
 R=\left\lceil K'\sqrt{b/t}\,\log b\right\rceil
 \quad\Longrightarrow\quad
 \Delta(A,C)\le C_0 |A| R^4\exp(-D/R).}                          \tag{1}
$$
The same proof for $t>b$ uses radius $R=\lceil K'\log b\rceil$ and the threshold parameters at $t=b$ for deciding which links are exceptional. Only the lower endpoint of (1) is needed here.

For $b\asymp\log r$ this brings the sufficient terminal density down from $65536b$ to $K\sqrt{b\log b}$. It requires wider spacing of the time bands, still only a power of $\log r$. Section 7 records the precise change to the mass criterion. The result is about the field **given many observations**. It is averaged over the actual observations and does not require a bound uniform over arbitrary external fields.

The main step is to keep the midpoint of two posterior samples fixed. The part of the paired action that depends on half their difference is even. Consequently the Hessian error in a small ball is quadratic in its radius. The radius can be of order $\sqrt{t/b}$. A second step is needed because many links on a large cube can violate the small-ball condition. We keep the exceptional variables and one layer of neighbors, integrate the uniformly convex interior and bound interactions among the retained variables.

## 2. Midpoints and the exceptional set

Draw two independent samples $Y^+,Y^-$ given $L$. At each link use real quaternion coordinates and put
$$
   u=\frac{Y^++Y^-}{|Y^++Y^-|},\qquad
   x=\tfrac12(Y^+-Y^-),\qquad
   Y^\pm=\sqrt{1-|x|^2}\,u\ \pm x,\quad x\in u^\perp,\quad |x|<1.
$$
Antipodal pairs have measure zero. The product of the two Haar measures is a constant times
$$
               d\sigma(u)\sqrt{1-|x|^2}\,d^3x
$$
where $d^3x$ is Lebesgue measure on $u^\perp$. Indeed the angle $\theta$ of the original two vectors has density proportional to $\sin^2\theta$. Put $|x|=\sin(\theta/2)$. The radial density is proportional to $|x|^2\sqrt{1-|x|^2}$. Orthogonal symmetry makes the ordered unit frame $(u,x/|x|)$ uniform at fixed radius. Exchanging the two links sends $x$ to $-x$ with $u$ unchanged.

Write $s=\min(t,b)$, choose fixed small positive constants $c_1,c_2$ in that order and put
$$
              \delta=c_1s/b,\qquad a^2=c_2s/b,\qquad a<1/20.
$$
They will be chosen to make $\delta$ small in the Hessian estimate and $a^2$ sufficiently small relative to $\delta$. Write $n_{e,k}$ for the four visit counts at a link and $z_{e,k}$ for twice the empirical mean of the signs, using zero for no visits. Use the unmodified estimates without clipping. A link is **bad** if any of the following holds.

* A count is outside $[t/2,2t]$ or $|z_e-u_e|>1/200$.
* $|x_e|>a$.
* Some incident face has $|1-U_f(u)|>\delta$, evaluating its holonomy on the midpoint links.

All bad marks are preserved by every individual exchange. For fixed data and midpoints they restrict the remaining variables only through separate radius tests. In particular a link declared bad by the first or third test has no radial constraint from that declaration.

### Joint probability

For any $m$ prescribed distinct links,
$$
     \Pr(\text{all marked bad})\le p_*^m,
           \qquad p_*=C_1\exp(-c_3s^2/b) .                       \tag{2}
$$
The constants are absolute, and no union over the ambient volume is made. To see this, at a link and on its incident faces consider the following primitive failures.

1. A count is too large or too small.
2. With a count in range some coordinate estimate differs from its true value in either copy by more than $a/40$.
3. One of the two true face chords on an incident face exceeds $\delta/2$.

If none occur then $|Y^\pm_e-z_e|\le a/20$, $|x_e|\le a/20$ throughout that neighborhood and $|u_e-z_e|\le a/20+|x_e|^2<1/200$. The average of the two ordered products on any incident face differs from $U_f(u)$ by at most $C a^2$. Expand the four factors using $\sqrt{1-|x|^2}\,u\pm x$. Terms odd in the differences cancel, and replacing each radial coefficient by one costs at most $|x|^2$. Conjugation for reversed orientations is linear. Choose $C c_2\le c_1/2$. All three bad tests are then passed.

Extract a fixed positive fraction of the prescribed links whose radius-two neighborhoods are disjoint, by the bounded number of links in a radius-four ball. Choose a witness for each, with a fixed finite number of choices, and retain a fixed fraction of a single type, separating the two copies and the two count tails. For $k$ specified coordinate lows or highs use a binomial Chernoff bound on their total count of mean $kt$ to get $e^{-ckt}$. In a single copy the law of the field and data is the original joint law. Conditional on field and indices, signs on distinct selected coordinates are independent. The second type therefore has bound $(2e^{-ct a^2})^k$ by the bounded sign estimate. The third type has bound $(2^{3/4}e^{-b\delta^2/32})^k$ by [the simultaneous face moment](WILSON_FACE_LAPLACE_ORDER.md#1-bound) at $u_f=1/4$. All three exponents dominate a positive multiple of $ks^2/b$. Summing the finite choices and adjusting constants proves (2). No multiplication of probabilities across copies or across failure types is used.

## 3. Convexity on the variables to be integrated

Two links are adjacent when they share a plaquette. Define $W$ to contain the two target lists $A,C$, all bad links and all neighbors of bad links. Let $I$ be its complement, and $V\subset W$ the retained links adjacent to $I$. Every link of every face touching $I$ is good. Indeed a bad link on that face would put every other link there in $W$. Thus $V$ is good, and every variable in $I\cup V$ lies in its radius-$a$ ball.

Fix the data, midpoints and bad marks. In the conditional density, let $\Phi(x_I;z)$ be the negative log of the pair factors on $I$ including their Jacobians and all faces touching $I$, with $x_V=z$ fixed. Drop constants and all factors depending on $W$ alone. The domain of integration for $I$ is exactly a product of radius-$a$ balls in the indicated tangent planes. Here product refers to the domain and reference measure. The density couples neighboring links. For all $|z_e|\le a$ and all points of the domain we claim
$$
       \nabla_I^2\Phi\succeq c t\,\mathbf1,\qquad
    \max_{i\in I}\sum_{j\in I,\ j\ne i}
                    \|(\nabla_I^2\Phi)_{ij}\|\le C b.              \tag{3}
$$
All off-diagonal blocks are restricted to adjacent links. The mixed derivatives between $I$ and $V$ have the same finite range and $O(b)$ bound.

For one link write $F(y)=-\sum_{k,\text{visits}}\log(1+\sigma y_k/2)$ with $\sigma$ its recorded sign. On the coordinate cube its Hessian is diagonal with entries between $n_k/9$ and $n_k$. At $y=u$ the score in each coordinate is
$$
                 \partial_k F(u)=n_k(u_k-z_k)/(4-u_k^2).
$$
Consequently the Hessian at zero of $F(Y^+)+F(Y^-)$ in a direction $v\perp u$ is
$$
       2v^\top F''(u)v-2\langle F'(u),u\rangle |v|^2
            \ \ge\ \big(1/9-4/(3\cdot200)\big)t |v|^2 .
$$
The negative log Jacobian $-\tfrac12\log(1-|x|^2)$ is convex. On a fixed small ball all derivatives of order up to four of the composed pair likelihood log are bounded by $Ct$ for good counts. The pair is even, so its third derivative at zero vanishes and the Hessian error at radius $a$ is at most $Ct a^2$.

For a face with four variables $v$ write $P(v)$ for the quaternion product in its positive copy, so the other is $P(-v)$. Its negative log pair weight up to a constant is
$$
             \tfrac b2\big(|P(v)-1|^2+|P(-v)-1|^2\big).
$$
The Hessian at zero in direction $w$ is
$$
        2b|P'(0)w|^2+
        2b\langle P(0)-1,P''(0)[w,w]\rangle\ \ge -C b\delta |w|^2 .
$$
All four variables here start at zero, **including any retained boundary variables in this face**. Its fourth derivative is at most $Cb$ on a fixed small product ball. Evenness gives a Hessian error at most $Cb a^2$ anywhere in the product of the four small balls, before restricting to interior directions. There are six incident faces per link. Choose $c_1$ and then $c_2$ small enough that the total adverse contributions $C b(\delta+a^2)+Ct a^2$ consume at most half the likelihood lower bound. This proves (3) since $s\le t$. The mixed upper estimates follow from the same bounded stencil derivatives.

## 4. Interaction after integrating the interior

Write $\ell=\sqrt{b/s}\ge1$ and
$$
       H(z)=\log\int_{|x_i|\le a,\ i\in I}e^{-\Phi(x_I;z)}\,dx_I.
$$
If $I$ is empty take $H$ constant. Otherwise the integration domain is independent of $z$. Flipping the integration variables shows $H(-z)=H(z)$. For $i,j\in V$ with $d(i,j)>2$ we claim
$$
         \|\partial_i\partial_j H(z)\|
                \le C\,\frac{b^2}{t}\exp(-c\,d(i,j)/\ell).        \tag{4}
$$
Here and below $d(i,j)$ denotes distance between link starts, distinct from the dimension $d$. The two derivatives on the left are boundary derivatives in the linear midpoint coordinates. By differentiating the finite integral, the direct mixed action term is zero at this distance. What remains is the covariance of the two interior functions $\partial_i\Phi$ and $\partial_j\Phi$ in unit boundary directions. Their interior gradients have norms at most $Cb$ and supports within distance one of their respective starts.

We give details of the required covariance estimate, including the hard balls. For background on weighted covariance bounds see [Menz](https://arxiv.org/abs/1402.5160) and on the covariance formula see [Johnsen](https://arxiv.org/abs/1703.10011). The argument here uses the [finite-dimensional gradient flow calculation](WILSON_LOCAL_TRANSPORT_FIELD.md#2-flow-estimates) with a symmetric quadratic weight error.

### A whole-space approximation with unchanged inter-link bounds

Extend each face term touching $I$ in **all four** of its tangent variables. Take the second Taylor polynomial at zero and add the remainder times a smooth even cutoff equal to one on the Euclidean ball of radius $2a$ and zero outside radius $4a$. This agrees with the face throughout its required product of four balls. The remainder and its first two derivatives on the larger ball are $O(b a^{4-k})$ at derivative order $k\le2$ by evenness and the fourth derivative bound. The cutoff derivatives cost $O(a^{-k})$. Thus the Hessian perturbation is $O(ba^2)$ globally. The same construction for the one-link likelihood and Jacobian costs $O((1+t)a^2)$. Their quadratic parts retain the lower estimates in §3. Choose the fixed constants there small enough for these enlarged absolute factors as well. The extended Hessian still satisfies (3), with different absolute constants. Boundary arguments are frozen only after this extension. Gradients of the boundary scores in the interior variables retain the same support and $Cb$ bounds.

To restrict back to the balls add $m\sum_{i\in I}\chi(|x_i|^2)$ to the extended potential, with $\chi$ smooth convex nondecreasing, zero through $a^2$, strictly positive above it and linear for large arguments. Such a function is obtained by integrating twice a nonnegative smooth bump positive throughout $(a^2,2a^2)$. This adds only positive semidefinite diagonal blocks to the Hessian. For each fixed $m$ the drift is globally Lipschitz, and the Hessian has all positive-order derivatives bounded, allowing constants depending on $m$. The following estimate is independent of that diagonal upper bound. The resulting laws converge by dominated convergence to the ball-restricted law as $m\to\infty$ at each finite volume, also for products of the boundary scores since the unpenalized extension has quadratic confinement and the scores have at most linear growth.

### A spatially weighted derivative estimate

Write $U$ for a penalized potential, $\mu$ for its normalized law. Use the diffusion $dX_v=-\nabla U(X_v)\,dv+\sqrt2\,dB_v$ and semigroup $P_v$. The flow derivative satisfies $\dot J=-U''(X_v)J$ with identity initial value. Fix a source set of links $E$, and let $D_\lambda$ multiply each link block by $e^{\lambda d(i,E)}$. For a symmetric Hessian $A_0=U''(X_v)$ the symmetric part of $D_\lambda A_0D_\lambda^{-1}$ differs from $A_0$ in block $ij$ by
$$
         \big(\cosh(\lambda(d(i,E)-d(j,E)))-1\big)(A_0)_{ij}.
$$
It vanishes on the diagonal. Since the range is one and the off-diagonal block row and column sums are bounded by $Cb$, the perturbation has operator norm at most $Cb\lambda^2$ for $0\le\lambda\le1$. Take $\lambda=c'/\ell$ with $c'$ sufficiently small. By (3) the symmetric part is at least $ct/2$ times identity. Differentiating the squared weighted norm of $Jv_0$ gives
$$
              \|D_\lambda J(v)D_\lambda^{-1}\|
                           \le e^{-ctv/2}.
$$
In particular the operator taking initial displacements on $E$ to displacements on $F$ has norm at most $e^{-ctv/2-\lambda d(E,F)}$.

For functions $g,h$ with bounded gradients supported on blocks $E,F$ respectively, the covariance is
$$
       \operatorname{Cov}_\mu(g,h)=
         \int_0^\infty \mathbb E_\mu
                         \langle\nabla g,\nabla P_v h\rangle\,dv .
$$
Indeed differentiate $\mathbb E_\mu[gP_v h]$ and integrate by parts, using invariance of $e^{-U}$ from the same integration by parts. Synchronous paths from different initial points converge exponentially by strong convexity, so $P_v h$ tends to its stationary mean in $L^2(\mu)$ by coupling with an independent stationary initial point. The bounded Hessian at each fixed penalty justifies differentiation of the flow by its integral equation. Smooth coefficients with bounded positive-order drift derivatives and the Gaussian tail justify the finite-time integrations, or one can first truncate the test functions in their own variables. The derivative estimate on $J$ now bounds the absolute covariance by
$$
      \frac{C}{t}e^{-c d(E,F)/\ell}
                      \|\nabla g\|_\infty\|\nabla h\|_\infty .
$$
Taking the penalty limit and using the two score supports proves (4). In particular the rate involves $\sqrt{t/b}$ for $t\le b$. Using the nonsymmetric conjugation error without taking its symmetric part would lose a power.

## 5. Exchange of the retained links

For fixed data, midpoints and marks, the density on $x_W$ is a product of separate, even one-link factors with the radial restrictions, the original pair face factors entirely in $W$, and $e^{H(x_V)}$. We will allow free exchange of $x_e\mapsto -x_e$ on entire connected components. No value of a true bad link occurs in the integrated face factors.

Order $V$ deterministically. For $i\in V$ let $z_{i,k}$ keep the values on predecessors of $i$ within distance $k$ of $i$ and put all other values zero. Write $e_i z_i$ for filling just block $i$. Set
$$
      B_{i,k}= H(z_{i,k}+e_i z_i)-H(z_{i,k}).
$$
These functions are invariant under simultaneous reversal on their supports by evenness of $H$. At maximum radius the sum over $i$ telescopes to $H(z)-H(0)$. Start at $R$ as in (1). Keep $B_{i,R}$ as a local term and for $k>R$ use the successive differences $F_{i,k}=B_{i,k}-B_{i,k-1}$. By (4),
$$
        |F_{i,k}|\le C\, (b^2/t)(1+k)^4 e^{-c k/\ell}.            \tag{5}
$$
Indeed add the newly included predecessor blocks one by one. The resulting rectangle difference is bounded by (4) times the product of the lengths of that block and $z_i$, each at most $a<1$. All straight interpolations stay in the product balls. There are at most $C(1+k)^4$ links on the shell. No enumeration of all subsets of the shell is needed.

Join any two distinct retained links at distance at most $2R$. This puts each support of a local term and each entirely retained face in one component. For each tail factor $F=F_{i,k}$ set $h_F$ to its minimum over independent sign reversals of all blocks of its support. As in [the two-copy cancellation](WILSON_BINARY_POSTERIOR.md#3-the-two-copy-cancellation), augment the density with an indicator having the two weights
$$
                    e^{h_F},\qquad e^F-e^{h_F}.
$$
Conditionally on the retained variables take these choices independently. In the second case join the support into a clique. Its conditional probability is bounded by
$$
             w_k=C\, (b^2/t)(1+k)^4 e^{-c k/\ell}                 \tag{6}
$$
by (5) and $1-e^{-y}\le y$ for $y\ge0$. We may join the entire retained ball of radius $k$ about $i$ in this case. All estimates concern a finite lattice, so the expansion ends at the maximum needed radius.

Reversing all blocks of a component preserves the augmented law. Absent weights are invariant under every reversal. A present term is reversed as a whole, preserving both $F$ and $h_F$. The local factors have the same symmetry. The radial domains and Lebesgue measures are preserved. The bad marks, retained set and graph on which this transformation is based stay fixed. If no component meets both $A$ and $C$, reverse all components meeting $A$. Otherwise do nothing. This is a measure-preserving involution on the augmented **marginal** after integrating $I$. The targets were kept in $W$, so no coupling of the eliminated variables is needed. On success this exchanges $Y_A^+$ with $Y_A^-$ and fixes $Y_C^+$. Before transformation the two copies are independent given $L$. Thus the mean TV in (1) is at most the unconditional probability of a connection between the target lists.

## 6. Counting connections

On a connection take a shortest path with $m\ge1$ edges from the list $A$ to the list $C$. No internal vertex belongs to either target list. Every internal vertex thus belongs to the closed star of a bad link. Nonconsecutive vertices have distance greater than $2R$ since each closer pair in $W$ is joined directly. For a hop longer than $2R$ designate an active ball giving it. No active ball need be counted twice on this path since each is a clique.

Fix the vertices and the long-hop designations. For the odd-numbered internal vertices, at positions $1,3,\ldots<m$, there are at most $19$ choices each of a bad link in their closed star. Such bad links are distinct since their selected vertices are at distances greater than $2R$ and $R>2$. By (2) the probability cost is at most $(19p_*)^{\lfloor m/2\rfloor}$. For the long hops multiply by the product of their $w_k$ from (6). This last bound is conditional on the midpoints, marks and retained values, and holds uniformly there. A designation that is not defined for some values of these data cannot give the requested path there. Thus using (2) after integrating is valid even though the graph depends on the same sample.

Weight each step by the exponential of its length divided by $R$. From a given vertex, summing over all next vertices and possible designations costs at most
$$
    B_0=C R^4+
       C(b^2/t)\sum_{k>R}(1+k)^{12}\exp(2k/R-c k/\ell)
                                   \le C'R^4 .                    \tag{7}
$$
For a long hop there are at most $C(1+k)^4$ possible centers whose ball contains the current vertex and at most that many possible next vertices per ball. For $K'$ sufficiently large the exponential is at most $e^{-c k/(2\ell)}$. Its polynomially weighted sum is at most $C\ell^{13} e^{-c R/(4\ell)}$. Use $\ell\le\sqrt b$ and choose $K'$ so the second term is at most one for large $b$. Now choose $K$ in (1) large enough that $19p_*B_0^2\le1/2$ by (2) and $R\le C\sqrt b\log b$. Increase $b_0$ so $K\sqrt{b\log b}\le b$.

Every successful path has total length at least $D$. After applying the probability bounds to simple shortest paths we may sum their weights over all possible walks. This gives
$$
 \Pr(A\leftrightarrow C)
 \le |A| e^{-D/R}
     \sum_{m\ge1} B_0^m (19p_*)^{\lfloor m/2\rfloor}
 \le |A|e^{-D/R}(2 B_0+1).
$$
The series separates into odd and even lengths with common ratio at most $1/2$. This completes (1).

## 7. How much of the bare path criterion this settles

Use $b\asymp\log r$ and put
$$
 t_* = K\sqrt{b\log b},\qquad n_*=\lceil d t_*\rceil,\qquad
 R_*=\left\lceil K'\sqrt{b/t_*}\log b\right\rceil,\quad
 w=\lceil1024 R_* \log r\rceil,\qquad
 k=8\left\lfloor\frac{r}{8w}\right\rfloor .
$$
Thus $w=O((\log r)^{5/4}(\log\log r)^{3/4})$. Use the $k$ full spatial cuts at times $\lfloor ir/k\rfloor$ as in [the bare comparison](WILSON_NOISY_BANDS.md#4-from-many-noisy-measurements-to-the-unobserved-band-law). Their spacing is at least $w$. The quarter positions are unchanged. Opposite parity lists have distance at least $w$ and the more distant parity from any link has distance at least $w/2-1$. The cyclic Markov property before observing any answers still gives zero separator error. Write $\lambda_j^{\rm far}$ for the operator norm of [the distant predictor](WILSON_REMOTE_PROBES.md#1-a-variance-inequality), using the orbits of these two lists.

For $j\ge n_*$, (1) and $R\le R_*$ give mean conditional TV at most $r^{-500}$ for one link against its more distant list, and at most $r^{-900}$ for the even union against the odd union, eventually. Indeed the prefactors are bounded by a fixed constant times $r^4 R_*^4$. For each scalar coordinate, disintegrating the first TV estimate bounds the expected absolute shift of its mean upon additionally observing the far list by $2r^{-500}$. The magnitude of the shift is at most two. Summing second moments and taking the trace therefore gives
$$
       \mathbb E\lambda_j^{\rm far}\le4d\, r^{-500}.
$$
In particular, for $n_{\rm old}=\lceil65536 b d\rceil$,
$$
 \boxed{\displaystyle
    \Pr\left\{\sum_{n_*\le j<n_{\rm old}}
       \log(1+\lambda_j^{\rm far}/(3d))>r^{-100}\right\}
                                                   \le r^{-390}}   \tag{8}
$$
eventually by Markov's inequality. This controls the entire late part of the path on the new cut spacing. Its length as a fraction of the old probe count tends to one.

On the **same bare histories** the [typical orbit proof](WILSON_TYPICAL_ORBIT.md#6-from-observation-times-to-a-full-ordinary-history) on the interior interval $[2t_*,b/\log b]$ gives for any $\epsilon>0$
$$
      \Pr\left\{\sum_{n_*\le j<n_{\rm old}}
          \log(1+\lambda_j^{\rm inv}/(3d))
         \ge(2/3-\epsilon)\log r\,\log\log r\right\}\to1 .         \tag{9}
$$
Here $\lambda_j^{\rm inv}$ uses the full orbit. The logarithmic interval length is asymptotic to $\tfrac12\log b$. The clock time at $n_*$ is below $2t_*$ with probability tending to one by its mean and variance. Thus (8) and (9) hold simultaneously with probability tending to one.

### Remaining sufficient estimate

For the new spacing take $G$ from [the design bound (9)](WILSON_PROBE_PATHS.md#5-a-high-probability-design-event-that-deletes-the-exhibited-patches) or the unrestricted design, and fix $0<\zeta<6$. It suffices to show
$$
        \Pr\left\{G,\quad
          \sum_{0\le j<n_*}\log(1+\lambda_j^{\rm far}/(3d))
                         >(2-\zeta/3)\log r\right\}\le r^{-2}.      \tag{10}
$$
Use [the stopped inequality (1)](WILSON_PROBE_PATHS.md#1-result) with terminal time $n_*$, $p=\Pr(G)=1-o(1)$ and $\epsilon_{n_*}\le r^{-900}$. For fixed physical size $P$, $u=140\log P$ and the stated physical hypotheses, $\gamma=p^2r^{-2+\zeta/3}/8$ dominates $256u^2/k^2$ and $(r^{-2}+12r^{-900})/\gamma\to0$. Apply [heat propagation](WILSON_GUARD_PROPAGATION.md#1-a-variance-test-with-an-absolute-allowance) on the invariant subspace and [the physical implication](WILSON_NOISY_BANDS.md#5-two-routes-back-to-the-physical-test) as before.

The old large-operator obstruction and the proof of (8) thus have different implications for (10). The early estimates and this new terminal calculation leave a substantial intermediate regime. Equation (10), the physical construction and the continuum mass gap are not proved here. No extension of (1) to a sampled effective action is used.

### The remaining interval with a fixed amount of slack

For fixed $0<\zeta<6$ and sufficiently small fixed $c_\zeta>0$, put $J=\lfloor c_\zeta r^3 b^{3/4}\rfloor$. The [direct early estimate (1)](WILSON_RARE_PROBES.md#1-results-for-the-beginning-of-the-sum) at tail mass $r^{-3}$ is at most $O(c_\zeta^4 b)+o(1)$. Each of the two groups of the distant predictor has conditional covariance dominated on its own coordinates by the corresponding orbit matrix block. The squared norm of a sum is at most twice the sum of squared norms, so $\lambda_j^{\rm far}\le2\lambda_j^{\rm inv}$. Thus the sum of the upper averages of the log costs before $J$ is at most $(\zeta/6)\log r$, choosing $c_\zeta$ using the fixed upper bound on $b/\log r$. The probability of exceeding that amount is at most $r^{-3}$ by averaging on the exceedance event.

This leaves the following **open inequality** as a sufficient condition.
$$
       \Pr\left\{G,\quad
           \sum_{J\le j<n_*}\log(1+\lambda_j^{\rm far}/(3d))
                     >(2-\zeta/3)\log r\right\}\le r^{-2}.          \tag{11}
$$
The resulting full cost threshold is $(2-\zeta/6)\log r$ and the exceptional probability at most $r^{-2}+r^{-3}$. These changes retain the needed rate and vanishing allowance by the same calculation following (10). No chart input is needed to remove this initial interval. The selected mass implication would still require the physical hypotheses cited above.

One cannot replace the distant predictor in (11) by the full orbit. Apply [the clock proof](WILSON_TYPICAL_ORBIT.md#6-from-observation-times-to-a-full-ordinary-history) on $[(\log b)^{12},t_*/2]$. The logarithmic length is again asymptotic to $\tfrac12\log b$, so the orbit sum **within** $[J,n_*)$ also exceeds $(2/3-\epsilon)\log r\,\log\log r$ with probability tending to one.

## 8. Checks and limits of the verification

The [finite replay](scripts/check_wilson_paired_probe_decay.py) and [record](data/wilson_paired_probe_decay.json) test 256 noncommuting quaternion exchange patterns, 7,590 likelihood score and curvature cases and 576 symmetric weight ratios. A separate seven-spin example integrates out three interior spins, reconstructs the effective weights from local and tail terms, and checks every positive term in the exchange expansion. For this example the absolute end correlation $3/172$ is below the connection probability $2183/40508$. The graph check examines 2,423 shortest paths through families of overlapping cliques on lines.

The [Lean source](UnifiedTheory/Audit/WilsonPairedProbeDecay.lean) with its [axiom audit](scripts/CheckWilsonPairedProbeDecay.lean) checks 18 deductions including radial loss, the likelihood derivatives, curvature and scaling inequalities, the symmetric weight error, the indicator and the path-series estimate. The probability laws, Hessian extension, diffusion limit, exchange construction and mass application are outside the formal proof. These checks do not evaluate (11) on the Wilson measure.

~~~sh
OPENBLAS_NUM_THREADS=1 VECLIB_MAXIMUM_THREADS=1 python3 -B -W error scripts/check_wilson_paired_probe_decay.py | diff -u data/wilson_paired_probe_decay.json -
OPENBLAS_NUM_THREADS=1 VECLIB_MAXIMUM_THREADS=1 python3 -B -W error scripts/check_wilson_paired_probe_decay.py --lean
~~~
