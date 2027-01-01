# A six-cut test on an ordinary Wilson ring

27 December 2026 (New York) · Proof for review · [Visible limits](WILSON_VISIBLE_CUT_LIMIT.md) · [Sharp rate](WILSON_WEIGHTED_WINDOW_CUTS.md) · [Comparison inputs](WILSON_MUTUAL_CUT_LAWS.md)

## 1. The finite measurement

Use the space torus of side $PD$ of an ordinary Wilson four-cube, with precisely its bare parameters. Fix $\ell>2t_0$ and take $n=2\lfloor P/(2\ell)\rfloor$ as in the visible limit proof. Let $d$ be the nearest integer to $PD/n$. For this test only, take time period $6d$ ticks. Use no change to the action, boundary condition, or list of spatial links recorded. No separately selected continuum limit in this aspect ratio is needed.

Write $X_j$ for the spatial cut at $jd$ for $j=0,\ldots,5$. For a real $A(a,b,x)$, put
$$
 \begin{aligned}
 D_A&=A(X_0,X_3,X_1)-A(X_0,X_3,X_5),\\
 D_A'&=A(X_3,X_0,X_2)-A(X_3,X_0,X_4),\\
 \mathcal E_{D,P}(r)
    &=\sup_{|A|\le1}
       \left(\left|\mathbb E[D_A D_A']\right|-r\,\mathbb E[D_A^2]\right).
 \end{aligned}                                                     \tag{1}
$$
The expectation is taken in the six-cut experiment. In particular there are no inverse partition functions of conditioned bridges in the integrand. The two endpoints are interchanged in the second line. The sup includes zero, and measurability is with respect to the actual full cut lists.

Assume the two inputs of the [cut comparison](WILSON_MUTUAL_CUT_LAWS.md) on the original four-cubes. If for some $0<r<1/2$ independent of $P$ one proves
$$
             \boxed{\displaystyle
                   \limsup_{D\to\infty}\mathcal E_{D,P}(r)=0
                   \quad\text{at every sufficiently large fixed }P,} \tag{2}
$$
then
$$
 \begin{aligned}
  \liminf_{D\to\infty}D\log\frac{\lambda_0(T_D)}{\lambda_1(T_D)}
                  &\ge \frac{n}{P}\operatorname{arcosh}(1/(2r)),\\
  m_{\rm local}&\ge\ell^{-1}\operatorname{arcosh}(1/(2r)).
 \end{aligned}                                                      \tag{3}
$$
The second bound applies to the ordered four-cube local positive-energy spectrum and, with [the reconstruction assumptions](WILSON_LOCAL_TO_SELECTED.md), to the selected Wightman spectrum. All sectors of the original transfer are included in the first bound. The constant $1/(2r)$ in the hyperbolic cosine is sharp on general cut chains. The sufficient estimate (2) is open for Wilson.

## 2. Two copies of a three-step bridge

For a symmetric nonnegative kernel $K$ use a cyclic density proportional to $\prod_{j=0}^5 K(x_j,x_{j+1})$ with respect to six independent references. Suppose it is positive almost everywhere, the full integral is finite and the bridge kernels are finite almost everywhere. Conditional on $a=X_0,b=X_3$, the two pairs $(X_1,X_2)$ and $(X_5,X_4)$ are independent copies of $(U,V)$ of law
$$
        \frac{K(a,u)K(u,v)K(v,b)}{K^3(a,b)}\,du\,dv .               \tag{4}
$$
Here and below the reference may already be the single-cut probability. Define $R$ by the reflection $j\mapsto 3-j$ modulo six. It preserves the law, takes $D_A$ to $D'_A$ and is a self-adjoint unitary.

The exact inequality $|\mathbb E D_A D_A'|\le r\,\mathbb E D_A^2$ on all bounded $A$ is equivalent to a conditional mean-zero maximal correlation at most $r$ in (4) for almost every pair of endpoints. Indeed on the closed linear span of the $D_A$ the compression of $R$ is self-adjoint. Its norm is the supremum of its absolute quadratic form on unit vectors. Thus the inequality is equivalent to
$$
      |\mathbb E D_A D_B'|\le r\sqrt{\mathbb E D_A^2\,\mathbb E D_B^2}
$$
for all bounded functions $A,B$. The numerator before the absolute value is twice the averaged conditional covariance of $A(a,b,U)$ and $B(b,a,V)$. Each squared norm is twice the corresponding averaged conditional variance, by independence of the copies and reversal. A conditional correlation bound implies this inequality by Cauchy–Schwarz. Conversely use the equivalent right side $r(\mathbb E D_A^2+\mathbb E D_B^2)/2$ and multiply both tests by an indicator of any endpoint event, reversing the indicator in $B$ as well. This proves the conditional additive inequality almost surely for a countable dense family and rational rescalings. Density in each conditional $L^2$ space and minimization over rescalings give the exact conditional correlation bound. The endpoint law has density proportional to $K^3(a,b)^2$ and is equivalent to the independent product.

## 3. Transfer to the physical criterion

Take any extraction in [the visible limit proof](WILSON_VISIBLE_CUT_LIMIT.md). Its product coupling in §2 works also for the six-cut cycle, since $d/D\to P/n$ and every edge uses the same original transfer. The normalizer now converges to $\sum_i e^{-6(P/n)e_i}$ by the same trace bound. Using only $A$ built from bounded continuous tests of finitely many eigenfunction coordinates, (2) implies the exact quadratic inequality in the limiting six-cut cycle for $K=K_{P/n}$. Such functions are dense in $L^2$ of their three-cut marginal. All maps in the differences are continuous between the corresponding $L^2$ spaces, since the two copies in a difference have the same marginal. Extend to all bounded $A$.

The endpoint law in the longer $n$-cut cycle is also equivalent to the independent reference product. By §2 its two-internal-cut bridge has correlation at most $r$ almost surely, as the bridge itself is unchanged. Thus (2) of the visible law proof holds with $k=2,\lambda=1-r$, by the two-projection calculation at the end of [the time-window proof](WILSON_TEMPORAL_HEAT_SWEEP.md#5-returning-to-ordinary-local-readings). Apply the two conclusions there for the rates (3). In this argument there is no comparison of the sizes of partition functions at periods $PD$ and $6d$. Their common finite-$P$ spectral list and the positivity of the limiting kernels do the work.

In fact the exact visible condition at **every extraction** also implies (2). Otherwise extract from a sequence witnessing a positive defect, and use the same product coupling of the six-cut laws. Replacing the actual density by the limiting cycle density on the coupled product costs $o(1)$ uniformly because both integrands are bounded. Under that latter law, given the visible cuts, a fine cut is simulated independently at each position from its own visible value. Condition on the two visible endpoints and their simulated fine values. The two arcs remain independent copies, and each internal output is a separate channel from its own visible cut. Conditional correlation cannot increase under separate channels, by projecting the two centered tests and using $L^2$ contraction. Apply the conditional additive bound and integrate. This contradicts the witnessed defect, including for tests that change with every mesh.

## 4. The one-cut shortcut fails

If $A$ omits its first two variables, the quadratic inequality already holds with $r=1/2$ for **every** positive semidefinite symmetric transfer. Write $C_j=\mathbb E[A(X_0)A(X_j)]$. The ratio then has numerator $2(C_1-C_3)$ and denominator $2(C_0-C_2)$. In an eigenbasis of the one-stride transfer let $a,b$ be its two nonnegative eigenvalues at any pair of indices. Symmetrizing over the pair, the contributions to the differences have the same nonnegative factor from the squared matrix entry, and the remaining factors are
$$
           ab(a^2-b^2)^2,\qquad (a^2+b^2)(a^2-b^2)^2 .
$$
Thus the ratio is between zero and $1/2$, and every nonzero contribution has factor $ab/(a^2+b^2)$. Common scalar constants cancel and zero contributions are omitted. This uses bounded multiplication operators and finite trace powers as in the application.

Even a **strict** margin on all one-cut tests can coexist with a violation of the full condition in (1). On the cycle of six states take the strictly positive circulant Markov matrix with first row
$$
                          (253,95,19,5,19,95)/486 .
$$
Its Fourier eigenvalues in order are $1,p,p^3,p^4,p^3,p$ with $p=2/3$. It is the time-$\log(3/2)$ kernel of the continuous nearest-neighbor walk of rate one in each direction. All nonzero one-cut contributions have ratio at most $p/(1+p^2)=6/13<1/2$.

Now use $A(a,b,x)=\mathbf 1_{\{\{a,b\}=\{0,3\}\}}h(x)$ with $h=(0,1,1,0,-1,-1)$. For the endpoints $0,3$ reflection in the states makes both means zero. Multiplying the three integer entries in (4) and summing gives total $8\,642\,340$, cross moment numerator $3\,378\,960$ and each squared moment numerator $5\,761\,560$. The reversed endpoints give the same values. Hence
$$
                   \frac{\mathbb E D_A D_A'}{\mathbb E D_A^2}
                           =\frac{78}{133}>\frac12 .
$$
So the conditional bound is a substantive additional estimate, even with an exact positive semigroup. This example does have a spectral gap. Failure of this sufficient condition at a chosen stride does not by itself disprove a gap.


The [integer replay](scripts/wilson_mesh_transfer.py) and [record](data/wilson_mesh_transfer.json) enumerate 467,776 six-cut configurations and check the two-bridge identity, including mixed tests and nineteen Ising kernels. The numerical obstruction above is a finite reversible chain, separate from the four-dimensional gauge system.
