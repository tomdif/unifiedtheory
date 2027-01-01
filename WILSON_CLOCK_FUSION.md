# A shared-link estimate for the Wilson kinetic clock

29 December 2026 · Analytic proof for review · [Positive interpolation](WILSON_BESSEL_CLOCK.md) · [Network norm](WILSON_SPIN_GRADIENT.md) · [Period calculation](WILSON_CLOCK_SPIN_FLOW.md)

## 1. Two factors at one link

Use $C_n=n(n+2)$, $w_n=2C_n/(n+1)$, and the rates $a_n(b)$, $H_b=1/2+1/b$ in [the clock construction](WILSON_BESSEL_CLOCK.md#1-the-time-parameter). In the fusion of labels $n,m$, let $k$ run through $|n-m|,|n-m|+2,\ldots,n+m$, with probabilities $p_k=(k+1)/((n+1)(m+1))$. For every $b\ge2$,
$$
        \boxed{\displaystyle
       \sum_k p_k|a_n(b)+a_m(b)-a_k(b)|\le
                           \frac{H_b}3 w_n w_m .}                  \tag{1}
$$
The separate rates on the left could be much larger than the right when the input labels are very different.

Take $n,m>0$. Put $a=C_n,d=C_m,x=C_k,L=a+d$, viewing $x$ as a random variable with these probabilities. We use
$$
    \mathbb E x=L,\qquad \mathbb E(x-L)^2=4ad/3,\qquad
                \mathbb E|x-L|\le w_n w_m/3 .                     \tag{2}
$$
The first two are the normalized traces of the total Casimir and of its centered square. Indeed the centered part is twice the sum of three products of single-axis angular generators on separate factors. The traces of single generators vanish and their normalized pair traces have magnitudes $C_n/3$ on the diagonal and zero otherwise, by rotation symmetry. For the last bound take Cauchy–Schwarz and $w_i^2\ge32 C_i/9$ at $i\ge2$ when both are at least two. When one is one the two absolute deviations are $2(m+2),2m$ with weights $m/(2m+2),(m+2)/(2m+2)$ if $n=1$. This gives equality. See also [the differential estimate](WILSON_SPIN_GRADIENT.md#3-a-derivative-bound-uniform-in-both-spins).

For any fixed $\tau>0$ consider
$$
        Y=1-e^{-a\tau}-e^{-d\tau}+e^{-x\tau}
            =(1-e^{-a\tau})(1-e^{-d\tau})+e^{-x\tau}-e^{-L\tau}.
$$
The negative part is at most $\tau e^{-L\tau}(x-L)_+$ pointwise. For the mean write $z=L\tau$. The product is bounded by $ad\,\tau(1-e^{-z})/L$, since
$$
 \frac{1-e^{-z}}{(1-e^{-a\tau})(1-e^{-d\tau})}
   =\tfrac12[\coth(a\tau/2)+\coth(d\tau/2)]
                  \ge\frac1{a\tau}+\frac1{d\tau}.
$$
For the remaining exponential use Taylor's formula around $L$. The integral remainder divided by $(x-L)^2$ is decreasing in $x\ge0$ by the integral of the second derivative on the segment. Its largest value is $(1-(1+z)e^{-z})/L^2$ at zero. The numerator is bounded by $z(1-e^{-z})/2$ by the same elementary hyperbolic inequality. The linear term averages to zero. Thus
$$
           0\le\mathbb E Y\le\frac{5ad}{3L}\tau(1-e^{-z})
                          \le\frac{5 w_n w_m}{18}\tau(1-e^{-z}),
$$
where $L\ge2\sqrt{ad}$ and $w_i\ge\sqrt{3C_i}$ for $i\ge1$. The lower bound uses convexity. Twice the expected negative part is at most $\tau e^{-z}\mathbb E|x-L|$. Adding gives
$$
                       \mathbb E|Y|\le\tau w_nw_m/3 .               \tag{3}
$$
Now average in the hitting time of [the interpolation (2)](WILSON_BESSEL_CLOCK.md#2-a-scalar-hitting-time), multiply by $b/\delta$ and let $\delta\downarrow0$. The left after moving absolute values outside this new expectation converges to the left of (1). The mean clock rate is at most $H_b$. This proves (1). A zero input label contributes exactly zero.

## 2. Products of displaced readings

On a finite simple graph of spatial links use [the unscaled network norm](WILSON_SPIN_GRADIENT.md#2-a-norm-on-spin-networks) $A$ on invariant functions. In a fixed label list $\mathbf n$, the cost of a simple network is the product of its vertex tensor Hilbert norms. Take the projective infimum over representations of each coefficient tensor and sum over the label lists. Matrix entries have no dimension factors in the evaluation. This norm dominates supremum norm by contracting along edges with Cauchy–Schwarz. At a fixed finite volume the series with any fixed polynomial label weight converges for smooth invariant functions. Indeed the Hilbert norm of the coefficient tensor is its $L^2$ norm times $\sqrt{\prod_e(n_e+1)}$, and the projective norm costs at most another polynomial by expansion in finite vertex bases. Smoothness gives arbitrarily high polynomial decay from the sum of link Laplacians.

Fix $e$, and write $\delta_q f(U)=f(\ldots,qU_e,\ldots)-f(U)$. Take $k\ge2$ inputs of fixed labels with labels $n_1,\ldots,n_k$ at $e$. The contribution
$$
              \lim_{\delta\downarrow0}
                  \int\prod_{j=1}^k\delta_q f_j\,dJ_{b,\delta}(q)    \tag{4}
$$
is invariant, and its $A$ norm is at most $\prod_j w_{n_j}\|f_j\|_A$ times
$$
        c_2=H_b/3,\qquad c_3=5/(2b),\qquad c_k=6/b^2\ (k\ge4)       \tag{5}
$$
for $b\ge6$. The limits at fixed labels exist by expansion of the product and (3) of the clock construction applied to each product carrying the same shift. Only output labelings with $W_{\rm out}\le\sum_j W_j$ occur, where $W(\mathbf n)=\sum_e w_{n_e}$. This follows from the triangle bound on representation degrees and subadditivity of $w_n=2(n+1)-2/(n+1)$.

Here is the norm argument. Start with simple networks of unit vertex tensors. When multiplying them, group their vertex tensors at each vertex. Recouple the product representations on all edges by orthonormal intertwining maps, using the dual map at the opposite end and retaining the same multiplicity index at both ends. For unit vertex tensors the sum of the squared norms over local labels and multiplicities is one. Consequently the sum of products of the local norms over globally consistent recouplings is at most one by Cauchy–Schwarz on each shared index. This proves submultiplicativity as well.

For two factors in (4) the insertion at the tail end of $e$ is a scalar on each fusion channel. Its limiting value is $a_{n_1}+a_{n_2}-a_k$ in output degree $k$, by expanding the two differences. The cost of projecting to $k$ at either endpoint in squared norm, before fixing other labels, is $p_k$. Indeed each original invariant vertex tensor has maximally mixed marginal on the single representation leg by irreducibility. In the tensor product the two legs have the product of these marginals. Holding $k$ fixed and summing all other labels costs at most $p_k$ by the two square roots and the same Cauchy–Schwarz argument. This proves the first bound by (1).

For $k\ge3$, absorb the integrated insertion at the tail into its grouped tensor **before** the recoupling. It commutes with simultaneous rotations on its $k$ affected legs by centrality of the measure, so the modified vertex tensor remains invariant. Its norm costs at most the operator norm of the insertion, also for the dual convention. On a link of degree $n$, $\|\rho_n(q)-I\|\le n |q-1|\le (w_n/2)|q-1|$, by the realization inside the $n$th tensor power of the fundamental representation. The insertion is the integral of the tensor product of these differences. Thus its limsup in operator norm is at most
$$
           2^{-k}\left(\prod_j w_{n_j}\right)
                       \limsup_{\delta\downarrow0}\int |q-1|^k dJ_{b,\delta}.
$$
The [moment bounds (5)](WILSON_BESSEL_CLOCK.md#4-the-cost-of-large-displacements) give the other two constants of (5). No bound on a recoupling multiplicity enters the estimate. Extend by linearity and the projective infima. The same proof with an absolute constant depending on $b$ in place of (5) holds uniformly for small $\delta$, using the second moment and $|q-1|\le2$ for every $k$. This permits exponential series in (4) by absolute summation for smooth inputs at finite volume.

