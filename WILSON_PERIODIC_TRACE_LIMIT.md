# A single limiting periodic trace at all real rectangular shapes

26 December 2026 · Research proof for review · [Balanced periodic limit](WILSON_PERIODIC_MEASURE_LIMIT.md) · [Earlier compact extraction](WILSON_SYM27_TERMINAL_TEST.md#3-a-compact-family-of-limiting-pressure-functions) · [Aspect criterion](WILSON_ASPECT_SEED.md)

## 1. Consequences of the balanced limit

Use the radial scale prescription $q(B_n+h_0)-n\to u$ in [the balanced result](WILSON_PERIODIC_MEASURE_LIMIT.md#1-statement), with $B_n\to\infty$. Put $d_n=2^n$, or $d$ for short. The lengths here are measured in units of $d$ ticks. The length assignment of [the scale argument](WILSON_DYADIC_SCALE.md#4-forward-sequences-and-a-reduction-to-fixed-tori) gives $d$ ticks limiting length $2^{-u}$. Write $\mathbf1=(1,1,1,1)$ and $v(x)=\prod_{\mu=1}^4 x_\mu$. For integer $d x$ put
$$
      H_n(x)=\log Z(d x,B_n)-v(x)\log Z(d\mathbf1,B_n).                \tag{1}
$$
We assume the balanced periodic limit on integer shapes, with its analytic dependencies. The deductions below otherwise use only the ordinary positive Wilson transfer on each axis and coordinate symmetry. Subtracting the unit cube removes the common free-energy normalization exactly.

**Conclusion.** $H_n$ converges locally uniformly on the positive orthant, by multilinear interpolation or on arbitrary rounding grids, to a symmetric function $H_u$. This limit is real analytic in the four lengths, continuous jointly with $u$, and independent of the sequence at fixed $u$. For each positive spatial triple $X$ there is a unique nonincreasing list
$$
 a_0(u,X)\ge a_1(u,X)\ge\cdots\ge0,\qquad a_0(u,X)>0,\qquad
          e^{H_u(X,t)}=\sum_{j\ge0} a_j(u,X)^t\quad(t>0).           \tag{2}
$$
Multiplicities are counted. A finite list is padded by zeros. Each $a_j$ is continuous in $(u,X)$, including at a zero. In particular the following limits of the **bare** transfer hold on any integer spatial triples $\mathbf N_n/d\to X$ and any positive integer clocks $T_n/d\to t>0$:
$$
 \begin{aligned}
  \sum_j(\lambda_{j,n}/\lambda_{0,n})^{T_n}
       &\longrightarrow z_u(X,t)=\sum_j(a_j/a_0)^t,\\
   d\log(\lambda_{0,n}/\lambda_{j,n})
       &\longrightarrow E_j(u,X)=-\log(a_j/a_0),                       \tag{3}
 \end{aligned}
$$
with $+\infty$ allowed. $\lambda_{j,n}$ denote Wilson eigenvalues on $\mathbf N_n$ in decreasing order, with all physical sectors included. There is no selection of a subsequence in (2)–(3). No simplicity at the top of the limiting list is presumed.

## 2. From dyadic lengths to arbitrary lengths

For a dyadic vector $x=2^{-r}m$ with integer $m$ and $r\ge0$, take $n'=n-r$ and $u'=u+r$. Apply the balanced theorem to $m$ and $2^r\mathbf1$ with weights $1,-v(x)$. These have zero weighted volume. Thus (1) converges on a dense grid, with unique values for each $u$. The proof works verbatim if the original sequence of indices is restricted to any diverging subsequence, by filling omitted indices with an arbitrary sequence at that same $u$.

At fixed $n$, log partition divided by site count is decreasing in each integer length. Holding the other axes fixed, $Z$ is a sum of positive transfer powers, and the $\ell^p$ norm decreases with $p$. Consequently $H_n(x)/v(x)$ is decreasing separately. Bound it on a compact rectangle by its values at two dyadic cubes strictly bracketing that rectangle. This proves a uniform bound on $H_n$ there. Along each axis log partition is convex on the grid by Cauchy–Schwarz on consecutive powers. The second term of (1) is affine there. Taking secants to a slightly larger compact rectangle gives uniform local Lipschitz constants on the grid, hence also under multilinear interpolation. Dense convergence now proves locally uniform convergence and the same limit on arbitrary approaching grid shapes.

The conclusion is sequentially uniform for $u$ in compact intervals. In detail, to prove continuity at $u$ for $u_l\to u$, choose $n_l$ strictly increasing and large enough that the interpolation for $q(B+h_0)=n_l+u_l$ is within $1/l$ of $H_{u_l}$ on a given compact, using the just proved convergence at $u_l$. This diagonal is a sequence for $u$, hence gives continuity with values in the continuous functions on that compact. Failure of uniform convergence for parameters in a compact interval would now supply a converging subsequence of parameters contradicting the same convergence theorem. One also has the exact covariance
$$
       H_u(2x)=H_{u-1}(x)-16v(x)H_{u-1}(\mathbf1/2),                    \tag{4}
$$
by using the same system at index $n+1$ in (1). This is a discrete change of units. It does not establish invariance under arbitrary changes of lattice regulator.

## 3. The transfer list and its tails

For a spatial grid triple $X_n=\mathbf N_n/d$ put
$$
        a_{j,n}=\lambda_{j,n}^{\,d}
                  \exp[-X_{n,1}X_{n,2}X_{n,3}\log Z(d\mathbf1,B_n)] .
$$
Then $\sum_j a_{j,n}^{\,t'}=e^{H_n(X_n,t')}$ at every allowed grid clock $t'$. All these numbers are nonnegative. The trace at one positive grid time bounds $a_{0,n}$ uniformly on compact spatial sets. Take any subsequential limit of the ordered lists in the product topology. At clocks $t'_n\to t>0$ choose earlier grid clocks $s_n\to t/3$. With $\sum_j a_{j,n}^{s_n}\le C$, monotonicity of the list gives
$$
        \sum_{j\ge N}a_{j,n}^{t'_n}
                \le C\left(\frac C{N+1}\right)^{t'_n/s_n-1}.          \tag{5}
$$
This proves (2) for the limiting list at every $t$, and rules out $a_0=0$. Each positive entry has finite multiplicity and the only possible accumulation is zero. Conversely a sum of this form determines its nonzero list. Its $t$-th root tends to the largest entry as $t\to\infty$, by bounding the sum using any earlier moment. After normalization by that entry to the power $t$, dominated convergence gives its multiplicity. Subtract and iterate. Thus there is a unique such list, so every fixed-index limit holds without extraction. Apply the same argument to (2) with varying $X,u$ using the locally uniform bounds to obtain continuity and then (3). The convergence of the rescaled ratios holds uniformly on compact sets by the sequential criterion, for the energies in the topology of $[0,\infty]$.

In particular at a fixed shape the number of levels in a bounded energy interval is finite. At a cutoff away from the limiting energies the finite lists have eventually the same count, by (3) and the uniform earlier-clock bound for the normalized trace. The argument does not show that two equal limiting entries come from exactly equal entries at finite spacing.

## 4. Analyticity in all four real lengths

Fix $u$. At fixed other lengths, (2) gives a holomorphic continuation of $e^{H_u}$ in a single length to the right half-plane by the normally convergent series of complex powers of its positive entries. Its absolute value is at most the real trace at the real part of the argument. This holds on each axis. In particular the bounds are uniform in the other **real** lengths on compact rectangles. Here are details giving a joint continuation on a smaller complex neighborhood without assuming that eigenvalues continue holomorphically in the other variables.

Map a closed real rectangle inside the orthant affinely to $[-1,1]^4$. Choose a common ellipse parameter $\rho>1$ so that each mapped one-coordinate Bernstein ellipse stays in the right half-plane before rescaling and its real parts range over a compact positive interval. For each real choice of the other three coordinates, the Chebyshev coefficient at order $m$ in this variable is bounded by $2C\rho^{-m}$: in the Fourier integral after $z=(w+w^{-1})/2$ move the coefficient circle to $|w|=\rho$ using holomorphy. Taking the remaining real coefficient integrals costs at most a factor $2^3$. Thus the fourfold coefficients at multi-index $p$ are bounded by $16C\rho^{-\max_j p_j}$, choosing a largest index for the contour. Their product-polynomial series converges normally in the product of smaller ellipses of parameter $1<\rho'<\rho^{1/4}$. The series agrees with the real function by uniqueness of Fourier coefficients on the product of circles and continuity. This proves joint real analyticity of $e^{H_u}$ and, by strict positivity, of $H_u$. The complex neighborhood can be chosen locally uniformly on compact $u$ intervals. No analyticity in the bare coupling is used.

## 5. A sharp alternative for one observable

Consider the analytic function of cube size $m>0$
$$
      D_u(m)=2H_u(m,m,m,m/2)-H_u(m,m,m,m).
$$
The unit-cube subtraction cancels. Equations (2)–(3) give
$$
 D_u(m)=2\log z_u(X,m/2)-\log z_u(X,m),\qquad X=(m,m,m).
$$
Write $p=\exp(-6.785/2)$ and $c_*=2\log(1+p)-\log(1+p^2)=0.06501316\ldots$. Under the preceding hypotheses and the [lattice aspect comparison](WILSON_ASPECT_SEED.md#1-a-sufficient-condition-at-any-bare-coefficient), there are just two possibilities at each $u$.

* There is an $m_0$ with $D_u(m_0)<c_*$. For every sequence at that $u$, all sufficiently fine lattices have a positive gap in $d$ units uniformly on all sufficiently large spatial rectangles. Also
  $$
                0\le D_u(m)\le 2\exp[-m/(50 m_0)]
                                      \qquad (m>m_0).                 \tag{6}
  $$
* $D_u(m)\ge c_*$ at **every** positive $m$.

To see this, write $U=z_u(X,m/2)-1$. Squaring the individual excited weights gives $z_u(X,m)-1\le U^2$. Also $D_u(m)\ge\log(1+U)$ since each normalized weight is at most one. For $0\le U\le1$,
$$
         D_u(m)\ge 2\log(1+U)-\log(1+U^2)
$$
with the right side increasing. For $U\ge1$ use $D_u(m)\ge\log2$. Hence the strict test implies $U<p$. On even spatial sides $N/d\to m_0$ use clock $N/2$ and (3). The aspect bound gives $\gamma_{B_n}(\mathbf M)\ge1/(25N)$ for every $M_i\ge N$ eventually. In particular one may use $1/(50m_0)$ in $d$ units when $\min M_i\ge 2m_0d$. At a larger spatial cube tending to $m$ take the clock equal to half its even side. By (2) of the aspect comparison its excited trace is at most $\exp(-T/(25N))$. Passing to the limit and using $D_u(m)\le2\log(1+U)$ gives (6).

The same alternative is obtained if success is tested by any pair $m_0,t$ with $0<t\le m_0/2$ and $z_u(X,t)-1<e^{-6.785t/m_0}$. Indeed a successful pair implies (6) at larger sizes by the aspect comparison, hence also the one-observable test there. Conversely the first test supplies such a pair. The set of successful $u$ is open by continuity and has period one by (4). These statements do not by themselves show it is nonempty. The second alternative is an obstruction to this test, and is not an implication of a massless field from trace data alone.

At a fixed shape (2) allows only finitely many top entries and separates them from the next **distinct** entry. It does not rule out $a_1=a_0$. Even strict separation at each fixed shape would leave a possible closing of the gap at increasing spatial volume. Construction of an interacting Euclidean field and passage to its physical Hilbert space are independent obligations.

