# Determinants of covariant Gaussian fields with time-dependent background

23 December 2026 · Research proof for review · [Wilson cube bound](WILSON_COVARIANT.md) · [Checks](scripts/wilson_winding.py) · [Record](data/wilson_winding.json) · [Gemini Route C, Wave 22](mass_gap_swarm_20261221/route_c_crossover/WAVE22_BROWNIAN_SLICE_CUTOFF_AND_NONABELIAN_CYT.md)

## 1. A deterministic comparison

Let $\mathcal V$ be a finite-dimensional complex inner-product space, $K_t\succeq0$ on $\mathcal V$ for $t=0,\ldots,s-1$, and $U_t$ any unitaries between consecutive times. On a ring form the matrix $\mathcal K_s$ of the quadratic form
$$
       \sum_t\{\|f_t-U_t f_{t+1}\|^2+\langle f_t,K_t f_t\rangle\}.
$$
Allow any $s\ge1$, using the displayed form even for one or two sites. Let $\mathcal K_s(\phi)$ apply an extra scalar phase $e^{i\phi}$ at the last seam. The form $\mathcal K_{vs}$ is defined by repeating the data $v$ times, for integer $v\ge2$. Let
$$
       F(\phi)=\log\det(\mathcal K_s(\phi)+\nu I),\qquad
       W_v=\log\det(\mathcal K_{vs}+\nu I)-v F(0),\qquad \nu\ge0 .
$$
There is no requirement that the matrices at different times commute. Choose **any** nonempty subset $S$ of the times and put $g=|S|$. Assume $K_t>0$ for $t\in S$. Define for positive $K$ with eigenvalues $\lambda_i$,
$$
 H_v(K;g)=2\sum_i\{\log(1-e^{-vg\omega(\lambda_i)})
                              -v\log(1-e^{-g\omega(\lambda_i)})\},
        \qquad\omega(u)=2\operatorname{arsinh}(\sqrt{u}/2).
$$
For $v=2$ this is (1) of [the random-background estimate](WILSON_COVARIANT.md#1-result-and-scope). We claim
$$
 \boxed{\displaystyle
                 |W_v|\le\frac1g\sum_{t\in S} H_v(K_t;g)
                       \le\frac{v-1}g\sum_{t\in S} H_2(K_t;g).}        \tag{1}
$$
The right side is independent of the temporal transports, of $\nu$ and of all spatial operators outside $S$. In the first inequality there is equality for a static strictly positive $K$, identity transports, $S$ the entire ring and $\nu=0$.

## 2. Closed walks and the ordered eigenvalues

Write $B_t=(2I+K_t+\nu I)^{-1}$ and let $J_\phi$ be the forward unitary shift with the indicated twists and transports, plus its adjoint. Then $\mathcal K_s(\phi)+\nu I=B^{-1}-J_\phi$ in direct-sum notation. The spectrum of $B^{1/2}J_\phi B^{1/2}$ lies strictly inside $(-1,1)$. Indeed the absolute quadratic form for $J_\phi$ is bounded by $2\sum_t\|f_t\|\|f_{t+1}\|$. Equality with the diagonal bound would require all norms equal with zero energy for every $K_t$, impossible for a nonzero vector since at least one is strictly positive. The same argument on scalar norms bounds the absolute walk expansion: the scalar diagonal values $\|B_t\|$ with the positive nearest-neighbor adjacency have spectral radius strictly below one. This controls the sum of operator-norm majorants multiplied by $\dim\mathcal V$.

Diagonalize translation by one period on the repeated ring. Then
$$
                  W_v=\sum_{l=0}^{v-1}\{F(2\pi l/v)-F(0)\}.
$$
Expand the logs around their diagonal part. A closed walk $p$ of length $k$ on the base ring takes temporal steps $+1$ or $-1$, counting the two choices even when the next vertices coincide. The total displacement on the cover is $s w(p)$ with integer winding $w(p)$. Each term in $\operatorname{Tr}(B J_\phi)^k$ has phase $e^{i\phi w(p)}$ multiplying the untwisted trace. The root-of-unity sum cancels all walks with $v$ dividing $w(p)$. Thus
$$
 W_v=\sum_{k\ge1}\frac{v}{k}
     \sum_{\substack{p\ {\rm closed},\,|p|=k\\v\nmid w(p)}}
          \operatorname{Tr}\big(B_{t_1}V_1\cdots B_{t_k}V_k\big),       \tag{2}
$$
where each $V_i$ is a transport or its adjoint. Every scalar coefficient is nonnegative. Individual matrix traces need not be positive.

Order the eigenvalues $\lambda_{it}$ of $K_t$ increasingly in $i$. Each absolute trace is bounded by
$$
                  \sum_i\prod_{j=1}^k(2+\lambda_{i,t_j}+\nu)^{-1}.     \tag{3}
$$
For clarity, the product of the largest $r$ singular values of a matrix is the operator norm on the $r$th exterior power, by singular value decomposition. Submultiplicativity gives all leading partial-sum inequalities for the logs of the sorted singular values of the product versus the logs of the products of the sorted singular values of the factors. At full rank there is equality by the determinant. These inequalities imply the sum inequality after exponentiation. Indeed for any threshold $a$ the sum of $(x_i-a)_+$ is the largest partial sum of $x_i-a$ in decreasing order, including the empty sum. Integrate against $e^a da$ on the real line to get the sum of $e^{x_i}$. The absolute trace is bounded by the singular value sum by the same decomposition. The right unitary factors leave singular values unchanged, proving (3).

Replace every $\lambda_{it}$ outside $S$ and every $\nu$ on the right of (3) by zero. This only increases the bound. Reversing (2) separately for each $i$ now gives a sum of scalar $W_v$ with on-site numbers $a_t=\lambda_{it}$ on $S$, zero elsewhere and identity transports. Each of those scalar series still converges by positivity on $S$. This comparison retains the time ordering before the next step.

## 3. Removing the omitted times

For a scalar sequence the twisted determinant equals
$$
           \operatorname{tr}\prod_t
                    \begin{pmatrix}1+a_t&1\\a_t&1\end{pmatrix}
                                                   -2\cos\phi .       \tag{4}
$$
The product is in transfer order. Here is a verification. For a solution of the zero-energy equation use coordinates $(f_t,f_t-f_{t-1})$. The displayed matrix gives the next pair. The boundary condition is that the monodromy have eigenvalue $z=e^{i\phi}$ or its inverse. Its determinant is one. In the twisted ring determinant the terms with net phase $z$ and $z^{-1}$ are precisely the two oriented cycles with coefficients $-1$ by permutation expansion. For lengths one and two the same Laurent coefficients follow by expanding the two directed edge choices, or directly from the quadratic form. The remaining coefficient is independent of $z$. The recurrence condition, valid also for any complex $z\ne0$ with inverse phase on the reverse crossing, identifies that constant with the monodromy trace. This proves (4). In particular the determinant is positive at zero twist when a positive site remains.

The matrix at a zero site is entrywise at least the identity, and all entries of the other matrices are nonnegative. Deleting every zero site therefore only decreases the monodromy trace. For $T>2$ the scalar log ratio
$$
                 \log\frac{T-2\cos\phi}{T-2}
$$
is nonnegative and nonincreasing in $T$. It follows that removing the omitted times can only **increase** the upper bound on each scalar $W_v$. The new ring has exactly $g$ sites.

On this compressed scalar ring use (2) once more. For each path the product of the $k$ positive factors $(2+a_{t_j})^{-1}$ is at most the mean of their $k$th powers. For a fixed sequence of steps, the winding test is independent of the starting position, and as that position is summed each $t_j$ visits every site once. Thus the resulting bound is the average of the scalar $W_v$ for constant potentials $a_t$, each on a ring of length $g$. For constant $a$ the transfer eigenvalues in (4) are $e^{\pm\omega(a)}$. Consequently the logarithmic difference on repetition is exactly
$$
              2\big\{\log(1-e^{-vg\omega(a)})
                                   -v\log(1-e^{-g\omega(a)})\big\}.
$$
This proves the first inequality of (1) after summing the ordered index $i$. Each of the $v-1$ nonzero phase log ratios is at most its value at $\pi$. This gives the second inequality. It also proves the stated static equality in the first inequality.

## 4. An exponential moment on the Wilson law with observed cuts

Now let $K_t$ be the spatial adjoint covariant Laplacian in a four-dimensional Wilson history, and $U_t$ the temporal adjoint transport on the direct sum of site colors. Use a spatial torus of volume $M$ with sides multiples of three and at least six. On the time ring choose $S$ of size $g\ge1$ whose spatial links have ordinary conditional law. One can include arbitrary extra positive weights or hard pins depending on all other links. For instance, at two designated slices impose any fixed spatial boundary data, leave those times out of $S$, and keep all the others. These weights may also be integrated over afterwards if the conditional bounds hold uniformly. The temporal links themselves may be fixed.

Put $r=\theta(v-1)$ for $\theta>0$, requiring $r<9g$, $A=1+3b$, $0<u\le1/200$ and $x=g\omega(u)$. The resulting estimate is
$$
 \boxed{\displaystyle
  \log\mathbb E\exp\left(\theta\sup_{\nu\ge0}|W_v|\right)
       \le r\left\{\frac{12M e^{-x}}{1-e^{-2x}}+
              \frac{M}{27}\frac{A(6Au)^{27}}{9-r/g}\right\}.}         \tag{5}
$$
In fact (1) bounds the integrand by the product of $e^{(r/g)H_2(K_t;g)}$ over $S$. On each slice the [conditional cube estimate (2)](WILSON_COVARIANT.md#1-result-and-scope) holds with parameter $r/g$ given all other links, and each $K_t$ is strictly positive almost surely. Integrating one slice at a time proves (5). There is no factor from the total number of temporal transport matrices. This complements the [Green function estimate](WILSON_COVARIANT.md#8-time-dependent-fields-and-a-winding-determinant), which also works when **no** spatial slice can be used.

The table gives outward bounds for $\theta=1$, $s=N/2$, $g=s-2$, $M=N^3$. The [192-bit interval record](data/wilson_winding.json) includes the values of $u$. For fixed $v$ and $b=O(\log N)$ the same choice $u=(128\log N/N)^2$ as in the spatial proof gives $O_v(N^{-51}(\log N)^{82})$ for these shapes.

| $N$ | $b$ through | $v$ | Upper bound in (5) |
|---:|---:|---:|---:|
| 720 | 3 | 2 | 0.045662 |
| 840 | 5 | 2 | 0.009611 |
| 1200 | 8 | 2 | 0.002567 |
| 1524 | 2.30 | 2 | $3.123\cdot10^{-11}$ |
| 1524 | 3 | 2 | $6.898\cdot10^{-10}$ |
| 1524 | 8 | 2 | $4.031\cdot10^{-5}$ |
| 1524 | 16 | 2 | 0.041389 |
| 3072 | 16 | 2 | $1.101\cdot10^{-7}$ |
| 1524 | 3 | 8 | $4.830\cdot10^{-9}$ |
| 1524 | 8 | 16 | 0.000606 |

## 5. Direct checks and scope

The [matrix replay](scripts/wilson_winding.py) computes 270 examples with $v=2,3,5$, including static equality, time-dependent noncommuting matrices, general unitary transports, omitted intervals and a single positive slice. It constructs the full repeated block matrix using the energy in §1 and separately diagonalizes the repetition by scalar twists. It compares the determinant difference with the intermediate scalar bound after compression and with the right side of (1). The largest difference in the twist factorization was below $10^{-13}$. The two inequalities had slacks at least $-4\cdot10^{-13}$ in these floating-point tests.

These are estimates for a determinant evaluated at a background drawn from a Wilson law, with repetition of that background on the longer ring. They also majorize the absolute sum of the nonzero winding terms in (2), by precisely the proof using (3). They are compatible with arbitrarily strong observations on a fixed number of cut slices. The full [Brownian slice formula](WILSON_SLICE_REVEAL.md#3-gaussian-observation-of-a-complete-slice) instead integrates an interacting covariance at two cuts. The spin term, the nonlinear interactions and the change of law between the two periods would have to be accounted for to carry over (5). In particular the size of (5) relative to a Wilson exit threshold is a comparison of scales and cannot certify that exit.
