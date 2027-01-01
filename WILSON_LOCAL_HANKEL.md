# Finite checks and a small gapless component

27 December 2026 (New York) · [Exact replay](scripts/wilson_local_hankel.py) · [Data](data/wilson_local_hankel.json) · [Scalar Lean comparisons](UnifiedTheory/Audit/WilsonLocalHankel.lean) · [Limiting argument](WILSON_JACOBI_LIMIT.md)

## 1. What a finite coefficient can miss

Use time unit one and $x=e^{-E}$. Consider three positive measures on $[0,1]$:

* $A$ is uniform probability on $[0,1/4]$. It has energy threshold $\log4$.
* $B$ has density $-\log x$ on $(0,1)$. In energy this is $E e^{-E}\,dE$, so it has no positive gap.
* $C=A+10^{-30} B$. This too has no positive gap.

Their moments are $4^{-j}/(j+1)$, $1/(j+1)^2$ and the corresponding linear combination. The following entries are the positive off-diagonal coefficients $a_n$ of the Jacobi matrix, rounded **down** to nine places by integer square root on the exact squared ratios.

| $n$ | $A$ | $B$ | $C$ |
|---:|---:|---:|---:|
| 1 | .072168783 | .220479275 | .072168783 |
| 2 | .064549722 | .242249473 | .064549722 |
| 4 | .062994078 | .247955681 | .062994078 |
| 8 | .062622429 | .249477328 | .062622429 |
| 12 | .062554324 | .249767028 | .062554393 |
| 16 | .062530539 | .249869046 | .239597654 |
| 20 | .062519540 | .249916324 | .354447038 |
| 24 | .062513567 | .249941994 | .309915803 |
| 32 | .062507630 | .249967482 | .170789972 |
| 40 | .062504883 | .249979248 | .295716020 |
| 48 | .062503391 | .249985624 | .271632860 |

The limit for $A$ is $.0625$ while both $B$ and $C$ have limit $.25$. Even a change as large as the one at degree 20 is compatible with zero gap. In particular neither the lower-side test nor the overshoot test can be applied to a single finite excursion. These are examples of scalar spectral measures, without an assertion that the first or third occurs for a Wilson field.

The verifier computes the orthogonal polynomials monically. For each degree up to 48 with polynomial $q_n$, compute $h_n=\int q_n^2$, $b_n=\int xq_n^2/h_n$ and $a_n^2=h_n/h_{n-1}$ when $n>0$. The next polynomial is $(x-b_n)q_n-a_n^2 q_{n-1}$. It independently checks the determinant identities through degree seven, including order-eight determinants, and verifies the closed formula
$$
              a_n^2=\frac{r^2 n^2}{4(4n^2-1)},\qquad b_n=r/2
$$
for uniform probability on $[0,r]$ at $r=1,1/4$. The other checks include adding a stationary unit mass to $A$, and transforming all five measures by $4x(1-x)$. For uniform probability on $[0,1]$ the transformed moments are $4^n/((2n+1){2n\choose n})$ by the beta integral. All rational calculations use exact integers, including cancellations in the transformed moments.

## 2. Control of the signs in the rotation argument

For the massless scalar example use the kernel
$$
           C((t,x),(s,y))=\big((t+s)^2+(x-y)^2\big)^{-1}.
$$
The same point at $(1/2,0)$ and its forward translates give the measure $B$. For $G$ and $A$ in the appropriate quadrant and $\epsilon=\pm1$ the test checks
$$
             C(G,R_{\epsilon\pi/2}A)=C(R_{\epsilon\pi/2}G,A).
$$
With $F=G+(d,\epsilon R)$ and $(v,w)=R_{-\epsilon\theta}(d,-\epsilon R)$ it also checks
$$
                C(F,R_{\epsilon\theta} A)
                   =C(R_{\epsilon\theta}G,A+(v,w))
$$
using positive $v$ and rational circle points. There are 3,198 such cases, 15,990 further displacements and 3,198 checks of the optimized bond formula in [the Jacobi argument](WILSON_JACOBI_LIMIT.md#3-a-quantitative-consequence-of-overshooting-the-limit).

~~~sh
python3 -B scripts/wilson_local_hankel.py
~~~

The [Lean comparisons](UnifiedTheory/Audit/WilsonLocalHankel.lean) are scalar algebra. Neither those nor the examples formalize the domain of a quarter-turn, the limiting Hilbert space, the reconstruction assumptions, the external Jacobi results or a Wilson bound on the sequence.

