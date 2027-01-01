# Exact small rank tests

27 December 2026 (New York) · [Replay](scripts/wilson_prediction_rank.py) · [Data](data/wilson_prediction_rank.json) · [Rank argument](WILSON_HANKEL_CAPACITY.md) · [Diagonal argument](WILSON_DIAGONAL_FREQUENCY.md)

These checks use the three laws of [the earlier comparison](WILSON_LOCAL_HANKEL.md). At time unit one use moments
$$
       s_j(A)=\frac{4^{-j}}{j+1},\qquad
       s_j(B)=\frac1{(j+1)^2},\qquad
       s_j(C)=s_j(A)+10^{-30}s_j(B).
$$
The first law has gap $\log4$, the other two have zero gap. Take the matrix of first differences $H_N(z)$ from the rank argument. Each entry $b$ in the table is a **certified integer bracket** $2^{-b-1}<\lambda_n\le 2^{-b}$ at $N=64$. The data also cover sizes 16 and 32.

| $n$ | $A$ | $B$ | $C$ | $A$ at $z=1/2$ | $B$ at $z=1/2$ | $C$ at $z=1/2$ |
|---:|---:|---:|---:|---:|---:|---:|
| 1 | 0 | 0 | 0 | 0 | 0 | 0 |
| 2 | 7 | 4 | 7 | 9 | 7 | 9 |
| 4 | 23 | 10 | 23 | 29 | 19 | 29 |
| 8 | 55 | 20 | 55 | 69 | 43 | 69 |
| 12 | 87 | 32 | 87 | 109 | 66 | 109 |
| 16 | 118 | 45 | 111 | 149 | 89 | 148 |

The first three columns of values have $z=1$. The order-16 separation between the first and third is already a factor greater than 64 at $z=1$. For the damped measurements the same two roots are within a factor of four. The larger-order conclusion in the rank argument concerns $n\to\infty$, with the matrix size increasing under the stated rule. An early geometric decrease is possible in every column.

To count roots above $2^{-k}$, multiply the matrix by a common positive denominator $L$ and take its integer characteristic polynomial $P$. Substitute $t+L2^{-k}$ into $P$, with a further positive rescaling of $t$ and clearing denominators. The number of sign variations, omitting zeros, counts the strictly positive roots with multiplicity. Indeed all roots are real by symmetry. After removing any zero factors, Descartes' upper bounds on the positive and negative root counts sum to at most the degree. Two adjacent nonzero coefficients at a distance $d$ contribute one variation between the two counts if $d$ is odd, and at most two if $d$ is even. Equality of the total number of roots with the degree gives exactness of both bounds. Bisection gives all 108 brackets above and in the record.

The same replay verifies (8) of the rank argument for finite measures by checking 501 Cauchy determinants and summing the minors against the corresponding polynomial coefficients. It checks the trace comparison (2) of the diagonal argument in 900 cases on finite reversible chains. These checks use an arbitrary positive reference in place of the specific four-axis weight and make no claim to test the analytic continuation or the uniform fourth-power estimate. The [finite Lean comparisons](UnifiedTheory/Audit/WilsonPredictionRank.lean) include a finite weighted trace bound and scalar parts of the rate argument.

~~~sh
python3 -B scripts/wilson_prediction_rank.py
~~~

