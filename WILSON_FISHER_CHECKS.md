# Two checks on the moving Wilson spectrum and a sharp coefficient

27 December 2026 (New York) · [Fisher estimate](WILSON_DIAGONAL_FISHER.md) · [Balance](WILSON_BALANCED_ENTROPY.md) · [Sparse grid](WILSON_SPARSE_CUBE_GRID.md) · [Script](scripts/wilson_fisher_checks.py) · [Record](data/wilson_fisher_checks.json)

## 1. A rectangular family with equality on the left

Consider the symmetric rectangular partition function
$$
        Z(L_1,L_2,L_3,L_4)=1+m\exp(-cL_1 L_2 L_3 L_4)
          \quad(m\in\mathbb N,\ m>0,\ c>0).
$$
This has positive exponential sums in each length, including a single top term. On a cube set $x=cP^4$ and use the probability of the second sector $w=m e^{-x}/(1+m e^{-x})$. It is split uniformly over $m$ states. With derivatives in log side we find
$$
   \dot w=-4xw(1-w),\quad H=\log Z+xw,\quad V=x^2 w(1-w),\quad
                 \dot H=-4V,\qquad \mathcal I=16V .
$$
The term $\mathcal I+4\dot H$ vanishes exactly. This is the coefficient needed in the bound by a constant times the entropy on the previous half interval. In fact at $x=\log m$, $m>1$, the variance is $(\log m)^2/4$, whereas every entropy on the interval is at most $\log(m+1)$. The term $P^4[q(P/2)-q(P)]$ is at most $16\log(m+1)$ as well. A coefficient strictly smaller than 4 would violate every bound of this type uniform over the indicated positive exponential sums. A coefficient larger than 4 weakens the estimate for decreasing entropy. The example concerns the rectangular comparison alone. In particular, it does not model Wilson spatial locality.

The script uses interval Taylor coefficients in 30 cases to compare both derivatives to $V$ and check the pressure derivative. Calculations cover $1\le m\le10^{12}$. The sharpness conclusion above uses unbounded $m$.

## 2. Moving probabilities

For 48 vectors of positive probabilities proportional to $\exp(-x_i+t v_i)$, compute the balanced center by 96 strict bisections at $t=0$. A change in scale during the derivative would add an unwanted term, so take $B=1+\log n$ at each rank $n$ and freeze $L=1024\sqrt{65B}$. Use the analytic formula
$$
 d=-\frac{\sum_i \dot p_i(LT_i-T_i^2)}{1-\sum_i p_iT_i^2},\qquad
        T_i=\tanh((m+\log p_i)/L).
$$
Substitute the line $m+dt$ into the original balance equation using Taylor arithmetic and the exponential quotient for the hyperbolic tangent. The constant and first-order residuals contain zero and the latter has absolute value below $10^{-18}$ in every case. The largest fraction
$$
          \frac{|d|(1-\mathbb E T^2)}
               {(L+1)\sqrt{\mathcal I\,\mathbb E T^2}}
$$
lies in $[.999907057,.999907058)$. Thus even very small vectors can come close to the Cauchy bound in the center calculation.

~~~sh
python3 -B scripts/wilson_fisher_checks.py
~~~

The recorded values agree at 192 and 288 bits. The script also runs 127 exact rational changes of the strip factor and checks the scalar constants. The [Lean file](UnifiedTheory/Audit/WilsonFisherChecks.lean) treats separate algebraic and finite-sum deductions. These checks do not verify the physical covariance hypothesis, the operator construction or the infinite-dimensional convergence steps.
