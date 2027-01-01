# Exterior predictions for the Wilson price through side $b^{1-\sigma}$

29 December 2026 · Proposed proof for review · [Chart induction](WILSON_EXTENDING_THE_CHARTS.md) · [Spectral application](WILSON_LONGER_WILSON_SPECTRUM.md)

## 1. The conditional estimate

Consider periodic Gibbs states of the four-dimensional isotropic $SU(2)$ Wilson law on $\mathbb Z^4$, $B=\sqrt b$, $g=B^{-1}$, $0<\sigma<1/4$. Fix $1\le R=2^T\le C B^{2-2\sigma}$ and a face $f$. Take a cube of side a sufficiently large fixed multiple of $R$ about $f$ and information $\mathcal E$ supported beyond it. Put $X_f=b(1-\operatorname{Re}U_f)$, and take in the cube's own rooted section
$$
             L_{f,R}=\tfrac12|(d M_T a)_f|^2 .
$$
As usual a circle denotes subtraction of the ordinary mean. The chart uses a cutoff as in [the chart proof](WILSON_EXTENDING_THE_CHARTS.md#1-statement-and-initial-size). Then for each fixed $p$,
$$
 \boxed{\begin{aligned}
   \|L_{f,R}\|_p&\le C_{p,\sigma} R^{-4},\\
   \left\|\mathbb E[X_f^\circ-L_{f,R}^\circ\mid\mathcal E]\right\|_p
                   &\le C_{p,\sigma} B^{-\sigma/4}R^{-4}.
 \end{aligned}}                                                       \tag{1}
$$
Constants may depend on fixed scale factors in the hypotheses. There are constants $c_2,c_4,c_6$, independent of $\sigma$, orientation and the Gibbs state, such that
$$
 \boxed{\displaystyle
  \left\|\mathbb E[X_f\mid\mathcal E]
       -\left(\tfrac34+c_2/b+c_4/b^2+c_6/b^3\right)\right\|_p
                                      \le C_{p,\sigma} R^{-4}.}      \tag{2}
$$
At $R=b^{1-\sigma}$ the right side is $O_p(b^{-4+4\sigma})$. No limiting bare coupling derivative of the Gibbs state is used.

## 2. Integrating the mark

Set $H_*=R$ in [the higher iteration](WILSON_WEAK_FLOW_ITERATION.md#1-assumptions-on-the-working-cube), including $N=\lceil64/\sigma\rceil$, $\chi=\sigma/4$, $\omega=\sigma/1000$. Its gauge hypotheses hold by [the induction](WILSON_EXTENDING_THE_CHARTS.md). Apply the [earlier-time identity (1)](WILSON_FUTURE_TEST_IDENTITY.md#1-identity) to the mark polynomial $f_s$ through order $N$. The derivative of its conditional expectation equals the conditional expectation of $R_s^f(Y_s)+k_s E_s$ up to negligible errors. By estimates (2) and (3) of the higher iteration the integrated cost is at most
$$
        C_p\left(B^{-16}
                    + B^{3\omega}(B^{-12}+B^{-2+2\omega}R^{-3})\right).
$$
Here the integral of $1/2^s$ is uniformly bounded. Multiplication by $R^4$ leaves a bound $O(B^{-\chi})$ since $R\le C B^{2-2\sigma}$. The initial Taylor remainder of the face price is $O_p(g^{N+1}B^{(N+3)\omega})$ by the scaled sup norm on the chart, more than sufficient.

At the terminal time drop the nonconstant parts at positive orders at cost $O_p(B^{-\chi}R^{-4})$ by the last entry of (2) of the higher iteration. Integration over the Gaussian noise in the order-zero mark gives $L_{f,R}$ plus the constant
$$
      \tfrac32[d(1-M_T^2)C d^*]_{ff}=\tfrac34+O(R^{-4})
$$
as in [the earlier price calculation](WILSON_BEYOND_ROOT_PRICE.md#3-an-additional-coefficient-of-the-ordinary-mean). In this display $C$ within the operator is the free one-color transverse covariance. The norm bound for $L_{f,R}$ is (2) of the chart induction. Centering gives (1). Before centering we have, with $J=\lfloor N/2\rfloor$ and deterministic $k_j(R)$,
$$
       \mathbb E[X_f\mid\mathcal E]
         =\tfrac34+\sum_{j=1}^{J} B^{-2j} k_j(R)+O_p(R^{-4}).       \tag{3}
$$
Indeed only even orders can have constants, by the parity of field degree. Each $k_j(R)$ is the constant in the coefficient of order $2j$ of the mark with terminal scale $R$ and inverse gradient cutoff at $R$. It is independent of $B$ for fixed $R$, and the formal coefficients are unchanged upon increasing the truncation order beyond $2j$.

## 3. Comparing choices of scale

Put $a=2-2\sigma$. For $R$ large and $R\le R'\le2R$ compare the ordinary expectations given by (3) at both scales and at $J$ distinct couplings $B=\lambda_i R^{1/a}$ for fixed $2\le\lambda_i\le3$. At each coupling take one periodic Gibbs state for both expansions, available for example by compactness of periodic cubes. The same comparison holds for every such state. The matrices with entries $\lambda_i^{-2j}$, $1\le i,j\le J$, are invertible by the Vandermonde determinant. Therefore
$$
              |k_j(R')-k_j(R)|\le C_\sigma R^{2j/a-4}.               \tag{4}
$$
The exponent is negative precisely for $j=1,2,3$ in the stated range of $\sigma$. For these $j$, dyadic summation and comparison at intermediate points give limits $c_{2j}$ with $|k_j(R)-c_{2j}|\le C_\sigma R^{2j/a-4}$. Their independence of $\sigma$ follows since the same coefficient functions are used. The first two agree with those of the preceding prediction whenever the earlier and later results both apply, by uniqueness or by the scale comparison itself.

For $j\ge4$ the exponent is positive. Sum (4) **upwards from bounded radii**, where the coefficients are bounded by finite polynomial operations with bounded filters. This yields $|k_j(R)|\le C_\sigma R^{2j/a-4}$. There is no assumption that these coefficients have limits. Since $R\le C B^a$, each contribution from a positive exponent and each error from a negative one costs $O(R^{-4})$ in (3). This proves (2). For bounded radii the same conclusions follow with enlarged constants.

