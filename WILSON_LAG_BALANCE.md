# A balanced spectral test at two nearby lags

27 December 2026 (New York) · Proof for review · [Bridge gradient](WILSON_BRIDGE_GRADIENT.md) · [Diagonal comparison](WILSON_LAG_VARIANCE.md) · [Cube entropy](WILSON_MEAN_CUBE_ENTROPY.md)

## 1. A clipped second moment

Use the periodic law and the thermal index probabilities
$$
       p_i=\lambda_i^s/z(s),\qquad X_i=-s\log\lambda_i
$$
of [the lag comparison](WILSON_LAG_VARIANCE.md#1-a-single-thermal-law), omitting zero eigenvalues. Let $D$ be the supremum of opposite covariance on symmetric real tests of modulus at most one on the pair of cuts at lag $h=s/4$. The opposite pair is its translate by $s/2$. For the variance estimates, the test can be required to be invariant under gauge transformations independently on the two records and under simultaneous spatial symmetries preserving the transfer.

Suppose $0<u<h$ is even, $r=u/s$, and the common mass of $\mu_h$ and $\mu_{h-u}$ is at least $\omega>0$. Define $m$ uniquely by
$$
          T_i=\tanh\!\left(\frac r2(m-X_i)\right),
                        \qquad\mathbb E_p T=0 .
$$
The defining mean increases continuously from $-1$ to $1$. Then
$$
                  \boxed{\quad \mathbb E_p T^2\le16 D/\omega^2 .\quad}       \tag{1}
$$
The cost of comparing nearby lags does not grow exponentially with $r m$. In particular $r$ need not be as small as the reciprocal of the typical thermal energy.

## 2. Two opposite signs from the same kernel

For a bounded spectral multiplier $W$ that is constant on each eigenspace and for $l=h,h-u$ set
$$
   C_l(W)(x,y)=\frac{[Q^{s-l}W](x,y)}{K_{s-l}(x,y)}.
$$
Here brackets denote the kernel, with the identity spectral multiplier giving one after division. Just as in [the centered likelihood comparison (3)](WILSON_LAG_VARIANCE.md#3-a-product-of-three-likelihood-comparisons),
$$
       \int|C_l(W)-p(W)|\,d\mu_l
                       \le\sqrt{D\,\operatorname{Var}_p W}.         \tag{2}
$$
Indeed the numerator is symmetric and has the listed invariances. Use the sign of the centered ratio as test $f$. Center $f$ and multiply its kernel pointwise by $K_l$ to obtain the operator $A$. The integral on the left is
$$
         z(s)^{-1}\sum_i A_{ii}\lambda_i^{s-l}(W_i-p(W)).
$$
The diagonal part of the opposite covariance is $z(s)^{-1}\sum_i |A_{ii}|^2\lambda_i^{s-2l}$. All omitted terms are nonnegative. Use Cauchy–Schwarz. The supremum at the shorter lag is at most $D$ by concentric inclusion and independent bridge sampling in both arcs, since $u$ is even. In the gauge setting the support of the nonzero spectrum lies in the invariant functions.

Write $A_i^+=(1+T_i)/2$, $A_i^-=(1-T_i)/2$ and $V=\mathbb E_p T^2$. Then
$$
 \begin{aligned}
   A_i^+&= e^{rm}\lambda_i^u A_i^- ,\\
   p(A^+ T)&= V/2,\qquad p(A^- T)=-V/2 .
 \end{aligned}
$$
But $C_h(A^+ T)$ and $C_{h-u}(A^- T)$ have the same sign at almost every point. Their numerators are proportional by the first identity and their denominators are positive. At each such point one of the errors relative to the two displayed means is at least $V/2$. Integrate their sum over the common part of the measures. Each multiplier in (2) has second moment at most $V$, giving
$$
                 \omega V/2\le 2\sqrt{D V}.
$$
This proves (1), also for $V=0$. The argument works in arbitrarily high rank. In particular neither a near-degeneracy nor the sum of many small thermal probabilities costs a factor of the rank.

## 3. An absolute moment at long clocks

Use the bounds $1\le M\le B$ on $\log z(s/4),\log z(s/64)$ respectively, as in [the bridge estimate](WILSON_BRIDGE_GRADIENT.md#1-a-square-root-in-the-speed-of-a-pair-law). For sufficiently fine mesh at these fixed bounds choose an even integer $u$ with
$$
        \frac{1}{1024\sqrt M}\le r\le\frac{1}{512\sqrt M}.
$$
The common mass is at least $7/8$. Thus $V\le 21D$. Since $|\tanh(y/2)|\ge\min(1,|y|)/3$,
$$
 \begin{aligned}
     \mathbb E_p\min\{1,r^2(X-m)^2\}&\le189 D,\\
               \Pr_p(|X-m|>1/r)&\le189 D .                         \tag{3}
 \end{aligned}
$$
The elementary hyperbolic estimate follows by concavity on $[0,1]$ and monotonicity above it.

We have $\Pr_p(X>x)\le\exp(M-3x/4)$ from the earlier trace. Hence
$$
                    0\le m\le 8M+1/r\le1032M .
$$
Indeed $m<0$ makes the balancing mean negative and $m>8M+1/r$ makes it positive even if the contribution beyond $8M$ is maximally negative. On $|X-m|\le1/r$ use Cauchy–Schwarz with (3). Elsewhere use $|X-m|\le1032M+(X-8M)_+$ and the same tail. With an absolute constant,
$$
         \boxed{\displaystyle
          \mathbb E_p |X-m|
             \le C\{\sqrt{M D}+M D+e^{-5M}\}.}                    \tag{4}
$$
One may center at the mean at a cost of a factor two.

It is useful to have a weighted version. For fixed $c_0$ and $d\ge0$ with $c_0 d\le1/4$,
$$
 \mathbb E_p\!\left[|X-m|(M+X)e^{c_0 d X}\right]
     \le C M e^{8c_0d M}
           \{\sqrt{M D}+M D+e^{-4M}\}.                            \tag{5}
$$
For $X\le8M$ this is (4). On the remaining set use the previous bound on $|X-m|$ and integrate the exponential tail of the excess with its first two powers. Its contribution is $O(M^2e^{-5M} e^{8c_0dM})$. The estimate states an **absolute moment**, not a bound on the untruncated second moment by $O(MD)$. A probability of order $D$ at distance comparable to $M$ is allowed.

## 4. Which measurements are used

For each of the two multipliers in §2 one can use the indicated sign test alone, at its corresponding lag, or the conditional average of the shorter-lag sign in the longer arc. The signs depend on the transfer itself. The same observation applies to the unweighted estimate using $W=\lambda^a$ in the earlier proof. A universal bound on opposite covariance is convenient since it is independent of these unknown kernels. The last step taking the vacuum probability to one in [the entropy proof](WILSON_MEAN_CUBE_ENTROPY.md) will also use the leading two levels, for which arbitrary gauge-invariant tests are allowed without imposing spatial symmetry.
