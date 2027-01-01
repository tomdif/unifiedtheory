# Extending the first spatial moment to growing random tests

28 December 2026 · Analytic proof for review · [Fixed tests](WILSON_CRITICAL_LINK_MOMENTS.md) · [Application to curvature](WILSON_GROWING_ROOT_FLATNESS.md)

## 1. The estimate

Use the full periodic Wilson law and the [critical hypotheses and notation](WILSON_CRITICAL_LINK_MOMENTS.md#1-hypotheses-and-conclusion), with $|h|\le1$. In brief $P_i$ integrates link $i$, $Q_i=1-P_i$, $a_i=Q_i h$, $H=\sum_i Q_i$, $E=\sum_i\|a_i\|^2>0$, $q=R^2\|Hh\|^2/E\to0$ and $2D/W\le1+o(1)$ for the zero-floor ball of radius $R$. Here $x_i$ is the link midpoint, $d_{ij}=x_j-x_i$ the shortest displacement, $\delta_{ij}=\min(|d_{ij}|,R)$, and $i\sim j$ denotes distinct links on a common face. Use ordered pairs. Write $\mathcal P$ for the distinct noncofacial pairs. We use
$$
       N=\sum_{(i,j)\in\mathcal P}\delta_{ij}^2\|Q_j a_i\|^2=o(E),
                 \qquad \sum_i\|a_i\|^2=E.                         \tag{1}
$$
The first statement, including consecutive collinear pairs, is part of the fixed-test result.

Let $1\le L$, $L^2=O(R)$ and $L/R\to0$. Consider a scalar list $v_i$ measurable off coordinate $i$, with $|v_i|\le K L$ and the following two bounds:
$$
 \begin{aligned}
  |v_i-v_j|&\le K\delta_{ij},\\
  T(v):=\sum_{(i,j)\in\mathcal P}\mathbb E\, a_i^2
                                  \operatorname{Var}_j(v_i)&=O(E).
 \end{aligned}                                                       \tag{2}
$$
Here $\operatorname{Var}_j$ is conditional variance given all except $j$. The first line may fail for a pair on an event measurable off *both* links, of probability at most $\epsilon$ per pair, provided $n^2 L^2\epsilon=o(E)$ where $n$ is the site count. Then
$$
          \boxed{\displaystyle
          \sum_{i,j\sim i} d_{ij}\,\mathbb E[(v_j-v_i)a_i a_j]
                                                  =o(E).}           \tag{3}
$$
One can take a vector list and contract the identity componentwise. An $o(E)$ error for bounded tests cannot directly be multiplied by the growing size $L$. The key here is a squared norm estimate using differences of the list.

## 2. Conditional algebra for two links

On a pair in $\mathcal P$, condition on its exterior. The two links are independent under this conditional law. Write
$$
       a_i=u_i+b,\qquad a_j=u_j+b,\qquad
       u_i=P_j a_i,\quad u_j=P_i a_j,\quad b=Q_iQ_jh .
$$
The $u$ terms are centered functions of their respective single variables and $b$ is centered in each. Let $s_i^2=\operatorname{Var}_j v_i$ and $s_j^2=\operatorname{Var}_i v_j$, constants given this exterior. Denote conditional norms by $|\cdot|_2$ and conditional integration by brackets. If $|v_i-v_j|\le K\delta_{ij}$, then
$$
\begin{aligned}
 |\langle(v_i-v_j)a_i a_j\rangle|
 &\le K\delta_{ij}|b|_2^2+
            (s_i|u_i|_2+s_j|u_j|_2)|b|_2,\\
 |\langle(v_i-v_j)^2a_i a_j\rangle|
 &\le K^2\delta_{ij}^2 |b|_2^2+
    2K\delta_{ij}(s_i|u_i|_2+s_j|u_j|_2)|b|_2
                         +2s_i s_j|u_i|_2|u_j|_2 .                 \tag{4}
\end{aligned}
$$
Indeed $v_i$ depends only on link $j$ here and conversely. The $u_i u_j$ term is zero in the first line. In the second only the product $-2v_i v_j$ survives on $u_i u_j$, giving the last term. For $u_i b$ subtract the conditional mean of the multiplier in $j$. Its conditional standard deviation is at most $s_i$ for the difference, and $2K\delta_{ij}s_i$ for its square by the two-copy formula. Integrate in $i$ by Cauchy–Schwarz. Interchange the indices for $u_j b$.

In particular, summing the second bound after averaging the exterior costs $O_K(N+\sqrt{N T(v)}+T(v))$ since $|u_i|_2^2\le\langle a_i^2\rangle$. The first bound multiplied by $\delta_{ij}$ costs $O_K(N+\sqrt{N T(v)})=o(E)$. On exceptional exteriors the squared-difference sum costs at most $O_K(n^2 L^2\epsilon)$ since $|a_i|\le2$. For the first bound one can use the exceptional allowance only at $\delta_{ij}\le L$, since at larger distances $|v_i-v_j|\le2K\delta_{ij}$ holds everywhere.

## 3. A squared norm with a growing multiplier

Fix a smooth odd $\psi$ supported in $|x|<1/4$ and put $\psi_{zi}=\psi((x_i-z)/R)$ in periodic coordinates. Set $t_{zi}=\psi_{zi}v_i$ and $b_z=\sum_i t_{zi}a_i$. We claim
$$
                          \sum_z\|b_z\|^2=O(R^4 E).                 \tag{5}
$$
Pointwise expansion gives exactly
$$
 \sum_z\|b_z\|^2 =
   \left\langle Hh,\sum_i\Big(\sum_z\psi_{zi}^2\Big)v_i^2 a_i\right\rangle
     -\tfrac12\sum_{z,i,j}\mathbb E[(t_{zi}-t_{zj})^2a_i a_j].
$$
The second sum costs $O(R^4 E)$. Indeed for each pair the multiplier occurs at $O(R^4)$ centers. Its differences are bounded by $C\delta_{ij}$ outside the same exceptional events by (2), since $L/R$ is bounded. Its conditional standard deviations cost at most $\|\psi\|_\infty$ times those in (4). Use §2, and on cofacial pairs use bounded degree and Cauchy–Schwarz.

For the first term let $r_i=R^{-4}(\sum_z\psi_{zi}^2)v_i^2a_i$. Then $Q_i r_i=r_i$, $\sum_i\|r_i\|^2=O(L^4 E)$ and
$$
           \sum_{(i,j)\in\mathcal P}\|Q_j r_i\|^2
                       \le C(L^4 N+L^2 T(v)).
$$
For this use the conditional decomposition $a_i=u_i+b$ in §2. On $u_i$ the standard deviation of $v_i^2$ costs at most $2KL s_i$, and on $b$ use the maximum and contraction. For noncofacial distinct pairs $\langle r_i,r_j\rangle=\langle Q_j r_i,Q_i r_j\rangle$. Thus $\|\sum_i r_i\|=O(L^2\sqrt E)$. Pairing with $Hh$ costs at most $O(R^4 E L^2\sqrt q/R)=o(R^4 E)$, proving (5).

## 4. Testing the ball

We use $A_z=R^2\sum_j p_{zj}Q_j$ with the quadratic endpoint averages and $Z_z=2A_z(1+A_z)^{-1}$. From the [spectral remainder](WILSON_BALL_BOUNDARY_LAW.md#2-recovering-the-mixed-form),
$$
 \sum_z\|(A_z-Z_z)h\|^2=o(R^6 E),\qquad
 \sum_{z,i:\psi_{zi}\ne0}\|Q_i Z_z h\|^2=O(R^4 E).
$$
The second bound follows from the fixed interior support as in [the original first moment](WILSON_CRITICAL_LINK_MOMENTS.md#3-testing-by-another-list-of-residuals). Each $t_{zi} a_i$ is centered in $i$. Pair the remainder with $b_z$ using (5), and $Q_i Z_z h$ with $t_{zi}a_i$ at cost $O(L R^4 E)$. Thus
$$
 \sum_{i,j} K_{ij}\mathbb E[v_i a_i a_j]=o(E),\qquad
       K_{ij}=R^{-3}\sum_z\psi_{zi}p_{zj} .                         \tag{6}
$$
Here $K_{ii}=0$ by oddness. When $|d_{ij}|<R/2$ the profile is quadratic throughout the support. Constants and even powers cancel by reflection about the midpoint, including the endpoint correction. Hence
$$
          K_{ij}=d_{ij}\cdot\int\psi\nabla p + O(|d_{ij}|/R)
$$
by Riemann summation of $-2x\psi(x)$ on the half-shifted grid. The leading coefficient is antisymmetric. The error summed on cofacial pairs is $O(L E/R)$. On noncofacial pairs, in conditional notation $|\langle v_i a_i a_j\rangle|\le K L |b|_2^2+s_i|u_i|_2|b|_2$. This costs at most $C(LN+\sqrt{NT(v)})/R$ in the error. On pairs with $|d_{ij}|\ge R/2$, use $|K_{ij}|\le C R$ and the same conditional bound, giving $O(LN/R+\sqrt{NT(v)})$.

Now combine the two orders of each remaining pair. On the noncofacial terms the antisymmetric coefficient gives the first line of (4) multiplied by at most $C\delta_{ij}$, hence $o(E)$ in total. What remains is (3) contracted against $\int\psi\nabla p$. Taking $\psi$ equal to a coordinate times a radial bump gives all four components. This proves the claim.
