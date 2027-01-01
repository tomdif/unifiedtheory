# A bounded potential for a list of spatial marks with variable strengths

29 December 2026 · Proposed proof for review · [Selected link problem](WILSON_SELECTED_CHART_DISTANCE.md) · [Wilson application](WILSON_SPARSE_WILSON_TESTS.md)

## 1. Construction

Fix $2<p<3$, for example $p=5/2$, and a length $D\ge1$. Let $y$ run through a finite list of centers in $\mathbb R^4$, with strengths $q_y\in[0,1]$. Define
$$
 K(z)=(1+|z|^2/D^2)^{-p/2},\qquad K_{yz}=K(y-z).
$$
There are uniquely determined nonnegative numbers $\alpha_y$ satisfying
$$
            \alpha_y=q_y^2(1-H(y))_+,\qquad
       H(x)=\sum_y K(x-y)\alpha_y .
                                                                    \tag{1}
$$
Use the vector field and matrix
$$
 \begin{aligned}
    V(x)&=\sum_y(x-y) K(x-y)\alpha_y,\\
    J(x)&=\nabla V(x)=\sum_y K(x-y)\alpha_y
       \left(I-p\,\frac{(x-y)(x-y)^t}{D^2+|x-y|^2}\right).
 \end{aligned}                                                       \tag{2}
$$
The following bounds are independent of the number and spacing of the centers, and hold on the whole space:
$$
 \boxed{\begin{aligned}
        &0\le H\le 2^p,\qquad
                   H(x)\ge \tfrac12 3^{-p/2}q_y^2 \quad(|x-y|\le D),\\
        &|\nabla H|+\|\nabla J\|\le C/D,\qquad
              \|J\|\le C,\qquad |V|\le C D\sum_y q_y^2,\\
        &|V_q(x)-V_{q'}(x)|\le C D\|q-q'\|_2,\qquad
              \|J_q(x)-J_{q'}(x)\|\le C\|q-q'\|_2 .
 \end{aligned}}                                                       \tag{3}
$$
A crucial sign for any positive semidefinite real four-by-four $G$ is
$$
       (\operatorname{tr} G)\operatorname{tr}J
                    -\operatorname{tr}(GJ)
               \ge (3-p) H\,\operatorname{tr}G .                      \tag{4}
$$
Indeed a single bracket in (2) has trace at least $4-p$ and is bounded above by $I$. The upper threshold $p<3$ comes from this step.

## 2. Equilibrium and sensitivity

To see positivity of the kernel matrix, take $T$ with density $t^{p/2-1}e^{-t}/\Gamma(p/2)$ and an independent standard Gaussian vector $Z$ in $\mathbb R^4$. With $w=\sqrt{2T}\,Z/D$,
$$
          \mathbb E e^{i w\cdot x}=\mathbb E e^{-T |x|^2/D^2}=K(x).
$$
Hence $u^t K u=\mathbb E|\sum_y u_y e^{-iw\cdot y}|^2\ge0$ for real lists $u$. Minimize
$$
          \tfrac12 \alpha^t K\alpha+
          \tfrac12\sum_{q_y>0} \alpha_y^2/q_y^2-\sum_y\alpha_y
$$
over $\alpha\ge0$ with $\alpha_y=0$ when $q_y=0$. The other coordinates have a strictly convex coercive objective. The one-sided optimality conditions are exactly (1).

At a center of positive $\alpha_y$ we have $H(y)\le1$. At any $x$ take a nearest such center $y$. For each other active $z$, $|y-z|\le 2|x-z|$, so $K(x-z)\le2^p K(y-z)$. This proves the uniform upper bound, including the trivial case of an empty active set. At an arbitrary center $y$, either $H(y)\ge1/2$ or $\alpha_y\ge q_y^2/2$. For a nearby $x$ in the first case we need to compare $H(x)$ and $H(y)$ as well. The elementary inequality $1+|x-z|^2/D^2\le 3(1+|y-z|^2/D^2)$ for $|x-y|\le D$ gives $H(x)\ge3^{-p/2}H(y)$. In the second case just use the $y$ term in (1).

The derivative bounds follow by differentiation of the kernels and the upper bound on $H$. Since $|x-y|K(x-y)\le C D$, $|V|\le C D\sum_y q_y^2$. If the distance from $x$ to every center is at most $L$, we also have $|V|\le 2^p L$.

For stability let primes indicate the other list and write $a_y=(1-H(y))_+$, with $a'_y$ defined in the same way. Then with $u=\alpha-\alpha'$,
$$
 \begin{aligned}
    u^t K u
       &\le\sum_y(q_y^2a_y-(q'_y)^2a'_y)(a'_y-a_y)\\
       &=\sum_y\left[(q_y-q'_y)^2a_ya'_y
                                      -(q_y a_y-q'_y a'_y)^2\right]
            \le\|q-q'\|_2^2.                                       \tag{5}
 \end{aligned}
$$
Indeed $H(y)=1-a_y+(H(y)-1)_+$ and the positive excess vanishes whenever $\alpha_y>0$, giving the required one-sided sign also when the active sets differ. The estimate is global in the parameters and uses no differentiation of the active set.

For any $x$ and component $i$ the Gaussian identity
$$
            x_i K(x)=
       D\,\mathbb E\left[\frac{Z_i}{i_{\rm c}\sqrt{2T}}\,
                                             e^{i_{\rm c} w\cdot x}\right]
$$
holds by Gaussian integration by parts, where $i_{\rm c}$ denotes the imaginary unit. The squared norm of the multiplier on the right without $D$ is $1/(p-2)$ by the gamma integral. For the derivative in $x_j$ the full multiplier is $Z_iZ_j$, with bounded second moment. Differentiation is justified by the integrability of the product. Multiplying by the Fourier sum of $u$ and using Cauchy–Schwarz proves the last line of (3) by (5). The **lower** threshold $p>2$ is needed in this calculation. Thus there is an interval in which the spatial sign (4) and the dimension-independent sensitivity estimate both hold.

## 3. Many lengths in a single test

For the selected law we will use a variant covering many lengths at once. Suppose the centers lie in a box of side $L$ with $L$ large, and attach a size $d\le D_y\le L$ to each, $d\ge1$. Evaluate only at points of this box or a fixed multiple about it. Put $s_0=L^{-4}$, and
$$
 \begin{aligned}
 K((x,r),(y,R))&=\frac{\exp(-s_0 A)}{A},
                          \qquad A=|x-y|^2+r^2+R^2,\\
 K_{yz}&=K((y,D_y),(z,D_z)),\qquad L_y(x)=K((x,d),(y,D_y)),\\
 h_y&=\sum_z K_{yz}\alpha_z,\quad
              \alpha_y=(D_y q_y)^2(1-h_y)_+,\\
 H(x)&=\sum_y L_y(x)\alpha_y,\qquad
            V(x)=\sum_y(x-y)L_y(x)\alpha_y,\qquad J(x)=\nabla V(x).
 \end{aligned}                                                       \tag{6}
$$
The same minimization and sensitivity proof applies, now with $D_y q_y$ in place of $q_y$. This is the exponent two with a large-distance regularization. The sign is uniform for large $L$:
$$
 \boxed{\begin{gathered}
  0\le H\le C,\qquad H(x)\ge c q_y^2\quad\text{if }|x-y|\le D_y,\\
  |V(x)|\le C\min\big(L,\sum_y D_y q_y^2\big),\quad
       \|J(x)\|\le C,\quad |\nabla H(x)|+\|\nabla J(x)\|\le C/d,\\
  (\operatorname{tr}G)\operatorname{tr}J-\operatorname{tr}(GJ)
                               \ge \tfrac12 H\,\operatorname{tr}G
                        \quad\text{for }G\succeq0,\\
  |V_q(x)-V_{q'}(x)|\le C\sqrt{\log(2L)}
                                  \left(\sum_y D_y^2(q_y-q'_y)^2\right)^{1/2},\\
 \|J_q(x)-J_{q'}(x)\|+|H_q(x)-H_{q'}(x)|\le
                    \frac C d \left(\sum_y D_y^2(q_y-q'_y)^2\right)^{1/2}.
 \end{gathered}}                                                      \tag{7}
$$

For the upper bound on $H$ choose an active $y$ minimizing $|x-y|^2+D_y^2$. For every active $z$,
$$
      |y-z|^2+D_y^2+D_z^2\le C(|x-z|^2+d^2+D_z^2).
$$
All exponential factors lie between $1/2$ and one for large $L$ on the stated domain. Thus $L_z(x)\le C K_{yz}$ and $H(x)\le C h_y\le C$. If $|x-y|\le D_y$, conversely $L_z(x)\ge c K_{yz}$ for every $z$ by the triangle inequality. When $h_y\ge1/2$ this gives the lower bound. Otherwise $\alpha_y\ge D_y^2 q_y^2/2$ and $L_y(x)\ge c/D_y^2$. The bound for $V$ uses $|x-y|L_y(x)\le C/D_y$ or $|x-y|\le C L$ with the bound on $H$. A summand in $J$ is now $\alpha_y L_y(x)$ times the matrix
$$
       I-2(1/A+s_0)(x-y)(x-y)^t,\qquad A=|x-y|^2+d^2+D_y^2 .
$$
The subtracted positive matrix has trace at most $2+C/L^2$. This proves the sign by (4)'s argument. Differentiating shows the indicated spatial bounds, using $A\ge d^2$ and $s_0|x-y|\le C L^{-3}$.

## 4. Sensitivity across lengths

With $Z$ a standard four-dimensional Gaussian, write
$$
      K_{yz}=\int_{s_0}^{\infty}
       \mathbb E\!\left[e^{-tD_y^2+i_{\rm c}\sqrt{2t}Z\cdot y}
                        e^{-tD_z^2-i_{\rm c}\sqrt{2t}Z\cdot z}\right]dt .
$$
This proves positivity. As in (5) the square integral of the sum of the second features with coefficients $\alpha_y-\alpha'_y$ is at most $\sum_y D_y^2(q_y-q'_y)^2$. For the evaluation of $H(x)$ the first feature has squared norm at most $1/(2d^2)$. For $V_i(x)$ multiply this feature by $Z_i/(i_{\rm c}\sqrt{2t})$. Its squared norm is bounded by $C\log(2L)$, by integrating $e^{-2td^2}/(2t)$ starting at $s_0$. For $J_{ij}(x)$ the corresponding multiplier is $Z_iZ_j$ and costs at most $C/d^2$ in squared norm. Gaussian integration by parts and Cauchy–Schwarz prove the remaining assertions of (7). The logarithmic cost is incurred once, independent of how many lengths are represented.

