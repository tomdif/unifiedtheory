# Evaluation of the Wilson spin coefficients in three and four directions

27 December 2026 · Proof for review · [Cell problem](WILSON_SPIN_CELL_PROBLEM.md) · [Empirical passage](WILSON_CORRECTOR_FORM_LIMIT.md)

## 1. Result

Use [the cell formulas (3)](WILSON_SPIN_CELL_PROBLEM.md#2-completing-the-square) with $d=3,4$, $w=\sum_{i=1}^d t_i$, $t_i=|e^{ip_i}-1|^2$, and let
$$
     G=G_4=\int s_d(p)\,dp,\qquad
                I_d=\int\frac{t_1 t_2}w s_d(p)\,dp .
$$
Here $s_d$ integrates over the remaining $4-d$ frequencies of the four-dimensional Green function. Then $M_\tau(v)=\mu_\tau |v|^2$ and
$$
 \boxed{\begin{aligned}
     \mu_1&=(d-1)\big[\tfrac12+(8-64/d)G-8(d-2)I_d\big],\\
     \mu_\tau&=\mu_1+(1-1/\tau)\,2(d-1)(4G/d-I_d),\\
     \mu_\infty&=(d-1)\big[\tfrac12+(8-56/d)G-(8d-14)I_d\big] .
 \end{aligned}}                                                       \tag{1}
$$
In particular in four dimensions
$$
             I_4=G/3,\qquad
        \mu_1=\tfrac32-40G,\qquad \mu_\infty=\tfrac32-36G .             \tag{2}
$$
In three spatial directions $\mu_\infty=1-(64/3)G-20 I_3$. Both $\mu_\infty$ are strictly below $-2$, and the penalty-one value is still lower. The scalar probe in the same law has coefficient $8(d-1)G>0$. The sign is for the full Hessian with the specified unit-sphere normalization.

## 2. The direct term

Below an edge symbol $X_i$ means one color of $\mathcal X_i$ unless a cross product is being formed. A product of Fourier variables with a bar on the first factor denotes the corresponding covariance density, to be integrated. Thus
$$
   \mathbb E[\bar X_i X_j]=s_d(\delta_{ij}-\bar g_i g_j/w),\qquad
                   Z_{ij}=g_i X_j-g_j X_i .
$$
Use $T=\int t_i s_d=1/4$ by four-dimensional symmetry, for either $d$. For $i\ne j$ the integrated one-color moments in this orientation are
$$
       \mathbb E Z_{ij}^2=2T,\qquad
       \mathbb E X_i Z_{ij}=T/2,\qquad
       \mathbb E X_j Z_{ij}=-T/2 .
$$
Indeed the longitudinal component of $X$ cancels from $Z$, leaving the multipliers $-g_j,g_i$ respectively for the last two cross covariances. The real part of $g_j$ is $-t_j/2$. As a convention these integrated expressions are for real fields at a common site. For two isotropic color vectors $x,y$ of scalar cross covariance $c$ one has
$\mathbb E[(x\times u)\cdot(y\times v)]=2c\,u\cdot v$.

In $C$ of [the spin expansion §2](WILSON_SPIN_EXPANSION.md#2-coefficients) the first term contributes $8(d-1)G |v|^2$ by the transverse trace. For one pair, $2\mathcal A v\cdot B^0 v$ gives
$$
         -4T(|v_i|^2+|v_j|^2)+16T\,v_i\cdot v_j .
$$
The $Z$ quadratic gives $-16T\,v_i\cdot v_j$, and $Q$ has zero mean by color symmetry. Hence
$$
                    \bar C(v)=(d-1)(8G-1)|v|^2.                     \tag{3}
$$

## 3. Minimizing the first correction

Let $D=\delta^* W$ on coefficients, with $\delta^*\mathcal A=0$ by transversality. For an input with just component $k$ equal to a color vector $v_k$, the output symbols are
$$
 \begin{aligned}
       D_k&=-w X_k\times v_k ,\\
       D_i&=-2(2+\bar g_k)Z_{ik}\times v_k,\qquad i\ne k .
 \end{aligned}                                                        \tag{4}
$$
In the first line sum all incident faces **before squaring**, using $\sum_i\bar g_i Z_{ik}=w X_k$. In the second the contribution of the transported spin difference terms is $-2\bar g_k Z_{ik}\times v_k$, and the leading curl contributes $-4 Z_{ik}\times v_k$ from $\delta^* K=Z$. These formulas hold also when $i>k$ by reversing the face orientation.

The energy $\|U v\|^2$ is the integral of the output square of (4) divided by $w$. For one unit input in component $k$ the row $k$ contributes $2(d-1)T=(d-1)/2$. Each other row contributes
$$
  8\int\frac{(4-t_k)(t_i+t_k)}{w}s_d(p)\,dp
        =\frac{64}d G-8\big[T-(d-2)I_d\big].
$$
Here $|2+\bar g_k|^2=4-t_k$ and $\int t_k^2 s_d/w=T-(d-1)I_d$ by summing over directions. All quantities are finite by $s_d\in L^1$.

The integrated mixed terms for inputs $k\ne j$ vanish. For row $k$ the scalar cross covariance is proportional after division by $w$ to $(2+\bar g_j)g_j s_d$, odd and purely imaginary in $p_j$, since $(2+\bar g_j)g_j=2i\sin p_j$. Row $j$ works the same way. For row $i$ different from both, $\mathbb E[\bar Z_{ik} Z_{ij}]=\bar g_k g_j s_d$, so the product contains $(2+g_k)\bar g_k (2+\bar g_j)g_j$ against an even weight in each coordinate. This integral is zero as well. The crossed color factors only multiply these expressions by real scalar products. Subtracting the total from (3) proves the first line of (1).

## 4. Cost of the divergence constraint

With just component $k$ nonzero, $U=\delta D/w$ gives $JU=-\sum_i\bar g_i D_i/w$. By (4) this is $(4+3\bar g_k)X_k\times v_k$. Since $R$ uses a backward shift, it contributes $2(1+\bar g_k)X_k\times v_k$. Thus
$$
               r v=-\sum_k(2+\bar g_k) X_k\times v_k .               \tag{5}
$$
The off-diagonal terms again vanish by the product of two odd factors from the covariance $\mathbb E[\bar X_k X_j]$. Per unit input the norm square is
$$
       2\int(4-t_k)(1-t_k/w)s_d(p)\,dp=2(d-1)(4G/d-I_d).
$$
This proves the remaining lines of (1). The quantity is strictly positive by its integral.

## 5. Four-dimensional evaluation and signs

For $d=4$ integrate the derivative of $\sin p_1/w$ over the momentum torus. The integral over the sphere excised about the origin vanishes in the limit, as its area is $O(r^3)$ and the field is $O(1/r)$. Consequently
$$
        G-\tfrac18=\int\frac{\cos p_1}{w}
              =\int\frac{2\sin^2 p_1}{w^2}
              =\tfrac12 G-\tfrac12\int\frac{t_1^2}{w^2}.
$$
It follows that $\int t_1^2/w^2=1/4-G$ and $3I_4=G$. This yields (2).

For the signs an elementary lower bound suffices. With $r=\tfrac14\sum_{i=1}^4\cos p_i$, the distribution is invariant under $r\mapsto-r$, so $G=\tfrac18\int(1-r^2)^{-1}>\tfrac18(1+\int r^2)=9/64$. This is strict since $r$ is nonzero on a positive-measure set. Use $I_3>0$ in the three-dimensional formula. It follows also that adding the Ricci term $+2$ of the product of unit three-spheres to the **ambient** Hessian restricted to horizontal directions would still leave a negative limiting constant. The spatial derivative cost, any further terms from changing the metric or passing to an orbit space, and derivatives with respect to the sampled links are separate.
