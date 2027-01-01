# The transverse cell square in the integrated Bochner estimate

27 December 2026 (New York) · Proof for review · [Derivative pairing](WILSON_TRANSVERSE_BOCHNER_PAIRING.md) · [Sample inequality](WILSON_BOCHNER_CANCELLATION.md)

## 1. A local choice tending to the desired multiplier

Use the four-dimensional Fourier notation and Gaussian means of [the spin cell problem](WILSON_SPIN_CELL_PROBLEM.md). Set $G=G_4$, $P_{\rm tr}=I-gg^*/w$, $\delta=-g$. Define symbols, with the origin irrelevant,
$$
  T_k^*(p)=\frac{-2\,\mathrm i\sin p_k}{w} P_{\rm tr},\qquad
  T_{k,n}(p)=-2\,\mathrm i\sin p_k\, w (w I-gg^*) L_n(w)^3 ,
             \quad L_n(w)=\tfrac1{16}\sum_{a=0}^{n-1}(1-w/16)^a .
                                                                         \tag{1}
$$
The superscript star in $T_k^*$ designates the target multiplier. We write the adjoint of any such matrix as a conjugate transpose when needed. $T_{k,n}=p_n(w)^3 T_k^*$, where $p_n=1-(1-w/16)^n$. These are real finite filters for finite $n$, since $\mathrm i\sin p_k$ and $g_j$ are real Laurent combinations of translations. They have the factor $w$, kill gradients in input and output, and their diagonal symbols integrate to zero by oddness in $p_k$. Thus they satisfy **all** the hypotheses of [the derivative pairing (2)](WILSON_TRANSVERSE_BOCHNER_PAIRING.md#1-choice-of-finite-tests-and-statement).

For a constant direction list $v$ and link input $a$ use the matrix
$$
       (T_n(v)a)_i=\sum_{j,k}(T_{k,n})_{ij}\,a_j\times v_k ,
$$
and likewise $T_*(v)$. Write $Y_n(v)=\delta[T_n(v)\mathcal X]$ for the Gaussian edge array as in the pairing, with the additional direction index of the difference. The Fourier covariance is $P_{\rm tr}/w$ on each color. Consequently
$$
 \begin{aligned}
        \mathbb E |Y_n(v)|^2
          &=\int |T_n(v)(p)|_{\rm HS}^2\,dp
                 =a_n |v|^2,\\
        a_n&=24\int\frac{\sin^2 p_1}{w^2} p_n(w)^6\,dp
                                \ \longrightarrow\ a_*=12 G-\tfrac32 .
                                                                         \tag{2}
 \end{aligned}
$$
The first identity uses $\delta^*\delta=w$ and $T_n$ annihilating the input longitudinal projection. The trace of $P_{\rm tr}$ is three and the color cross norm square is twice the squared length of the vector. Mixed terms integrate to zero by oddness in the distinct coordinates. For the limit use dominated convergence and [the integral of $2\sin^2 p_1/w^2$](WILSON_SPIN_COEFFICIENTS.md#5-four-dimensional-evaluation-and-signs). The limiting matrix and field are square integrable in these respective norms. In particular $Y_n(v)\to Y_*(v)$ in Gaussian mean square.

## 2. Pairing with the horizontal minimizing field

Let $Y_\infty(v)=-U v-V v$ denote [the constrained minimizing gradient (5)](WILSON_SPIN_CELL_PROBLEM.md#2-completing-the-square), using $U=P W$, $V=P J^*(R-JU)$. Here $P$ projects on gradients in the **difference** index, while $P_{\rm tr}$ in (1) acts on the link index. We claim
$$
      \boxed{\displaystyle
      \mathbb E\langle Y_\infty(v),Y_n(v)\rangle
          =2c_n |v|^2,\qquad
                  c_n=24\int\frac{\sin^2 p_1}{w^2}p_n(w)^3\,dp
                                     \longrightarrow a_* .}          \tag{3}
$$

First $JY_n=0$ by the transverse output of $T_n$, so the $V$ contribution vanishes. Put $D=\delta^* W$ and define $K(v)\mathcal X$ to have output $\mathcal X_i\times v_i$ in direction $i$. By [the explicit formula (4)](WILSON_SPIN_COEFFICIENTS.md#3-minimizing-the-first-correction),
$$
       P_{\rm tr}\big[-D v/w-K(v)\mathcal X\big]
                                           =2 T_*(v)\mathcal X.     \tag{4}
$$
Indeed for one input $v_k$, the $k$-th row of the bracket is zero. In every row $i$, including $k$, it is
$$
         \frac{2(2+\bar g_k)}{w}
                      (g_i\mathcal X_k-g_k\mathcal X_i)\times v_k .
$$
Projection kills the first term and preserves $\mathcal X$. Use $(2+\bar g_k)g_k=2\mathrm i\sin p_k$ to get (4). The expectation of the pairing of $\delta K(v)\mathcal X$ with $Y_n$ is zero. Indeed the $w$ from the differences cancels the covariance denominator, and $T_n$ is transverse in the input. The remaining integral pairs the diagonal color cross blocks of $K(v)$ with the diagonal blocks of $T_n(v)$, each latter block having zero integral. Since $U v=\delta D v/w$, this proves (3) by the same trace as in (2), now with one filter factor instead of two. All identities with $1/w$ in (4) are used after multiplication by $\delta$ in the pairing, or pointwise away from zero. We do not need finite variance for an undifferentiated stationary potential solving that equation.

## 3. The scalar cancellation

The vertical test contributes [the cost $12G-1/2$](WILSON_VERTICAL_BOCHNER_COST.md#3-constant-field-fourier-value). In the additional transverse test, completing the spatial square contributes $2\mathbb E\langle Y_\infty,Y_n\rangle-\mathbb E |Y_n|^2$ per frozen list. Completing the configuration derivative square subtracts the matrix norm integral in (2) once more. Thus the total constant on a unit list at filter $n$ is
$$
 \begin{aligned}
  \gamma_n
     &=\underbrace{(3/2-36G)}_{\text{constrained Hessian}}
           +2+(12G-1/2)+4c_n-2a_n\\
     &=-48\int \frac{\sin^2 p_1}{w^2}
                            (1-p_n(w)^3)^2\,dp
                         \ \longrightarrow\ 0 .                      \tag{5}
 \end{aligned}
$$
The constant $+2$ is the ambient Ricci term. To check the second line use $2a_*=24G-3$. The finite filter loss is nonpositive and vanishes by dominated convergence. The identity cancels the negative constant in the integrated **lower bound**. It does not assert that a lattice field attains equality in all the configuration derivative squares.
