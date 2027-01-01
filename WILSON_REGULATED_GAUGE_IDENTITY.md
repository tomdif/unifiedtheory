# Gauge identity with two compact covariance cutoffs

29 December 2026 · Algebraic proof for review · [Definitions](WILSON_JOINT_LOCAL_FLOW.md) · [Bounds](WILSON_JOINT_POWER_COUNTING.md)

## 1. Statement

Use the finite torus, formal orders and insertions of [the joint flow](WILSON_JOINT_LOCAL_FLOW.md#2-bare-functions-and-finite-polynomials). Write $H=d^*d$, $M=M_s$ on link or vertex components as appropriate, $G=G_s$, and $U=G D^*$. At external fields $(x,0,0)$ put $f_s(x)=\partial_x V_s(x,0,0)$. Use ordinary real vectors in the following polarized coefficients:
$$
 \begin{aligned}
 B_s(x)\omega
    &= [Q c]_s(x,\omega,0)_{\text{one ghost}},\\
 T_s(x;\omega,\zeta)
    &= [\tfrac12[c,c]_g]_s(x,\omega\wedge\zeta,0)_{\text{two ghosts}} .
 \end{aligned}                                                       \tag{1}
$$
The two arguments in the second line have the convention (5) of the joint flow. The symbols in brackets denote the normalized insertions. Both start with $g$. Then
$$
 \boxed{\begin{aligned}
  f_s(x)\cdot(D\omega+M B_s(x)\omega)
       + (Hx)\cdot B_s(x)\omega
    ={}& \operatorname{Tr}\big(M\,\partial_x(B_s(x)\omega)\big)\\
       &+\operatorname{Tr}\big(M\,T_s(x;\omega,\cdot)\big) .
 \end{aligned}}                                                       \tag{2}
$$
The traces are over links and vertices respectively, with all colors. The test $\omega$ is arbitrary. For the main application $x$ will be a gradient, hence $Hx=0$. Formula (2) remains true with the orientation parameter $\tau$.

## 2. The determinant and gauge directions

At $a=x+y$ set
$$
  K=D+Q(a),\qquad L=(I+U Q(a))^{-1},\qquad
  \xi=L\omega,\qquad I(a)=V^b(a)-\log\det(I+U Q(a)),\qquad F=\partial_a I .
$$
Here $L$ is a formal inverse on **all** vertices, allowed since $U Q$ has positive order. Let $\langle\cdot\rangle_x$ be the normalized formal average over $y$ with Gaussian covariance $C_s$ and tilt $e^{-I(x+y)}$. Odd contraction in [equation (2) of the joint flow](WILSON_JOINT_LOCAL_FLOW.md#1-conventions) gives
$$
  f_s=\langle F\rangle_x,\qquad
  B_s(x)\omega=\langle Q\xi\rangle_x,\qquad
  T_s(x;\omega,\zeta)=\langle[\xi,L\zeta]_g\rangle_x .                \tag{3}
$$
Indeed, with external $c$ and zero external $\bar c$, contraction of a polynomial of the total ghost alone replaces that ghost by $L c$ in the normalized odd average. To see this, write the fluctuation as $v,\bar v$ with covariance $G$ tilted by $\exp(-\bar v^t W(c+v))$. Moving the leftmost $v_i$ through the expectation by its pairings with $\bar v_j$ gives $-\sum_j G_{ij}(W(c+v))_j$ in its place, since the remaining polynomial uses only $c+v$. Adding $c_i$ and multiplying by $(I+GW)^{-1}$ gives the replacement, iterated in the original order. This verifies (3) even for a singular covariance.

In the next two identities $\xi,\zeta$ are held fixed when differentiating. Write $R_\xi h=(\partial_h K)\xi$ and $\operatorname{ad}_\xi\zeta=[\xi,\zeta]_g$. Then
$$
 \begin{aligned}
    (\partial_a V^b+Ha)\cdot K\xi&=\operatorname{Tr}R_\xi,\\
              (\partial_{K\xi}K)\zeta
                          &=R_\xi K\zeta+K\operatorname{ad}_\xi\zeta .
 \end{aligned}                                                       \tag{4}
$$
The first follows from gauge invariance of every face and invariance of the Haar volume in log coordinates. The divergence of $K\xi$ with respect to $\prod_e\det R_e$ times ordinary volume is zero. Here the exponential Jacobian $R_e$ is distinct from $R_\xi$. The second is the bracket identity of the right action, which can be checked on one group link. The variation of $U_{ij}$ is $-g\xi_i U_{ij}+U_{ij} g\xi_j$. Differentiating the corresponding variation for $\zeta$ in that direction and subtracting the reverse order gives the same variation with $[\xi,\zeta]_g$ as parameter. Passing to log coordinates preserves the bracket, since the second derivative of the coordinate map is symmetric. These local analytic identities apply to formal coefficients.

Now restore $\xi=L\omega$ as a function. Its derivative is $-L U R_\xi$. By (4)
$$
 \begin{aligned}
   \partial_{K\xi}\log\det(I+UQ)
       &=\operatorname{Tr}(LU R_\xi K)+\operatorname{Tr}(LU K\operatorname{ad}_\xi),\\
               LU K&=I-L M .
 \end{aligned}
$$
The second identity uses $U D=1-M$, also at the zero mode. The adjoint action is traceless. Consequently
$$
 (F+Ha)\cdot K\xi
     =\operatorname{div}_a(K\xi)
                     +\operatorname{Tr}(L M\operatorname{ad}_\xi).    \tag{5}
$$
Indeed the divergence differentiates $\xi$ as well and equals $\operatorname{Tr}R_\xi-\operatorname{Tr}(K L U R_\xi)$. This accounts for the sign of the residual vertex trace.

## 3. The Gaussian contraction

Let $P_b=C_s H$ and $P_l=D U$. As polynomial operators,
$$
       P_b+P_l=1-M,\qquad P_b D=0,\qquad
       K\xi=D\omega+(1-P_l)Q\xi,\qquad
       (1-P_b)K\xi=D\omega+M Q\xi .                                  \tag{6}
$$
The third follows from $\xi=\omega-U Q\xi$. Gaussian integration by parts coefficient by coefficient gives
$$
 \langle(H y)\cdot K\xi\rangle_x
     =\langle\operatorname{div}_a(P_b K\xi)-F\cdot P_b K\xi\rangle_x.
$$
This requires only the covariance, even when $P_b$ is singular. Since $H D=0$, averaging (5) and using (6) now gives
$$
 \left\langle F\cdot(D\omega+M Q\xi)+(Hx)\cdot Q\xi\right\rangle_x
    =\left\langle\operatorname{div}_a(M Q\xi)+
                      \operatorname{Tr}(L M\operatorname{ad}_\xi)\right\rangle_x.
$$
In the derivative of the normalized average $B_s(x)\omega$ we have
$$
 \operatorname{Tr}(M\partial_x(B_s\omega))=
 \langle\operatorname{div}_a(M Q\xi)-F\cdot M Q\xi\rangle_x
                              + f_s(x)\cdot M B_s(x)\omega .
$$
Substitution and cyclicity of the last trace using (3) prove (2).

The calculation did not integrate an unregulated determinant off the Coulomb slice. All formal integrations occurred with the compact covariances. The factors $M$ on both traces are essential for estimating them at large length.

