# A Coulomb section controlled by a bounded two-form

29 December 2026 · Deterministic proof for review · [Assembly](WILSON_CHART_ASSEMBLY.md) · [Derivative](WILSON_LARGE_FRAME_DERIVATIVE.md)

## 1. A product rule on an open cube

Use a four-dimensional open cube of side $L\ge2$ in vertices, all positive links and cells that it contains, $D$ the vertex gradient (head minus tail), $d$ the curl, $J=(D^*D)^\dagger D^*$ and $T=d^*\Delta_2^{-1}$ the open inverse curl. Thus $Jd^*=0$, $d^*T^*=P_1=I-DJ$. Scalar cochain kernels act componentwise. Put $\lambda=\log(2L)$. We use [the reflected kernel estimates](WILSON_COULOMB_PATCH_MOMENTS.md#2-open-grid-operators). In particular $J,T^*$ have absolute row sums bounded by $C L$ and $D J,T^*d^*$ by $C\lambda$. For the latter use the bounded shifts of the mixed difference of the reflected inverse Laplacian. Equivalently $T^*d^*=d\Delta_1^{-1}d^*$ is the exact-form projection on two-forms, with a double difference kernel bounded by $C K_4$ by reflection. As usual $K_j(y,z)=(1+|y-z|_\infty)^{-j}$.

Take a link array $a=d^*\Theta$. We call $\Theta$ a primitive here in the sense of this adjoint equation. If $H_y$ is any field of linear maps with fixed finite-dimensional source and target, apply it at each link tail on the left. Then
$$
       H a=d^*(H\Theta)+R,\qquad
       |R_e|\le C\sum_{f\ni e}|\Theta_f|\sum_{j\subset\partial f}|D H_j| .
                                                                    \tag{1}
$$
In the two-form product use the base vertex of the face. This is immediate by subtracting the two values of $H$ on every incidence. It applies to left and right multiplication, to conjugation, and to brackets. All occurrences are internal, with no bond through the boundary. In particular when $J$ acts on this product it sees only $R$. When restricting to an open rectangular subbox, one must account separately for the terms of $d^*\Theta$ coming from omitted faces.

## 2. Uniqueness without diameter times the link norm

Use imaginary quaternion logs $u_e$ in **unscaled** coordinates, $U_e=\exp(u_e)$. Suppose $u=d^*\Theta$ and $u'=d^*\Theta'$ are two representatives of a connection with
$$
      \|u\|_\infty+\|u'\|_\infty+\|\Theta\|_\infty+
                          \|\Theta'\|_\infty\le c
$$
for a sufficiently small absolute $c$. They differ by constant conjugation. Indeed for a vertex gauge $h$, $h_y e^{u_e}=e^{u'_e}h_z$ on $e=yz$, so
$$
      D h_e=h_y u_e-u'_e h_y+E_e,\qquad
             |E_e|\le C(\|u\|_\infty+\|u'\|_\infty)|D h_e|.        \tag{2}
$$
Integrate the derivative of $e^{-t u'_e}h_y e^{t u_e}$ from zero to one. Its difference from the derivative at zero is bounded by a small factor times the norm of that derivative. Absorb to get (2).

Pair (2) with $D h$ in real coordinates and sum. Apply (1) to both principal terms. The $d^*$ pieces pair to zero since $d D h=0$. The two error pairings are bounded by $C(\|\Theta\|_\infty+\|\Theta'\|_\infty)\|D h\|_2^2$ by bounded incidence and the elementary product inequality. Thus $D h=0$. No spectral estimate with a length factor is needed here.

## 3. Removing an approximately transverse error

Suppose initial unscaled principal logs have the decomposition
$$
    u=d^*\Theta+v,\qquad
       H=\|\Theta\|_\infty,\quad A=\|u\|_\infty,\quad
       \rho=\|v\|_\infty,\qquad \lambda^2(H+A+L\rho)\le c .         \tag{3}
$$
For an absolute $c>0$ sufficiently small, there is a vertex gauge $\exp(\zeta)$ giving a representative $u'$ with
$$
  \boxed{\displaystyle
    D^*u'=0,\qquad
    \|D\zeta\|_\infty\le C\lambda\rho,\quad
    \|\zeta\|_\infty\le C L\lambda\rho,\quad
    \|u'\|_\infty\le A+C\lambda\rho,\quad
    \|T^*u'\|_\infty\le C\lambda(H+L\rho).}                        \tag{4}
$$
Since $d^* T^*u'=u'$, the last bound can be used in §2.

To prove this impose vertex mean zero on $\zeta$, and on the ball $\|D\zeta\|_\infty\le t=C_0\lambda\rho$ use $\|\zeta\|_\infty\le C L t$ by paths. Let $H_y(\zeta)=\operatorname{Ad}_{\exp(\zeta_y)}$. The transformed logarithm on $e=yz$ has the form
$$
   \log(e^{\zeta_y} e^{u_e}e^{-\zeta_z})
       = H_y(\zeta)u_e-D\zeta_e+N_e(\zeta).
$$
Writing its arguments as $(\zeta_y,D\zeta_e,u_e)$, $N$ vanishes for $D\zeta_e=0$, and its derivative in the difference at the all-zero point vanishes. By smoothness on a small fixed ball,
$$
 \|N\|_\infty\le C(A+Lt)t,\qquad
 \|N(\zeta)-N(\tilde\zeta)\|_\infty
                     \le C(A+Lt)\|D(\zeta-\tilde\zeta)\|_\infty .
$$
The derivative in the joint shift costs $C t$, absorbing the $L$ for the undifferenced argument.

Apply (1) to write $H(\zeta)u=d^*(H(\zeta)\Theta)+R(\zeta)+H(\zeta)v$. Then $\|R\|_\infty\le C H t$ and its Lipschitz bound in the gradient norm is $C H(1+Lt)$, by the same argument on differences of $H_y(\zeta)$. The Lipschitz bound for $H(\zeta)v$ is $C L\rho$. The Coulomb equation is exactly
$$
                 \zeta=J\big(R(\zeta)+H(\zeta)v+N(\zeta)\big).
$$
The right side has gradient Lipschitz constant at most $C\lambda(H+A+Lt+L\rho)$, less than $1/2$ by first fixing $C_0$ and then taking $c$ sufficiently small. At zero the gradient norm is at most $C\lambda\rho$. Choose $C_0$ above twice that constant, so the map is a contraction of the closed ball. The case $\rho=0$ uses $\zeta=0$.

The first bounds of (4) follow from the equation and the transformed logarithm. For the final one use $T^*D=0$, the row bounds of §1 and $\|R+H(\zeta)v+N\|_\infty\le C\rho$ by (3). Thus $\|T^*u'\|_\infty\le C(\lambda H+L\rho)$, which implies (4). This argument does not assume that the large cube admits a small gauge at the start. Its input (3) will be obtained by joining local frames.

