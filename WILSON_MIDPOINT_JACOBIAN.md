# A change of midpoint on many Wilson crossings

27 December 2026 · Proof for review · [One crossing](WILSON_MIDPOINT_DOMINATION.md) · [Transported curvatures](WILSON_TIME_TRANSPORTED_CURVATURE.md)

## 1. Setting and trace costs

Use the homogeneous positive $SU(2)$ Wilson coefficient $b$ on a rectangular lattice. Choose an axis as time. The transverse lattice is finite with three periods at least three. Take either stationary time or a time circle of $p\ge2$ ticks. Use $k$ successive steps, with $1\le k<p$ in the periodic case. Fix temporal gauge throughout this interval, starting at its first cut. Write $(X,Y)$ for the two cuts of any particular step in that frame. On every step add independently, conditionally on all fields, the full list of Euclidean midpoints
$$
                 Z=(X+Y)/2+\zeta/(2\sqrt b),
$$
where $\zeta$ is a list of independent standard real four-vectors. The steps can have different tests.

Let $M$ be the spatial half-weight and $U$ the unprojected transfer with kernel
$$
              U(X,Y)=M(X)M(Y)\prod_e e^{-b|X_e-Y_e|^2/2}.
$$
Use $P_S$ to average site gauges off the set of sites $S$, $\Pi=P_\varnothing$, $\lambda_0=\|U\|$ and $z(n)=\operatorname{Tr}(\Pi(U/\lambda_0)^n)$. Positivity of $U$ follows by the Gaussian Gram factorization below. Its strictly positive continuous kernel has a simple top eigenvalue and the positive top vector is gauge invariant by uniqueness. In the time-gauge segment the intervening steps are unprojected. Stationary expectations use this normalized top vector at the two ends. On the circle the untested closing factor is $\Pi U^{p-k}$. These descriptions follow by gauging away the time links in the segment and leaving the remaining rotations integrated.

The cost in the estimates below may always be taken to be
$$
    C_{\rm time}=\begin{cases}
                       1&\text{stationary},\\
                       z(p-k)/z(p)&\text{periodic}.
                 \end{cases}                                       \tag{1}
$$
If on each step the **integrated modified kernel** is invariant under simultaneous gauges off $S$, the periodic cost can be lowered to the minimum with
$$
                 H^{|S| k/p},\qquad H=100 e^6(1+b)^3 .                \tag{2}
$$
In particular a gauge-invariant step costs one. The site set can be the union of the exceptions on the tested steps. No evenness of the time period is required.

## 2. Two independent changes of variables on one step

Use real dimension $n=4$ times the number of spatial slots. Set $l_z(X)=e^{-b|z-X|^2}$ on this Euclidean space. With $d\Lambda(z)=(2b/\pi)^{n/2}dz$, the factor
$$
        l_z(X)l_z(Y)d\Lambda(z)
         =e^{-b|X-Y|^2/2}\,\mathcal N((X+Y)/2,I/(4b))(dz)
$$
is the original crossing with its midpoint. Let $\Phi,\Psi$ be two changes of variables for which the weighted substitutions $f\mapsto j_\Phi^{1/2} f\circ\Phi$ and $f\mapsto j_\Psi^{1/2}f\circ\Psi$ preserve the $L^2(d\Lambda)$ norm. For smooth diffeomorphisms the $j$'s are absolute Jacobians. Measurable triangular translations or rotations can use $j=1$ by iterated integration. Define
$$
        W(X,Y,z)=
       \frac{\sqrt{j_\Phi j_\Psi}\,l_{\Phi(z)}(X) l_{\Psi(z)}(Y)}
                                 {l_z(X)l_z(Y)} .
$$
Then, with separate choices on each step,
$$
                    \boxed{\displaystyle
                  \mathbb E\prod_{\ell=1}^k W_\ell\le C_{\rm time}.}  \tag{3}
$$
No dependence on earlier **steps** is allowed in the substitutions themselves. They can depend on the midpoint variables of their own step as specified by the isometry condition.

Indeed let $L$ be the integral operator from the cut space to the Euclidean midpoint space with kernel $l_z(X)M(X)$. The modified step is $T=A^*B$ with $A,B$ the two substitutions applied to $L$. Thus $A^*A=B^*B=L^*L=U$ and $\|T\|\le\lambda_0$. For stationary time contract the product between the unit top vectors and divide by $\lambda_0^k$. For periodic time use the trace norm on the untested positive factor $\Pi U^{p-k}$ and operator norms on the other steps. This proves (1) and (3).

For (2), each integrated $T$ commutes with $P_S$, hence can be compressed on both sides to that subspace in the trace. By Schatten Hölder,
$$
     \|P_S T P_S\|_{\mathcal S_p}
       \le\|A P_S\|_{\mathcal S_{2p}}\|B P_S\|_{\mathcal S_{2p}}
       =\|P_S U P_S\|_{\mathcal S_p}
       \le H^{|S|/p}\,(\operatorname{Tr}\Pi U^p)^{1/p}.
$$
The last inequality is [the closing gauge estimate (3)](WILSON_LONG_STRIPS.md#2-removing-just-the-necessary-gauge-averages). Its cap argument works for all $b>0$ with the displayed $H$. Apply Schatten Hölder to these $k$ compressed steps and the closing factor of exponent $p/(p-k)$. After normalization this proves (2).

**Saving the endpoint.** Both periodic costs can in fact use $k-1$ in place of $k$. By polar decomposition $T_i=U^{1/2}C_i U^{1/2}$ with $\|C_i\|\le1$. By cycling the two outside halves into the closing factor the trace has $k-1$ interior copies of $U$ and closing factor $\Pi U^{p-k+1}$. This proves the improvement of (1). For (2) first compress each step by $P_S$, then apply the same factorization with $P_S U P_S$. The closing factor stays $\Pi U^{p-k+1}$ since $\Pi\le P_S$ and all these projections commute with $U$. Use the same Schatten exponents now with $k-1$ interior powers. In particular one marked crossing costs one for **arbitrary** substitutions, also on the circle.

## 3. A Jacobian formula

Take a continuously differentiable real vector field $a$ with $\sup\|Da\|_{\rm op}<2b$. Use the two maps $z\mapsto z\mp a(z)/(2b)$, in that order. Both are global diffeomorphisms, since each inverse equation is a strict contraction in the unknown, and their derivatives are nonsingular. Expansion of the Gaussian factors and multiplication of the commuting Jacobian matrices give
$$
      \boxed{\displaystyle
       \log W= a(Z)\cdot(Y-X)-\frac{|a(Z)|^2}{2b}
          +\tfrac12\log\det\left(I-\frac{Da(Z)^2}{4b^2}\right).}        \tag{4}
$$
The square of the Jacobian matrix here is the ordinary matrix product. Each determinant before multiplication is positive by continuity from the identity. For $\|Da\|_{\rm op}\le2b r$ with $r<1$ the last term is bounded below by
$$
                      -\frac{\|Da\|_{\rm HS}^2}{8 b^2(1-r^2)} .
$$
Use the convergent trace-log series and the estimate $|\operatorname{tr}D^{2j}|\le\|D\|_{\rm HS}^2\|D\|_{\rm op}^{2j-2}$. For a skew derivative the last term in (4) is nonnegative.

If the real slots are partitioned in order and each $a_i$ depends measurably only on preceding midpoint slots, use the two triangular translations with Jacobian weight one, with no differentiability or size condition. Thus
$$
   \mathbb E\exp\left(
         \sum_{\ell,i}\left[a_{\ell i}(Z_{\ell,<i})\cdot
                 (Y_{\ell i}-X_{\ell i})-|a_{\ell i}|^2/(2b)\right]\right)
                                                          \le C_{\rm time}.
                                                                         \tag{5}
$$
This includes a common block of untested slots first, with completely arbitrary functions of those slots thereafter. The differences in this formula are four-dimensional link differences. The [angular version](WILSON_ORDERED_CURVATURE_TWISTS.md) treats the actual imaginary plaquette curvatures with ordered coefficients.
