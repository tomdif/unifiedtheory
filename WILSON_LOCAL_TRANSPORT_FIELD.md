# An exponentially localized velocity for the convex chart

27 December 2026 · Proof for review · [Extension](WILSON_CONVEX_POSTERIOR.md) · [Compact response](WILSON_POSTERIOR_CONTINUITY.md)

## 1. Differential identity

Use the [uniformly convex extension](WILSON_CONVEX_POSTERIOR.md#2-construction) $\Phi$, a data-link derivative $h_v=\partial_v\Phi$, $\pi(dx)\propto e^{-b\Phi(x)}dx$, and
$$
               \mathcal L=b^{-1}\Delta-\nabla\Phi\cdot\nabla .
$$
There is a smooth field $B_v$ on Euclidean space with
$$
      b^{-1}\operatorname{div} B_v-B_v\cdot\nabla\Phi=h_v-\pi h_v .
                                                                        \tag{1}
$$
For $|x_i|\le 4$ in every real component the following hold, with $P$ a polynomial in $N$ for each fixed order, independent of the periods, $D,F$ and $b\ge P$,
$$
 \begin{aligned}
   |\partial_{j_1}\cdots\partial_{j_k} B_{vi}(x)|
      &\le P e^{-\operatorname{diam}(v,i,j_1,\ldots,j_k)/P}
                                      &&(k\ge0),\\
   |B_{vi}(0)|&\le (P/b)e^{-d(i,v)/P}.                               \tag{2}
 \end{aligned}
$$
A fixed bound other than four is allowed, changing the constants. The sign in (1) is that of the continuity equation for $e^{-b\Phi}/\int e^{-b\Phi}$ when adding the velocity $B_v$. In particular the unnormalized local derivative of the potential has its **full mean** subtracted.

We give the proof for this family, using the gradient of the scalar Poisson equation. For background on the corresponding covariance representation see [Johnsen, §1](https://arxiv.org/abs/1703.10011), and for spatial weighting see [Menz, §3](https://arxiv.org/abs/1402.5160). The needed bounds here are pointwise in the argument and include derivatives of the velocity itself.

## 2. Flow estimates

Let $X_t$ solve $dX_t=-\nabla\Phi(X_t)\,dt+\sqrt{2/b}\,dW_t$ from $x$, and write $P_t h(x)=\mathbb E_x h(X_t)$. Only finite-dimensional diffusions with additive noise occur. Existence, uniqueness and differentiation with respect to $x$ follow also by subtracting the Brownian path and solving the ordinary integral equation, since the drift is globally Lipschitz with bounded derivatives of each positive order. At fixed finite dimension the Gaussian confinement from (2) of the extension proof makes $\pi$ invariant. Indeed $\int\mathcal L g\,d\pi=0$ by integration by parts, applied also to $g=P_t h$ to give invariance. For smooth functions of polynomial growth with polynomially bounded derivatives the backward equation $\partial_tP_t h=\mathcal L P_t h$ follows from Itô's formula and the semigroup property. All these finite-time calculations are justified by the linear growth of the drift, finite Brownian moments and bounds for flow derivatives on compact time intervals.

For either the flow derivative or a difference of two flows with the same noise, the propagator satisfies
$$
       \partial_t J(t,u)=-A(t)J(t,u),\qquad J(u,u)=I.
$$
Here $A$ is a Hessian or an average of Hessians along a segment. It is symmetric, of fixed range, with spectrum in $[1/P,P]$ and absolute row and column sums at most $P$. Conjugate by diagonal weights $e^{\lambda d(i,z)}$. The generator changes in operator norm by at most $P(e^{\lambda R}-1)$ by the two absolute sums. Choose $\lambda>0$ inverse polynomial to make the change at most half the lower spectral bound. The differential inequality for the squared Euclidean norm gives, by taking $z$ the starting index,
$$
            |J_{ij}(t,u)|\le e^{-(t-u)/P-d(i,j)/P}.                 \tag{3}
$$
This holds pathwise for the time-dependent coefficients.

Higher derivatives of $X_t$ satisfy, for each $k\ge1$,
$$
 |\partial_{j_1}\cdots\partial_{j_k} X_{t,i}|
       \le P e^{-t/P-\operatorname{diam}(i,j_1,\ldots,j_k)/P}.        \tag{4}
$$
For $k=1$ use (3). In the differentiated equation at order $k>1$ the term linear in the highest derivative has propagator (3). Each other term uses a derivative of the drift of order at least two, supported on a fixed stencil, with a product of lower flow derivatives on a partition of the input labels. Integrate with the propagator from $u$ to $t$. Its distance and the diameters in the product, plus a fixed multiple of the stencil radius, sum to at least the diameter of all labels and $i$. Keep half the common exponential rate and sum the remainder over the stencil centers and their coordinate choices, at polynomial cost by shell counting. The time integral of $e^{-(t-u)/P-u/P}$ is bounded by $2P e^{-t/(2P)}$. This gives (4) by induction after enlarging polynomials.

We also need $\sup_{t,i}\mathbb E_x |X_{t,i}|^2\le P$ for $|x_j|\le4$. Use weights $w_j=e^{-\lambda d(i,j)}$, with the same small $\lambda$ as above, and $\mathcal E(X)=\sum_j w_j X_j^2$. Write $\nabla\Phi(X)=\nabla\Phi(0)+A X$ with a segment Hessian. The quadratic part of the Itô drift of $\mathcal E$ is at most $-\mathcal E/P$ by the conjugation bound with $\sqrt{w_j}$. The linear term costs at most half that dissipation plus $P\sum_j w_j/b^2$ by the gradient bound at zero. The noise adds $2\sum_j w_j/b$. The sum of weights is polynomial. Integrate the scalar inequality for the expected energy. For a zero start this even gives the bound $P/b$.

## 3. Integration and evaluation at the center

Define
$$
         \psi_v(x)=-\int_0^\infty(P_t h_v(x)-\pi h_v)\,dt,\qquad
         B_v=\nabla\psi_v .
$$
The scalar integral converges at each finite volume by synchronously coupling to a stationary sample. The distance contracts exponentially by convexity and the gradient of $h_v$ grows at most linearly. For every positive order $k$, the chain rule, (4), the coordinate moment bound and the derivative bounds of [the extension](WILSON_CONVEX_POSTERIOR.md#2-construction) give
$$
  |\partial_{i_1}\cdots\partial_{i_k} P_t h_v(x)|
       \le P e^{-t/P-\operatorname{diam}(v,i_1,\ldots,i_k)/P}.
$$
Indeed all terms have at least one flow derivative. The derivatives of $h_v$ of order at least two have fixed range in their slots and exponential decay in the distance from that stencil to $v$. Its first derivatives have the same spatial estimate in expectation by (3) of the extension proof. Flow derivatives have pathwise bounds, so no independence is used. Sum the stencil centers as in the proof of (4). The estimates hold on any fixed bounded coordinate box. They justify differentiation of the integral and prove the first line of (2), with bounds on higher orders if needed. Integrating the backward equation proves $\mathcal L\psi_v=h_v-\pi h_v$, giving (1).

Differentiate that equation once and evaluate at zero. In matrix notation
$$
     \nabla^2\Phi(0) B_v(0)=
          b^{-1}\Delta B_v(0)-(\nabla B_v)(0)\nabla\Phi(0)-\nabla h_v(0).
$$
In the first term the repeated coordinate in the Laplacian is summed using the first line of (2) at order two. In the second use it at order one and $\|\nabla\Phi(0)\|_\infty\le P/b$. The last term satisfies (3) of the extension proof. Thus each component has bound $(P/b)e^{-d(i,v)/P}$. The inverse of the Hessian at zero has the exponential row estimate by the same conjugation or the geometric inverse series. This gives the second line of (2).

In particular
$$
 |B_{vi}(x)|\le P e^{-d(i,v)/P}
       \left(b^{-1}+\sum_j e^{-d(i,j)/P}|x_j|\right)                \tag{5}
$$
on the box by integration of the first derivative. The moving choice of origin is important for the $b^{-1}$ term. An arbitrary lift would leave the derivative of its classical force at zero in the differentiated equation.
