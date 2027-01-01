# A flat-background determinant identity for the Wilson traces

27 December 2026 (New York) · Proof for review · [Traces to evaluate](WILSON_ONE_LOOP_BOX_TRACE.md) · [Convexity consequence](WILSON_SMOOTHED_WILSON_CONVEXITY.md)

## 1. Cancellation

For the real quadratic form $\mathcal Q_\infty$ of [the Fourier formula (1)](WILSON_ONE_LOOP_BOX_TRACE.md#1-uniform-estimate) on constant lists $v$ of four color vectors,
$$
                     \boxed{\mathcal Q_\infty(v)=0 .}                \tag{1}
$$
This is a statement about the explicit leading integrals in the smoothed curvature estimate. It does not set higher variations of the Wilson action to zero.

Simultaneous color conjugation preserves the expression. It suffices to test $v_i=c_i e$ for $c\in\mathbb R^4$ and a fixed unit color $e$. Indeed each direction-pair block of the real symmetric matrix of the form commutes with all rotations in three dimensions, hence is scalar, and the tests determine its scalar coefficient matrix. These backgrounds give commuting links $U_i=\exp(t c_i e)$ with every plaquette identity. Complexify color space and diagonalize the rotations $\operatorname{Ad}U_i$. There are three channels $\sigma=0,2,-2$ with factors $\exp(\mathrm i\sigma t c_i)$. Write
$$
       g_i=e^{\mathrm i p_i}-1,\quad
       k_i=e^{\mathrm i(p_i+\sigma t c_i)}-1,\qquad
                      w=g^*g,\quad w_t=k^*k .
$$
Fix $p\ne0$ on the momentum torus, and work in one such channel for $t$ sufficiently near zero depending on $p$. Use $L$ for the link log differential $\mathcal L$ there, a diagonal $4\times4$ matrix. It commutes with the channel decomposition by the integral formula for $\mathcal L$. The gauge symbol is
$$
                       \mathcal M=\frac{g^* L^{-1} k}{w}              \tag{2}
$$
on this channel by [the relative gauge formula](WILSON_RELATIVE_COULOMB_SLICE.md#3-gauge-jacobian), since the gauge velocity $D$ has symbol $-k$.

Let $E$ have orthonormal columns spanning $g^\perp$. It is independent of $t$, as the slice was defined in the ordinary log coordinates. In left velocities $z$, the linearized plaquette at this background is $k_i z_j-k_j z_i$ in the channel. To see this, move the four insertions to the initial vertex, using the identity face, obtaining $z_i+\operatorname{Ad}U_i S_i z_j-\operatorname{Ad}U_j S_j z_i-z_j$. Because each plaquette term has zero derivative at identity, its Hessian is the norm square of this linearization. Thus the Hessian in the fixed slice of link **log coordinates** is
$$
         K(t,p)= w_t E^* L^*\left(1-\frac{k k^*}{w_t}\right)L E .
$$
At $t=0$ it is $w$ times the identity in three dimensions.

## 2. Product of the three determinants

The squared volume of the three columns $LE$ projected off $k$ equals $|\det[LE,k/\sqrt{w_t}]|^2$ by appending the unit normal. Factor out $L$ and use that the normal to $E$ is $g/\sqrt w$. It follows that
$$
 \begin{aligned}
       \det K(t,p)
          &= w_t^3 |\det L|^2\,\frac{|g^*L^{-1}k|^2}{w\,w_t}\\
          &= w\,w_t^2 |\det L|^2 |\mathcal M|^2,\\
       \tfrac12\log\det K(t,p)-\log|\det L|-\log|\mathcal M|
          &=\tfrac12\log w+\log w_t .                               \tag{3}
 \end{aligned}
$$
All determinants are nonzero near $t=0$ for the fixed $p$. This calculation keeps both the log-chart Haar factor and the gauge determinant.

The second derivative at zero of the left side in (3), summed over the channels, is precisely the integrand of the trace formula for $\mathcal Q_\infty(v)$. Indeed the first and second derivatives of the slice Hessian are $E^*D_v E$ and $2 E^*K_v E$ in this channel. Since $E K(0,p)^{-1}E^*=C(p)$, the second derivative of the half log determinant is
$$
                \operatorname{tr}(C K_v)
                       -\tfrac12\operatorname{tr}(C D_v C D_v).
$$
For the other two factors the real part of the usual log determinant derivatives gives the remaining terms, as both operators start at identity.

## 3. Removing the puncture

Differentiate (3) for each $p\ne0$ first. The right side gives $(\sigma c\cdot\nabla_p)^2\log w(p)$. Near the origin $\nabla\log w=O(|p|^{-1})$ and its derivative is $O(|p|^{-2})$, so the second derivative is integrable. Integrate it outside a ball of radius $\rho$ in the momentum torus. The only boundary integral has magnitude at most $C |c|^2\rho^3/\rho$, which tends to zero. Thus the integrated second derivative vanishes in each channel. This proves (1) by the initial color reduction. There is no assumption of uniform analyticity in $t$ down to $p=0$ and no interchange of differentiation with a singular integral.

In combination with [the finite trace estimate (2)](WILSON_ONE_LOOP_BOX_TRACE.md#1-uniform-estimate), the result gives
$$
                  |\mathcal Q_{\kappa,m}(a)|\le C B^{-1/100} E(a).
$$
This error is for the finite four-cube in the indicated range of parameters.

