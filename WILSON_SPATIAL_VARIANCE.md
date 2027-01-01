# A mixed derivative estimate for spatial Wilson plaquettes

29 December 2026 · Analytic proof for review · [Finite infrared estimate](WILSON_SHORT_ROTATIONS.md) · [Rotation moments](WILSON_ROTATION_MOMENTS.md) · [Finite checks](scripts/wilson_short_rotation_checks.py)

Use the ordinary four-dimensional Wilson law with $SU(2)$ and $b\ge1$ on finite rectangular tori with all periods at least four. In the spatial placement of [the common strip inequality](WILSON_SHORT_ROTATIONS.md#2-a-common-strip-inequality), $G=W$, $A=K$, $\Theta=W^{1/2}(W^{1/2} K W^{1/2})^{n-1}W^{1/2}P$. For multiplication $F$ by one spatial plaquette half trace, we prove
$$
 0\le\mathcal M(F)=Z^{-1}\operatorname{Tr}
              \left((K F K^{-1} F K-F K F)\Theta\right)
                                  \le C b^{-2}.                    \tag{1}
$$
An absolute bound of order $1/b$ would lose a power in the variance of the scaled energy. We keep the leading mixed term until the four link factors have been contracted.

## 1. A differentiated one-link kernel

Write $k(u,v)=e^{b u\cdot v}$, $K_b$ for its operator, $y=u\cdot v$, $X_i$ for multiplication by quaternion coordinate $i$, $B=K_b^{-1}\partial_b K_b$ and $H=K_b B'$. On unit vectors,
$$
 (K_b X_i K_b^{-1}X_j K_b)(u,v)
   = v_i u_j k(u,v)
    +\frac{\delta_{ij}-y u_i v_j}{b} k(u,v)-u_i v_j H(u,v).       \tag{2}
$$
To verify, form the reproducing expression
$\mathcal K(u,v)=\langle k(u,\cdot),K_b^{-1}k(\cdot,v)\rangle$ for vectors in the closed ball, with the inverse interpreted by two inverse square roots. It agrees with $k(u,v)$ when **either** vector is on the sphere. Its mixed ambient derivative divided by $b^2$ is the left side at the boundary. Harmonic expansion justifies the derivatives: at radius $r$ the radial coefficient is $\lambda_l(br)$, whose value and first derivative for $r$ near one from below are bounded by $C_b(1+l)\lambda_l(b)$ by the positive integral and monotonicity. The inverse cancels only one of the two factorial decays. Fixed angular derivatives have at most polynomial cost in degree by the Laplacian eigenvalue and rotational symmetry.

The mixed derivative of $\mathcal K-k$ vanishes if either test vector is tangent, so is a multiple of $u_i v_j$. The two outward radial derivatives of $\mathcal K$, divided by $b^2$, give $B^2K_b$. Those of $k$ give $(y^2+y/b)k$. As $y^2 k=(B^2+B')K_b$, the remaining coefficient is $-H-y k/b$. Adding the unconstrained mixed derivative of $k$ proves (2).

## 2. A two-sided multiplier estimate

For all degrees,
$$
              |m_l'|\le C b^{-2}\big(1+l(l+2)/b\big).            \tag{3}
$$
In the notation of [the derivative calculation](WILSON_ROTATION_MOMENTS.md#1-the-operator), set $h=l+3/2$, $T=1-y$, $R=T/(2-T)$. The integration by parts identity there gives
$$
 b^2 m_l'=3/2-(h-1)\big(\mathbb E R+b\,\operatorname{Cov}(R,T)\big).
$$
The degree-zero eigenvalue has $m_0'=\operatorname{Var}T\in[0,3/(2b^2)]$. For $l\ge1$ put $L=\mathbb E(2-T)^{-1}$ and tilt the probability by $1/(L(2-T))$. The constant $L$ is at most its value at $b=0$, namely $(2h-1)/(2h-2)$ by beta integration. The tilted density has the same form but with exponent $h-2>0$ on $2-T$. The same integration and monotonicity argument gives
$$
        b\,\mathbb E_* T\le h,\qquad
        b^2\,\operatorname{Var}_* T\le h.
$$
Now $\mathbb E R=L\mathbb E_* T$ and
$$
 \operatorname{Cov}(R,T)
    =\mathbb E \frac{(T-T')^2}{(2-T)(2-T')}
    =2L^2\operatorname{Var}_* T
$$
with an independent copy $T'$. This proves (3).

Let $D=-\Delta_{S^3}$. For all real test vectors $\phi,\psi$ on a single link satisfying the finite form conditions, put
$\|\phi\|_*^2=\langle\phi,K_b(1+D/b)^2\phi\rangle$. Then
$$
 \begin{split}
   |\langle\phi,X_i H X_j\psi\rangle|
                              &\le C b^{-2}\|\phi\|_*\|\psi\|_*,\\
   |\langle\phi,X_i K_b X_j\psi\rangle|
                              &\le C \|\phi\|_*\|\psi\|_* .        \tag{4}
 \end{split}
$$
The same second bound holds with at most two coordinate factors on either side. Indeed a coordinate connects only degrees $l\pm1$ by harmonic decomposition. Adjacent eigenvalues satisfy
$$
 \lambda_{l+1}/\lambda_l\le1,\qquad
 \lambda_{l-1}/\lambda_l\le 1+2(l+1)/b\quad (l\ge1).
$$
For example $\lambda_l=2I_{l+1}(b)/b$ follows by the spherical integral, and $I_{j+1}/I_j$ is the mean of $y$ under the density proportional to $e^{by}(1-y^2)^{j-1/2}$. Use $I_{j-1}-I_{j+1}=2j I_j/b$ from its series. Thus each shift costs at most $C(1+l(l+2)/b)$ in squared form, including a bounded change in the polynomial weight. Use (3) for the remaining one power in the first line of (4), and apply Cauchy–Schwarz in degrees, with only boundedly many neighbors. This argument also puts multiplication by $F$ after $K$ in the form domain of $K^{-1}$. The operator products in (1) are well defined there.

## 3. Tracing terms that contain a remainder

Apply (2) on each of the four links after expanding both copies of $F$ in coordinates. A reversed factor of a loop is just quaternion conjugation, linear over the reals. The number of terms is bounded absolutely. On each active link the terms are coordinate multipliers on the two sides of $K_b$ or $H$, with at most two on each side for $K_b$. For any term with at least one $H$, (4) gives an absolute bound after the normalized trace by $C b^{-2}$ times
$$
           Z^{-1}\operatorname{Tr}\left(
                  K\prod_{e\in f}(1+D_e/b)^2\,\Theta\right).      \tag{5}
$$
Explicitly conjugate each one-link form by inverse square roots of $K_b(1+D/b)^2$ on the active links, and by $K_b^{-1/2}$ on the rest. The operator norms multiply, and the remaining positive trace is (5). The estimates hold by truncation of the forms and bounded extension.

Expression (5) is bounded absolutely. Place the gauge projection at another join and differentiate the four distinct crossing kernels. On one link
$$
        D k/k=3b y-b^2(1-y^2).
$$
Writing $A=3b y-b^2(1-y^2)$ gives $D^2 k/k=A^2+D A-2b(1-y^2)A'$, with $D A=3y A'-(1-y^2)A''$ in the scalar coordinate. Thus $|(1+D/b)^2 k/k|\le C(1+b(1-y))^2$ for $b\ge1$. The single-face exponential bound [(7) in the rotation estimate](WILSON_ANGULAR_DEFECTS.md#3-exponential-moments-for-the-change-of-weight) and Hölder suffice for all four factors.

## 4. The remaining first-order cancellation

The terms using only $v_i u_j k$ give exactly $F(v)F(u) K(u,v)$ and cancel the subtracted kernel in (1). In this section $u,v$ denote complete adjacent spatial slices, with the links aligned by temporal transport in the chosen strip. Terms with at least two explicit factors $1/b$ and no $H$ are pointwise bounded by $C b^{-2}K(u,v)$ and integrate against a positive kernel.

Fix one link $e$ with a single middle term of (2). The other three leading factors convert the two coefficient vectors at $e$ into unit staples $A(v),A(u)$ satisfying $A(v)\cdot v_e=F(v)$ and $A(u)\cdot u_e=F(u)$. The coefficient to integrate, before the factor $1/b$, is
$$
       A(v)\cdot A(u)
           -(u_e\cdot v_e)(A(v)\cdot u_e)(A(u)\cdot v_e).          \tag{6}
$$
The first term differs from one in mean absolute value by $O(1/b)$ since
$|A(v)-A(u)|^2\le3\sum_{g\in f,\ g\ne e}|v_g-u_g|^2$ by bi-invariance. For the second term all factors have modulus at most one. The deficit of the first factor has mean $O(1/b)$. For the other two use, for example,
$$
       1-A(v)\cdot u_e \le 2(1-F(v))+2(1-u_e\cdot v_e).
$$
These are again actual one-face prices with (7) of the rotation estimate. Hence (6) contributes $O(1/b^2)$ after restoring its factor. Together with the remainder estimate this proves (1).

The conclusion is specific to the needed covariance bound. It does not estimate the entire inverse transfer on unrestricted functions.

