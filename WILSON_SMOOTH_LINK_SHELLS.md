# Finite-range positive covariance increments for transverse lattice links

29 December 2026 · Derivation for review · [Overview](WILSON_COMPACT_GAUSSIAN_FLOW.md) · [Interpolation](WILSON_FUTURE_TEST_IDENTITY.md)

## 1. Filters

Work first on $\mathbb Z^4$, with vertex gradient $D$, curl $d$, scalar positive Laplacian $\Delta$, and symbols
$$
 D_\mu(p)=e^{i p_\mu}-1,\qquad \lambda=\sum_\mu |D_\mu|^2,\qquad
 P=I-DD^*/\lambda,\qquad C=P/\lambda,\qquad d^*d=\lambda P.
$$
Here $D$ is a column, $P$ acts on positive link directions, and all kernels act trivially on the three colors. Values of singular symbols at $p=0$ are immaterial to integration. We construct compact filters with a continuous time variable $t\ge0$, length $\rho_t=2^t$. A dot denotes differentiation in $t$ off integer times. Both one-sided bounds apply at those times.

For dyadic $n\ge2$ set
$$
 \cos\vartheta=1-\lambda/8,\qquad
 D_n^{\rm av}=\left(\frac{\sin(n\vartheta/2)}
                            {n\sin(\vartheta/2)}\right)^{24},
             \qquad L_n=2D_n^{\rm av}-(D_n^{\rm av})^2 .
$$
At zero use the continuous value. The squared normalized ratio equals $n^{-2}|\sum_{k=0}^{n-1} e^{i k\vartheta}|^2$, a polynomial of degree $n-1$ in $\cos\vartheta$ between zero and one. Thus $L_n$ is a polynomial in $\lambda$ of degree at most $24(n-1)$ between zero and one, with $1-L_n$ divisible by $\lambda^2$. Write $M_0=1$, $M_{j+1}=M_j L_{2^{j+1}}$ and interpolate $M_t$ linearly between consecutive integers. Define
$$
      C_t=(1-M_t)C,\qquad A_t=C-C_t=M_t C,\qquad
                     J_t=(1-M_t)D^*/\lambda .                       \tag{1}
$$
The matrices $C_t$ and $\dot C_t$ are positive semidefinite and annihilate gradients. The filters $M_t,C_t,\dot C_t,J_t$ have range at most $c_0\rho_t$ for a fixed $c_0$. Indeed $C_t=(1-M_t)d^*d/\lambda^2$ and the polynomial degrees add in a geometric series. In particular no noncompact transverse projection is needed in an insertion. $J_t d^*=0$ as well.

## 2. Bounds

For periodic integration use normalized Lebesgue measure on $[-\pi,\pi]^4$. We have
$$
   M_t(p)\le C_0(1+\rho_t|p|)^{-24},\qquad
   -\dot M_t\le C_0\min\{(\rho_t|p|)^4,(1+\rho_t|p|)^{-24}\}.
$$
For the first estimate use the last completed factor, or a constant on $0\le t\le1$, and $\sin^2(\vartheta/2)=\lambda/16$. For the second use $1-L_n=(1-D_n^{\rm av})^2$ and $1-D_n^{\rm av}\le C n^2\vartheta^2$ by the finite sum above. Consequently, for any $0\le j\le8$ and any $j$ coordinate differences,
$$
 \begin{aligned}
   |\partial^j M_t(x)|&\le C_j \rho_t^{-4-j},\\
   |\partial^j \dot C_t(x)|&\le C_j \rho_t^{-2-j},\\
   |\partial^j \dot J_t(x)|&\le C_j \rho_t^{-3-j}.
 \end{aligned}                                                       \tag{2}
$$
These follow by integration of absolute symbols with the factor $C|p|^j$. Thus the corresponding absolute row sums are bounded by these expressions times $C\rho_t^4$. Integrating in time starting at zero, using finite range, gives the kernel bounds $C_j(1+|x|)^{-2-j}$ and $C_j(1+|x|)^{-3-j}$ for $C_t$ and $J_t$ respectively. Their differences from the infinite kernels $C,J=D^*/\lambda$ are at most $C_j\rho_t^{-2-j}$ and $C_j\rho_t^{-3-j}$ by integration from $t$ to infinity.

There is a useful open version. On a large open box let $J_{\rm op}=(D^*D)^\dagger D^*$ and use the same polynomials in $D^*D$ for $M_t,J_t$ on vertices and vertex sources. Then
$$
                 J_{\rm op}-J_t=M_t J_{\rm op}.                    \tag{3}
$$
This follows on nonzero eigenvalues, while $D^*$ has mean-zero range. At a row $y$ farther than $(c_0+2)\rho_t$ from the walls, the left truncated kernel agrees with the infinite one. The error at any input $e$ is at most $C\rho_t^{-3}$ and its first vertex difference at most $C\rho_t^{-4}$. Apply (2) to the right side using the [open $J$ bound](WILSON_COULOMB_PATCH_MOMENTS.md#2-open-grid-operators) and $\sum_{|z-y|\le C\rho_t}(1+|z-e|)^{-3}\le C'\rho_t$.

## 3. An auxiliary Gaussian family

For any finite set of times there are centered jointly Gaussian link fields $\eta_t$, independent of the Wilson configuration, with
$$
 \mathbb E[\eta_s\eta_t^*]=C_s M_t\quad(s\le t).
                                                                    \tag{4}
$$
Different colors are independent. To see positivity, at each momentum take the scalar covariance of a standard Brownian bridge at the increasing times $1-M_s,1-M_t$. It equals $(1-M_s)M_t$ for $s\le t$. Equivalently use the Gram matrix of indicators of initial intervals minus their lengths on $[0,1]$. Tensor with $C$ and integrate against the Fourier polynomials of finitely supported tests. The matrices are real in position space. We only need finite joint laws. For example their moments can be taken by pairings at coincident times without differentiating any sample path.

In an open chart where all stencils have room put
$$
                        Y_t=M_t a+\eta_t.                           \tag{5}
$$
In particular $Y_0=a$. If the scaled link logs $a$ have the [signed row estimate (1)](WILSON_SUPERLINEAR_LOG_ROWS.md#1-link-tests) through the relevant radii, then at any individual site, for fixed $p$ and $0\le j\le2$,
$$
         \|\partial^j Y_t\|_p\le C_{p,j}\rho_t^{-1-j}.               \tag{6}
$$
Use (2) and the signed row estimate on the first term. For the Gaussian term integrate $C_s M_s$ with $s=t$ against $C_j |p'|^{2j}$ in momentum $p'$ and use Gaussian moments. A Gaussian with covariance $\dot C_t$ obeys the same estimate by (2). These statements do not assume that the Wilson fields are Gaussian.

A translation and averaging identity we use later is
$$
                   \Pi(I-M_t)=d C_t d^*,\qquad
                      \Pi=d C d^* .
$$
In particular changing one face by the compact normalized $M_t$ row leaves its free covariance with any sufficiently distant face exactly unchanged.

