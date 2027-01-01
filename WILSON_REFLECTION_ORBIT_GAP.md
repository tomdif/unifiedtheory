# A Wilson gap using only the invariant part of the modulus

28 December 2026 · Finite-cutoff proof for review · [Original scalar version](WILSON_ODD_CHANNEL_GAP.md) · [Finite wall law](WILSON_WALL_CONDITIONING.md) · [Linear rank cost](WILSON_SKEW_CHANNEL_POWER.md)

## 1. Average the square before taking the phase

Take a spatial Wilson rectangle with axes $u,v,y$, with $u,v$ equally long and $y$ even in lattice ticks. Use the normalized transfer $T$ and stationary cut law $\pi=\Psi^2\,dU$, where $\Psi$ is the positive unit Perron vector. Denote by $\Delta_I$ the gap of $1-T$ in the neutral, zero-momentum space invariant under all site reflections and exchange of the short axes, removing the vacuum once. Let $\Delta_-$ be the gap in the neutral space odd under $R_y$ at longitudinal momentum zero and arbitrary transverse momenta. As usual a missing excited sector gives gap one.

For any normalized eigenvector $\Psi f$ in this latter sector with eigenvalue $\lambda>0$, choose definite transverse momentum. For the group $D_4$ of the transverse square put
$$
        F(X)=8^{-1/2}(f(g^{-1}X))_{g\in D_4},\quad
        r(X)=\|F(X)\|,\qquad U(X)=F(X)/r(X)
$$
with zero convention. Each component has the same eigenvalue and the vector is odd under $R_y$. Its norm $r$ is invariant under the full group in $\Delta_I$. Indeed translations are diagonal phases on the components since each has a definite momentum. The short-axis symmetries permute the components and $R_y$ changes all signs. Neutrality and gauge invariance are preserved. The stationary Dirichlet form obeys
$$
   \mathcal E(r)\le\mathcal E(F)=1-\lambda,\qquad
         1-(\mathbb E_\pi r)^2\le(1-\lambda)/\Delta_I .
$$
The inequality uses the reverse triangle inequality on each pair of cuts. Thus in the vector extension of the Perron transfer, orthogonal projection onto the unit vector $\Psi F$ gives
$$
  1-\langle\Psi U,T^l\Psi U\rangle
          \le 1-\lambda^l(\mathbb E_\pi r)^2
          \le(l+\Delta_I^{-1})(1-\lambda).                         \tag{1}
$$
The rest of the spectral sum is nonnegative. Even for degenerate levels this uses only one vector in the extension. This step avoids any need for $|f|$ itself to be invariant under the short-axis group.

## 2. Positive-separation bounds

Fix $l>0$ in ticks. With the [actual wall law](WILSON_WALL_CONDITIONING.md) at padding $h$, use the conditional channel $K_W$ for one arm, its singular values $\sigma_i(W)$, and conditional information $I_W$ in nats. Put
$$
 \begin{split}
  L(W)=\max\Big\{&\Omega_W,\ c_0 e^{-I_W},\
              \sup_{m\ge1}\frac{1}{8m^2}\sum_{i=1}^m(1-\sigma_i(W)^2)
                  \Big\},\\
  c_0&=(2/e)(1-1/\sqrt2),\qquad
  L_l=\limsup_{h\to\infty}\mathbb E_h L(W).
 \end{split}
$$
The last term dominates $(1-\rho^2)/(32d_\rho(W))$ at every $0<\rho<1$. Here $\Omega_W$ is the [two-assignment overlap](WILSON_HALF_RANK_INFORMATION.md). This scalar is measurable by the compact positive density construction.

On fixing $W$, the two endpoint vectors are bounded by one and skew under arm interchange. Apply [the channel estimates](WILSON_SKEW_CHANNEL_POWER.md) to the conditional pairing. The overlap bound follows by subtracting the law with the two final arms exchanged, using skew symmetry and the bound one on the absolute pairing. Thus every term applies to the **same** loss at each record. Only the two-cut expectation needs passage to stationarity. Equation (1) yields
$$
               \boxed{\displaystyle
                    \Delta_-\ge\frac{L_l}{l+\Delta_I^{-1}}.}        \tag{2}
$$
This includes nullspace states since the right side is at most one.

For $n$ ticks per scaled unit and $l/n\to\tau>0$, if the lower scaled logarithmic gap $G_I$ is at least $g>0$, then
$$
        G_-\ge\frac{\liminf_{\rm mesh}L_l}{\tau+1/g}.                \tag{3}
$$
The rescaling is the same as in [the scalar case](WILSON_ODD_CHANNEL_GAP.md#2-a-scale-independent-normalization). In particular this odd estimate does not require a bound on any zero-momentum state outside the invariant sector. To control the **whole** zero-momentum space for the fourfold comparison still requires accounting for states even under $R_y$.

The averaging in §1 requires every component to be skew for the same exchange of arms. It cannot be used unmodified for a vector with one component odd in $u$ and the other odd in $v$, if only one of the two corresponding records is conditioned on.
