# A finite-volume infrared estimate for the four-dimensional Wilson plaquette energy

29 December 2026 · Proof for review · [Spatial case](WILSON_SPATIAL_VARIANCE.md) · [Cut rotations](WILSON_ANGULAR_DEFECTS.md) · [Transfer derivative](WILSON_ROTATION_MOMENTS.md) · [Tests](scripts/wilson_short_rotation_checks.py) · [Lean](UnifiedTheory/Audit/WilsonShortRotation.lean)

## 1. Results and limitation

Consider $SU(2)$ on a rectangular four-torus of volume $V$ in lattice sites, all sides $n_j\ge4$. Use density proportional to $\exp(b\sum y_f)$ with half traces $y_f=\tfrac12\operatorname{Tr}U_f$, $b\ge1$. For a positive orientation $\alpha$ and torus character $p$ let
$$
 S_\alpha(p)=V^{-1}\mathbb E\left|\sum_x e^{ip\cdot x}
                 (y_\alpha(x)-\mathbb E y_\alpha(x))\right|^2,
 \qquad N_j=V/n_j.
$$
For any fixed $0<a<4/7$, and any $p_j\ne0$ modulo $2\pi$, the estimates are
$$
 \boxed{\displaystyle
 \sin^2(p_j/2)S_\alpha(p)\ \le\
 \begin{cases}
     C/b^2,&j\notin\alpha,\\
     C_a\big(b^{-2}+N_j b^2 e^{-2ab}\big),&j\in\alpha .
 \end{cases}}                                                     \tag{1}
$$
In the second line, if $\log N_j\le c b$ with a fixed $c<8/7$, choose $c/2<a<4/7$ so the right side is $O_c(b^{-2})$. In particular on cubes with $\log n\le c'b$, $c'<8/21$, the scaled covariance is bounded by $C_{c'}/\max_j\sin^2(p_j/2)$ at **all nonzero momenta**.

The in-plane result is a restricted volume estimate. For orientation along a growing side we pay for the product of the other three periods. The reference scaling $\log n\sim (3\pi^2/11)b$ is far outside the cubic range. Neither (1) nor [the infinite-volume result](WILSON_BULK_COVARIANCE.md) bounds the zero-momentum susceptibility in general. A $1/|p|^2$ upper bound allows gapless spectral weight.

The strip argument and sparse positive majorant in §§2–3 are adapted from [Reperta Laboratory and Jehu Lara, §§2–4](https://hexagonmath.org/pdf/2612.10218v1), which treats $U(1)$ and $SU(2)$ in three dimensions. In four dimensions a spatial link meets four spatial faces and their direct one-link estimate is not available. We separate a small angular displacement in the derivative operator and use a charge bound at a single cut. The complementary case uses a cancellation in a mixed derivative of the transfer kernel. These are estimates for the energy itself.

## 2. A common strip inequality

Choose $j$ as time, $n=n_j$, and use $K,W,P$ of [the cut calculation](WILSON_ANGULAR_DEFECTS.md). The two placements of the clock below have transfer
$$
        R=G^{1/2} A G^{1/2},\qquad Z=\operatorname{Tr}_P R^n
$$
on the gauge-invariant space, with $(G,A)=(K,W)$ or $(W,K)$. They have the same nonzero spectrum there. For a real self-adjoint insertion $X$ commuting with $G$ and $P$, take
$$
 d_s(X)=Z^{-1}\operatorname{Tr}_P(X R^s X R^{n-s}),
                   \qquad s=0,\ldots,n .
$$
In an eigenbasis the weights are $|X_{il}|^2\lambda_l^s\lambda_i^{n-s}$. Hence $d_s=d_{n-s}\ge0$, the sequence is convex up to the join at zero, and
$$
 0\le \sin^2(\theta/2)\sum_{s=0}^{n-1}e^{is\theta}d_s(X)
                    \le D(X):=d_0(X)-d_1(X)                     \tag{2}
$$
at an $n$th-root angle. Indeed $2d_s-d_{s-1}-d_{s+1}$ is nonpositive away from zero and sums to zero, so its Fourier sum lies between zero and $4D(X)$. In particular $D$ is a positive quadratic form, $\sqrt D$ is subadditive and $D$ ignores scalar multiples of the identity. Bounded insertions suffice in the spatial case. In the other placement the insertions have polynomial harmonic growth with $K^{1/2}$ on the outside of each adjacent transfer, so the expansions and endpoint sums converge.

Let $\Theta=G^{1/2}R^{n-1}G^{1/2}P$ on the full space. If $\Theta/Z=\sum_i|\psi_i\rangle\langle\psi_i|$, with real vectors, then
$$
 \begin{split}
 2D(X)&=Z^{-1}\operatorname{Tr}([X,[X,A]]\Theta)\\
 &\le\mathcal M(X)
   :=\sum_i\big(\|A^{-1/2} X A\psi_i\|^2-
                              \|A^{1/2} X\psi_i\|^2\big).          \tag{3}
 \end{split}
$$
For the equality expand the commutators and use cyclicity. For the inequality subtract the squared norm of the difference of the two vectors on the right to recover the first line. The inverse is on its form domain. For $A=K$ finite-band multiplication and the ratio estimates in [the spatial calculation](WILSON_SPATIAL_VARIANCE.md) justify it.

For $X=\sum h_e X_e$ the real symmetric matrix polarizing $\mathcal M$ is positive semidefinite by (3). When $A=A_1 A_2$ with commuting factors such that $X_e$ commutes with $A_1$, $X_g$ with $A_2$, and $X_e$ with $X_g$, the mixed entry vanishes. Indeed $A X_e A^{-1} X_g A=X_g A X_e$ by cancellation. In the applications all cancellations can be checked on the cut functions or on finite harmonics before closing the forms. Consequently if at most $k$ entries per row including the diagonal can be nonzero, then
$$
           2D(X)\le k\,\sup_e\mathcal M(X_e)\sum h_e^2.           \tag{4}
$$
Use positivity on pairs and $2|h_e h_g|\le h_e^2+h_g^2$.

## 3. Time in the plaquette

Let $U_t=\sum_e h_e y_{t,e}$ sum temporal plaquettes above the spatial links of one fixed direction, with real coefficients and $H=\sum_e h_e^2$. Use $G=K$, $A=W$, and $X=\sum_e h_e B_e$ with the single-link logarithmic derivative $B_e=K_b^{-1}\partial_b K_b$ at $e$. Insert separate temporal coupling sources at the indicated links. They preserve gauge covariance. Cyclicity and commutation with $K$ give
$$
 \mathbb E[U_0 U_s]=d_s(X)\quad(1\le s<n),\qquad
 \mathbb E U_0^2=d_0(X)+Z^{-1}\operatorname{Tr}_P
                   \big((\sum_e h_e^2 B'_e)R^n\big).
$$
The contact correction is at most $3H/(2b^2)$ by [the one-link estimate (2)](WILSON_ROTATION_MOMENTS.md#1-the-operator). The mean disappears at nonzero clock frequency.

Write $B_e=m_0 I+C_e+E_e$ as in [the angular decomposition](WILSON_ROTATION_MOMENTS.md). For $X_e=C_e$ the diagonal in (4) is at most $C_a/b^2$ by the weighted estimate there, on discarding its subtracted norm. If no spatial face contains two marked links, the spatial multiplication $W$ admits the required split by assigning all faces involving the first link to one factor and all others to the other. For parallel links each has at most four partners and itself. Thus
$$
     D\Big(\sum_e h_e C_e\Big)\le C_a H/b^2 .
$$
For the remainder use
$$
 D\Big(\sum_e h_e E_e\Big)
       \le d_0\Big(\sum_e h_e E_e\Big)
       \le \Big\|\sum_e h_e E_e\Big\|^2
       \le C_a H N_j b^2 e^{-2ab}.
$$
Subadditivity of $\sqrt D$ and (2) give the second line of (1).

## 4. Time outside the plaquette

Use $G=W$, $A=K$ and take $X$ to be multiplication by the sum of the corresponding spatial plaquette half traces on the cut. Then $d_s$ is exactly the uncentered correlation, including contact. A product of the independent link operators in $K$ splits as required in (3) when two plaquettes have no common link. In a fixed orientation each face meets at most four others along links. [The mixed derivative estimate](WILSON_SPATIAL_VARIANCE.md) gives $\mathcal M(y_f)\le C/b^2$ for a single spatial face. Equations (2) and (4) give the first line of (1).

For either case take as spatial coefficients the real and imaginary parts of $N_j^{-1/2} e^{ip_\perp\cdot x}$. The sums of their squared norms add to one. After summing with the time frequency the matrix in the spatial labels is real symmetric by time reflection and translation. Thus the two real answers add to the desired $S_\alpha(p)$ with the stated normalization.

## 5. Checks and open part

[Finite checks](scripts/wilson_short_rotation_checks.py) · [Record](data/wilson_short_rotation_checks.json) · [Scalar identities](UnifiedTheory/Audit/WilsonShortRotation.lean). These do not formalize the transfer or limiting arguments.

In the in-plane case the loss is confined to the quadratic form $D$ of the long displacements. For example a bound $D(\sum h_e E_e)\le C H/b^2$ uniform in the other periods at any fixed $a<4/7$ would remove the volume restriction in (1). The present argument has no such bound.

