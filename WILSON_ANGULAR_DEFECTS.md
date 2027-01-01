# Rotating a spatial link at one cut

29 December 2026 · Analytic proof for review · [Angular decomposition](WILSON_ROTATION_MOMENTS.md) · [Finite infrared estimate](WILSON_SHORT_ROTATIONS.md) · [Checks](scripts/wilson_short_rotation_checks.py)

## 1. A change of the spatial weight

Use a four-dimensional rectangular periodic Wilson lattice, all sides at least four, with group $SU(2)$, half trace $y_f$, and coefficient $b\ge1$ in the exponent $b\sum_f y_f$. Identify the group with unit quaternions. Choose time of period $n$. On the full spatial Hilbert space write
$$
 W(X)=\exp(b\sum_{f\ \mathrm{spatial}} y_f),\quad
 K=\bigotimes_e K_b,\qquad K_b(x,v)=e^{b x\cdot v},\quad
 R=K^{1/2} W K^{1/2}.
$$
$P$ averages all vertex gauges and commutes with both $K$ and $W$. The ordinary partition is $Z=\operatorname{Tr}(P R^n)$, by integrating the temporal links. All traces here are on the full space with projections shown.

Let $T_h X$ replace just one positive spatial link $x=X_e$ by $h x$ for $h\in SU(2)$ and put $d=|1-h|$. Then
$$
 \boxed{\displaystyle
     \mathbb E\frac{W(T_h X)}{W(X)}
                \le C(1+bd^2)^{3/(2n)} .}                          \tag{1}
$$
Here $X$ is the actual configuration on a single cut. The constant is absolute. The gauge projection at the cut is important. An unprojected orthogonal change of coordinates need not preserve the physical subspace.

## 2. Charge at one vertex

Let $U$ act by pullback under $T_h^{-1}$, so $U^* W U$ multiplies by $W(T_h X)$. The rotation commutes with $K$. The ratio in (1) has expectation
$$
             Z^{-1}\operatorname{Tr}(U^* R U R^{n-1}P).           \tag{2}
$$
In fact insertion of the modified spatial weight simply replaces one factor of $R$, the other factors being gauge invariant.

Let $Q_j$ project onto spin $j/2$ under gauges at the **initial** vertex of $e$ and onto invariants at all other vertices, $j=0,1,\ldots$. They commute with $R$. The image of $UP$ lies in their direct sum, since left rotation on $e$ commutes with gauges at all other vertices. With $d_j=j+1$,
$$
                 \operatorname{Tr}(Q_j R^n)\le d_j^2 Z.           \tag{3}
$$
Indeed insert the central character projection $d_j\overline{\chi_j(g)}$ against normalized gauge Haar at that vertex. The trace of a gauge transformation times $R^n$ is nonnegative. By cyclicity and commutation with $K$ it is the integral of a product of positive $W$ and $K$ kernels with a gauge-transformed closing argument. Use $|\chi_j|\le d_j$.

Define
$$
        p_j=Z^{-1}\operatorname{Tr}(R^n P U^* Q_j U P).
$$
These form a probability vector. In simultaneous spectral bases of $R$ and the indicated projections, the $j$th term of (2) sums $\lambda\,\mu^{n-1}|U_{ik}|^2/Z$ over output eigenvalues $\lambda$ in $Q_j$ and input eigenvalues $\mu$ in $P$. Hölder with the squared entries as weights, their row sums at most one, and (3) bound this term by
$$
                         d_j^{2/n}p_j^{1-1/n}.                     \tag{4}
$$

Write $D_e=-\Delta_{S^3,e}$, with eigenvalues $l(l+2)$, so that the three unit imaginary axes are orthonormal. Differentiating the vertex gauge action on $U\psi$ for invariant $\psi$ leaves only the change of the generator on $e$ from conjugating by $h$. The norm of $\operatorname{Ad}_h-I$ is at most $2d$. Summing the three squared derivatives bounds the vertex Casimir form by $4d^2\langle\psi,D_e\psi\rangle$. Thus
$$
 \begin{split}
 \sum_j j(j+2)p_j
 &\le 4d^2 Z^{-1}\operatorname{Tr}(D_e R^n P)\\
 &=4d^2\,\mathbb E[3b y_f-b^2(1-y_f^2)]\le12bd^2 .               \tag{5}
 \end{split}
$$
The face here is temporal at $e$. Moving the Casimir through $K^{1/2}$ onto a full $K$ and differentiating its kernel gives the equality on the second line. All differentiated traces are finite since the positive eigenvalues of $K_b$ decay factorially in degree. For instance the power series in $x\cdot v$ has no contribution below degree $l$ on the degree-$l$ harmonics.

Set $M=(1+bd^2)^{1/2}$ and $w_j=1+j(j+2)/M^2$. Summing (4) and applying Hölder gives
$$
 (\sum p_j w_j)^{1-1/n}
       \left(\sum_{j\ge0} d_j^2 w_j^{-(n-1)}\right)^{1/n}
        \le C M^{3/n}.
$$
The first sum is at most 13. In the second use $n\ge4$ and split at $j=M$, bounding the tail by $C M^6\sum_{j>M}j^{-4}$. This proves (1).

## 3. Exponential moments for the change of weight

For $a=1,2$, put $k_a=\sqrt{1+a(a+1)d^2}$. Then
$$
 \mathbb E\left[\left(\frac{W(X)}{W(T_h X)}\right)^a\right]
       \le C(1+bd^2)^{3/(2n)} e^{4b(k_a-1)} .                    \tag{6}
$$
In the numerator of the reweighted integral the four plaquettes incident to $e$ use the quaternion $(1+a-a h)x$ in the linear form for their half trace. It has length $k_a$. Divide by that length and pay at most $b(k_a-1)$ per plaquette. The resulting rotation has chord at most $2a d$ by the triangle inequality. Apply (1).

We will also use, for any single face $f$,
$$
                    \mathbb E e^{b(1-y_f)/2}\le C.               \tag{7}
$$
Read one of its two directions as time. In the single modified strip replace $K_b$ on its link by $e^{b/2}K_{b/2}$. Each degree-$l$ eigenvalue $\lambda_l(t)$ of $K_t$ is proportional to
$$
           t^l \int_{-1}^1 e^{ty}(1-y^2)^{l+1/2}\,dy .
$$
This follows by Rodrigues' formula and integration by parts, or by the radial equation below. To see that $\lambda_l(t)/\lambda_0(t)$ is increasing for $l\ge1$, subtract the radial equations
$\lambda_l''+3\lambda_l'/t=(1+l(l+2)/t^2)\lambda_l$ and its degree-zero counterpart after cross multiplication. The derivative of $t^3(\lambda_l'\lambda_0-\lambda_l\lambda_0')$ is $l(l+2)t\lambda_l\lambda_0>0$, and the expression vanishes at zero. The equations follow by applying the Euclidean Laplacian to $e^{x\cdot v}$ and separating angular harmonics. Finally $\lambda_0(t)\asymp e^t(1+t)^{-3/2}$ by direct integration. Thus the modified operator is at most $C K_b$ in quadratic forms. The other strips contract it against a positive operator after sandwiching by $\sqrt W$ and restricting to invariants, proving (7).

## 4. Two norms for a displaced link

Write $\Theta=P K W(KW)^{n-2}K$. This is positive with smooth kernel, since it equals $P K^{1/2} R^{n-1}K^{1/2}P$. Decompose $\Theta/Z=\sum_i|\psi_i\rangle\langle\psi_i|$ with real vectors, the eigenvalues absorbed into them. Thus $\sum_i W\psi_i^2$ is the one-cut probability density. Use the norm
$$
                   \|F\|_-^2=\sum_i\int W^{-1}|F_i|^2.
$$
Let $\mathcal R_r$ be the average of pullbacks by $T_h$ over the conjugacy sphere of chord $r$ about identity. For $0\le r\le2$ put $k(r)=\sqrt{1+2r^2}$. We claim
$$
 \begin{split}
 \|(I-\mathcal R_r)(W\psi)\|_-&
   \le 1+C(1+br^2)^{3/(4n)}e^{2b(k(r)-1)},\\
 \|(I-\mathcal R_r)(W\psi)\|_-&
   \le C b r^2(1+br^2)^{3/(8n)} e^{3br^2}
                      \qquad (0\le r\le1/8).                      \tag{8}
 \end{split}
$$
For the first bound change variables after a fixed rotation. The squared norm of the translated vector is the expectation in (6) with $a=1$ and the inverse rotation.

For the second bound first differentiate twice in a fixed unit left axis $J$ on link $e$. Write $X^t=T_{\exp(tJ)}X$. For $0\le t\le 2\arcsin(r/2)$,
$$
       \left\|\frac{d^2}{dt^2}\big[(W\psi)(X^t)\big]\right\|_-^2
                  \le C b^2(1+br^2)^{3/(4n)} e^{6br^2}.           \tag{9}
$$
Here are details including the mixed derivative in this norm. Change variables to the point of differentiation. The vector sum of squared second derivatives is given by differentiating the kernel of $W\Theta W/Z$ twice in **each** of its two cut arguments before setting them equal. Smoothness justifies this by the two outer $K$ factors, or by Parseval in a square-root factorization. In the path integral one derivative pair acts on $W$ and the incoming $K$, the other on $W$ and the outgoing $K$. The gauge averaging can be placed on a different time join. For either side the second derivative divided by the undifferentiated factor is
$$
       -b\sum_{f\in I}y_f+b^2\left(\sum_{f\in I}\partial_J y_f\right)^2,
$$
where $I$ consists of the four spatial faces and the corresponding temporal face. Its absolute value is at most $5b+10b^2\sum_{f\in I}(1-y_f)$, by $|\partial_J y_f|^2\le1-y_f^2$. Each ratio therefore has fourth moment at most $C b^4$ by (7). The remaining change of weight in the integral is $W(X)/W(T_{\exp(-tJ)}X)$. Use Cauchy–Schwarz with (6) for $a=2$, noting $\sqrt{1+6r^2}-1\le3r^2$. This proves (9).

Averaging the Taylor formula over $J$ cancels the linear term. On the specified small interval the angle is at most $2r$, so (9) proves the second line of (8). The small-rotation factor $br^2$ is needed for the variance scale in the [finite-volume estimate](WILSON_SHORT_ROTATIONS.md).

