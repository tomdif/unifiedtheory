# Compact covariance columns and an earlier-time integration by parts

29 December 2026 · Proposed proof for review · [Color estimate](WILSON_STRETCHED_COLOR_COST.md) · [Notation for earlier tests](WILSON_PAST_DERIVATIVE_TRANSPORT.md) · [Rotation](WILSON_LOCAL_ROTATION_IDENTITY.md)

## 1. A factorization with local columns

Write $s=j+u,\ j\in\mathbb Z_{\ge0},\ 0<u<1,\ r=2^s$. Use [the smooth filters](WILSON_SMOOTH_LINK_SHELLS.md#1-filters), with $n=2^{j+1}$ and $x=\cos\vartheta=1-\lambda/8$. Put
$$
 D_n^{\rm av}=F_n^{12},\quad F_n=n^{-2}\left|\sum_{a=0}^{n-1}e^{ia\vartheta}\right|^2,\qquad
 p_s=M_j \big((1-D_n^{\rm av})/\lambda\big)^2 .
$$
Thus $-\dot M_s=\lambda^2 p_s$. The real and ghost increments respectively are $p_s d^*d$ on links and $\lambda p_s$ on vertices. There are real matrices $K_x,K_o$ with
$$
             \dot C_s=K_x K_x^t,\qquad
             \dot G_s=K_o K_o^t.                                    \tag{1}
$$
Use infinite links and open vertices here. Each column is supported within distance $C r$ of its label, a point of the grid with a possible offset bounded by a constant. Columns of $K_x$ are transverse. Columns of $K_o$ have zero sum. The matrices act identically on each color. For the joint increment use
$$
 K=\operatorname{diag}(K_x,K_o,K_o),\qquad
 \Omega=I\ \oplus\begin{pmatrix}0&I\\-I&0\end{pmatrix},
                 \qquad \dot A_s=K\Omega K^t .                       \tag{2}
$$
Here $\Omega$ acts on column labels. We use the same symbol for the corresponding block structure on the coordinate spaces when dimensions are clear.

Here is an explicit construction. Consider sums of polynomial squares in $x$ and $(1-x^2)$ times polynomial squares. These sums are closed under addition and multiplication, putting a pair of factors $1-x^2$ into a square. For the Chebyshev polynomials $T_k,U_{k-1}$ the identity
$$
       2(1-T_k)=(1-T_k)^2+(1-x^2)U_{k-1}^2
$$
follows by $\sin(k\vartheta)=\sin\vartheta\, U_{k-1}(x)$. Since $1-F_n=n^{-2}\sum_{a,b}(1-T_{|a-b|})$, it has that representation. So does $F_n$ by summing $(\sum_a\cos a\vartheta)^2/n^2$ and $(\sum_a\sin a\vartheta)^2/n^2$. Consequently $1-D_n^{\rm av}=(1-F_n)\sum_{a=0}^{11}F_n^a$ and $D_n^{\rm av}(2-D_n^{\rm av})$ have such representations. Use also $\lambda=8(1-x)$. Take products to get $p_s,\lambda p_s$, using the polynomial quotient in $p_s$ as one square. All summands have degrees $O(r)$ before cancellation, since the degrees add along products and the dyadic degrees sum geometrically.

For either the infinite or the open scalar Laplacian $X=I-\Delta/8$ is symmetric stochastic. Its entries are nonnegative including at open walls. There is a range-one factor $E$ for $I-X^2$, with columns
$$
          \sqrt{X_{vy}X_{vz}/2}\,(\delta_y-\delta_z)
$$
labeled by $v,y,z$ with center $v$. Indeed the sum of their outer products is $\sum_v(\operatorname{diag}X_{v,\cdot}-X_{v,\cdot}^t X_{v,\cdot})$. Thus the two square types use columns of $q(X)$ and $q(X) E$ for a polynomial $q$. This gives $K_o$ directly, with zero column sums also following from $\dot G_s{\bf1}=0$. For $K_x$ on the infinite grid factor $p_s$ on each face orientation and apply $d^*$, which commutes with scalar filtering there. This proves (1). The factors can be chosen constant on each open unit interval. One can reduce the number of square polynomials of each type to $O(r)$ by factoring the Gram matrix of their coefficient vectors. None of the estimates below requires a sum of individual column maxima.

For differences $\nabla^\ell$ of orders $0\le\ell\le2$ the interior row estimates are
$$
            \|\nabla^\ell K(y,\cdot)\|_2\le C r^{-1-\ell}.
                                                                        \tag{3}
$$
Indeed the square is a difference in each coordinate of the kernel in (1), on the diagonal. Use the symbol integrals of [the filter bounds](WILSON_SMOOTH_LINK_SHELLS.md#2-bounds), since the open kernel of $\dot G_s$ agrees there. We will only use rows with margins. For $H=d^*d$ on links one also has
$$
             \|K_x^t H d^*\|_{2\to2}\le C r^{-2}.                    \tag{4}
$$
Square the norm using $K_xK_x^t$ and bound $\lambda^2(-\dot M_s)$ by $C r^{-4}$. In particular, if $a=d^*\Psi$ on the required interior and $\|\Psi\|_\infty\le A$, then $K_x^t H a$ restricted to all column labels with centers in a ball of radius $C_1 r$ has Euclidean norm at most $C(C_1) A$. Restrict $\Psi$ to the ball enlarged by $C r$ before applying (4).

## 2. A formula on columns at the last time

Let $P_i$ be [the functional (1)](WILSON_PAST_DERIVATIVE_TRANSPORT.md#1-an-identity-with-an-arbitrary-earlier-test). For a test $U$ at times strictly below $s$, and any column $a'$ of $K$ with interior support and the needed stencil margins, we claim
$$
 \boxed{\displaystyle
        \sum_i K_{ia'}P_i(s,U)=-\mathbb J_\chi[\rho_{s,a'} U].}      \tag{5}
$$
The additional fields for the even and odd columns respectively are
$$
 \begin{aligned}
    \rho_{s,x}&=K_x^t H a + K_x^t H M_s^\dagger\eta_s ,\\
    \rho_{s,o}&=\Omega_o^{-1}\operatorname{diag}(K_o^t R_s^\dagger,
                        K_o^t R_s^\dagger)\binom{c_s}{\bar c_s},
      \qquad R_s=(D^*D)^\dagger M_s .
 \end{aligned}                                                        \tag{6}
$$
Use the infinite lattice Fourier multiplier in the first line, and the open vertex polynomials in the second. The even noise is defined by square-integrable limits, not by inverting $M_s$ on arbitrary fields. $R_s$ is the remaining **free** odd covariance of [the low pairings](WILSON_LOW_GHOST_PAIRINGS.md#1-conditional-algebra).

For the even formula integrate in $a$ along a column of $K_x$. This cancels $\chi'$ and the bare interaction in (1) of the cited earlier-test formula, leaving $-K_x^t H a$ and the difference between the actual log derivative and the sum of earlier derivatives. For an earlier $v$ the difference on $Y_v$ is $K_x^t(M_v-I)$. Gaussian integration by parts gives precisely this from the negative second term of the first line of (6), since
$$
      K_x^t H M_s^\dagger M_s C_v=K_x^t(I-M_v).
$$
The product $M_s^\dagger M_s$ is the identity almost everywhere in infinite momentum and $K_x$ is transverse. To justify the limit, restrict first to $M_s\ge\epsilon$. For $0<u<1$ one has
$$
        0\le-\dot M_s\le (1-u)^{-1}M_s .                            \tag{7}
$$
Since $\eta_s$ has covariance $C_s M_s$, the covariance of the even noise in (6) has operator norm at most $(1-u)^{-1}$. This follows by squaring the corresponding map with $K_x K_x^t=\dot C_s$ and using $(1-M_s)(-\dot M_s)/M_s\le (1-u)^{-1}$. The integrable quadratic bound gives the asserted Gaussian limit for every fixed finite list. These operations can be performed inside the free odd representation, before restoring its normalization.

On the odd side $K_o K_o^t\le (1-u)^{-1}R_s$ by (7). Thus $R_s^\dagger R_s$ acts identically on these columns. The free cross pairing of $\rho_{s,o}$ with an earlier odd coordinate is exactly the associated entry of $K^t$, including the sign for each species. Wick expansion with $\rho$ on the left now gives earlier left derivatives on the test and on the odd tilt. The latter derivative brings down the negative odd force. This proves (5) with the stated sign. No derivative of an inverse on the open cube is used.

## 3. Bounds for the additional odd slots

In the pairing argument take an occurrence of $\rho_{s,o}$ paired with an earlier ordinary odd field, including possibly at zero. By [the endpoint construction](WILSON_LOW_GHOST_PAIRINGS.md#3-applying-the-estimates-to-products) use independent ordinary Gaussians for each pair. On the endpoint at $s$ the operator on the free first Gaussian is, up to species and signs,
$$
                       K_o^t R_s^\dagger R_s^{1/2}.
$$
This has norm at most $(1-u)^{-1/2}$ by (7). The operator on the correction Gaussian uses $K_o^t R_s^\dagger R_s D^*=K_o^tD^*$ and possibly the bounded middle operator $\Lambda'$ of the low pairing argument. Its norm is bounded, since $\|K_o^t D^*\|^2\le\sup(-\dot M_s)\le1$. Both conclusions hold with the two endpoint roles reversed and the transpose correction. The other endpoint obeys its usual smooth bounds. The $\rho$ endpoint may now be applied to any deterministic row in column space with a cost $C(1-u)^{-1/2}$ times the Euclidean norm of the row in standard deviation. The same statement holds for the even noise. This use of (5) requires just one additional slot at a time. The singularity is integrable at each right endpoint.

