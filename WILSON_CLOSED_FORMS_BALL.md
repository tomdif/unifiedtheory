# A sharp weighted estimate for closed forms on the unit ball

28 December 2026 · Proof for review · [Application to Maxwell modes](WILSON_MAXWELL_BALL_RESPONSE.md) · [Checks](scripts/wilson_ball_response_checks.py)

## 1. The inequality

Let $U$ be the open unit ball in $\mathbb R^n$, $p=1-|x|^2$ there. Give differential forms the Euclidean norm in the increasing coordinate basis. Write $d$ for the exterior derivative and $\delta=-\sum_i\iota_i\partial_i$ for its formal adjoint, with $\iota_i$ contraction by $e_i$. For a closed polynomial $k$-form $\omega$, $1\le k\le n$,
$$
    \boxed{\displaystyle
       \int_U|\delta(p\omega)|^2\ge
         2k\int_U p|\omega|^2
                  +2\int_U p|\omega-\bar\omega|^2,}                \tag{1}
$$
where $\bar\omega$ is the coefficientwise $p$-weighted mean. In particular the first coefficient is attained by constants and equality in the bound without the last term is confined to constants. The same inequality holds for closed forms smooth on a neighborhood of the closed ball. The application uses $n=4$, $k=3$.

## 2. A finite polynomial proof

On the finite-dimensional closed polynomial forms of degree at most $m$ consider
$$
                         L\omega=d\delta(p\omega).
$$
It preserves this space by $d^2=0$ and the polynomial degrees. For the weighted inner product with density $p$, it is symmetric, since
$$
       \langle\alpha,L\omega\rangle_p
                =\langle\delta(p\alpha),\delta(p\omega)\rangle_{L^2(U)} .
$$
The boundary term is zero because $p\alpha$ vanishes there. Let $X$ be the position vector and $x^\flat$ its dual. The identity $\delta(p\omega)=p\delta\omega+2\iota_X\omega$ and $d\iota_X+\iota_Xd=X\cdot\nabla+k$ on $k$-forms give
$$
        L\omega=p\Delta_H\omega-2x^\flat\wedge\delta\omega
                                      +2(X\cdot\nabla+k)\omega ,
$$
where $\Delta_H=d\delta+\delta d=-\sum_i\partial_i^2$. Closedness was used twice.

If an eigenvector has highest nonzero homogeneous part $w$ of degree $j$, the equation there reads
$$
    (\lambda-2(j+k))w
      = |x|^2\sum_i\partial_i^2 w-2x^\flat\wedge\delta w.            \tag{2}
$$
Use the Fischer inner product just on polynomial coefficients, for which distinct monomials are orthogonal and $\|x^\alpha\|^2=\alpha!$. In this metric $\partial_i^*=x_i$ and $\delta^*=-x^\flat\wedge$. The inner product of the right side with $w$ is
$$
                      \Big\|\sum_i\partial_i^2 w\Big\|^2
                                                   +2\|\delta w\|^2 .
$$
Thus $\lambda\ge2(j+k)$. The Fischer metric is used only to bound these eigenvalues. The orthogonal eigenbasis used for (1) is for the integral with weight $p$. All constants have eigenvalue $2k$ and every other eigenvalue is at least $2k+2$. Finite-dimensional diagonalization proves (1).

For the smooth extension write $\omega=d\alpha$ using the radial primitive
$\alpha(x)=\int_0^1 t^{k-1}\iota_x\omega(tx)\,dt$, with contraction at $tx$ by the vector $x$. The formula follows by differentiating the dilation pullback. Approximate $\alpha$ with two derivatives by polynomials, for example by cutting off smoothly outside a slightly larger ball, convolving with a narrow Gaussian and then truncating its Taylor expansion on the closed ball. Taking derivatives gives closed polynomial approximants. This also proves density for every smooth closed form used below. The weighted eigenbasis can be chosen consistently across degrees by diagonalizing each successive orthogonal difference, since the smaller spaces are invariant and $L$ is symmetric.

## 3. The active two-forms in four dimensions

Put $n=4$ and identify divergence-free one-forms $a$ with closed three-forms $*a$. The operator becomes $\delta d(p a)$ since the Hodge star interchanges $d\delta$ and $\delta d$. Take a $p$-orthonormal polynomial eigenbasis $a_j$ in the closure of the divergence-free polynomial one-forms. Write $\lambda_j$ for the eigenvalues, with the constant block at 6 and the others at least 8. Then
$$
              v_j=d(p a_j)/\sqrt{\lambda_j}
$$
extended by zero off $U$ form an orthonormal basis of
$$
                   \mathcal E_U=\overline{d C_c^\infty(U;\Lambda^1)}
$$
in Lebesgue $L^2$ of two-forms. Indeed $p a_j$ is approximable in $H^1_0$ by compactly supported forms, and the integration identity gives orthonormality. In the open ball $\delta v_j=\sqrt{\lambda_j}a_j$. This last statement does not differentiate a zero extension across the sphere.

For completeness take $v=d\psi$ with $\psi$ smooth and compactly supported inside $U$. The coefficients are
$$
          \langle v,v_j\rangle
                  =\lambda_j^{-1/2}\langle\delta v,a_j\rangle_p .
$$
The one-form $\delta v$ is smooth and divergence free, so its weighted expansion converges by §2. The two-form expansion with the displayed coefficients converges in $L^2$ by Bessel. Its codifferential equals $\delta v$ distributionally on $U$, by the weighted convergence of the latter expansion on interior compact sets. The difference from $v$ therefore belongs to $\mathcal E_U$ and is orthogonal to every generator of that space. This proves completeness.

For any two-form $v$ smooth on the closed ball the same coefficient identity holds. Thus
$$
          \int_U p|\delta v|^2
                     =\sum_j\lambda_j|\langle v,v_j\rangle|^2 .     \tag{3}
$$
The pairing uses only the restriction to the ball. If $e$ is a constant one-form and $v$ has $\delta v=e$ there, its projection onto $\mathcal E_U$ is $d(pe)/6$, and the squared norm of the projection is $|e|^2\int_U p/6$. These statements apply independently in each color.
