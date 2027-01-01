# A positive local factorization of the interpolation margin

27 December 2026 · Proof for review · [Filter](WILSON_FILTERED_LIFT.md) · [Application to curved fields](WILSON_COVARIANT_VELOCITY.md)

## 1. Why a positive factor is needed

Use the real convolution $L$ in [the filtered lift](WILSON_FILTERED_LIFT.md) and allow a further polynomial increase of its integer heat exponent $m$. Put $D(q)y=(g_i(q)y_j)_{ij}$, where $g_i=e^{iq_i}-1$. Use link **origin** frames for periodic symbols and abbreviate $\omega=g^*g$. We prove there is a real exponentially local convolution $C$ with
$$
 \boxed{\displaystyle
            N^{-2}L^*L+\tfrac1{2000}D^*D+C^* C=I .}                 \tag{1}
$$
Its norm of absolute row and column sums weighted by $e^{d/P}$ is at most $P$, polynomial in $N$. A pointwise Fourier inequality on the ordinary flat torus alone does not give (1) with this locality. The zero at $q=0$ must be handled before taking a square root.

Write $S=I-D^*D/2000-N^{-2}L^*L$. It obeys
$$
             S(0)=0,\qquad S(q)\succeq \omega(q) I/2000.             \tag{2}
$$
It has zero first derivative at zero by positivity, or by inversion in midpoint frames. All kernels in $S$ have polynomial bounds with exponential weight by the filter construction. The spatial indices left in $S$ are just the four coarse link directions. The construction below takes all three color copies identically.

## 2. Resolving the quadratic part

Let $S_2$ be the homogeneous quadratic part about zero. Changing from midpoint to origin phases does not affect it, since the lower orders vanish. In midpoint phases signed permutations act by the same signed permutations on the directions, and the symbols obey reality on negating frequency. The fine norm in $L^*L$ is invariant under the corresponding unitary actions on the alias lists. In particular $S_2$ is real symmetric and has the form
$$
              S_2(q)=a |q|^2 I+c\,q q^t+
                                      d\,\operatorname{diag}(q_i^2).
$$
Indeed each diagonal can only use squares with one coefficient for its own index and one for the others. Each off-diagonal must use the product of its two coordinates with a common coefficient. Testing (2) with $q$ on one axis and a perpendicular coordinate, then with $q$ on the diagonal of two axes and the perpendicular in their plane, gives
$$
                       a\ge\epsilon,\qquad a+d/2\ge\epsilon,
                                      \qquad\epsilon=1/2000 .       \tag{3}
$$

Increasing $m$ by $h$ increases **only** $c$ by $h/(8N^2)$. To see this use the additional factor $(1-GG^*/16)^h$ on the fine output in [the filter proof](WILSON_FILTERED_LIFT.md#3-filtering-the-longitudinal-directions). In the principal alias its square equals $I-h q q^t/(8N^2)+O_P(|q|^4)$ in midpoint phases, since the fine gradient is $i q/N+O(|q|^3)$ there. This calculation is composed on both sides with the normalized principal transfer whose value at zero is $I$. At the other aliases the additional factor acts only on the fine longitudinal part, whose amplitude vanishes to at least second order by the **squared** zeros in $F_0$. There is therefore no other change at quadratic order. Coefficients of $S_2$ before this adjustment are polynomially bounded by the exponential estimates. We can arrange $c\ge a$ with $h$ polynomial.

Choose $\lambda=a-\epsilon/2$. Define the real symmetric form $B_0$ on real $4$ by $4$ matrices by
$$
  B_0[X,X]= a\sum_{ij} X_{ij}^2+c(\operatorname{tr}X)^2+d\sum_i X_{ii}^2
                       +\lambda(\operatorname{tr}(X^2)-(\operatorname{tr}X)^2).
$$
At $X=q y^t$ the last parenthesis vanishes, giving exactly $y^t S_2(q)y$. On off-diagonal pairs the lower eigenvalue is $a-\lambda=\epsilon/2$. On diagonal entries the coefficient of the squared Euclidean norm is $a+d+\lambda\ge3\epsilon/2$ by (3), with an additional nonnegative trace term. Thus $B_0\ge(\epsilon/2)I$ also in its Hermitian extension. The real polynomial identity shows that $D^*B_0D$ has quadratic part $S_2$.

## 3. Dividing the higher orders

The matrix $R=S-D^*B_0D$ has zero derivatives through degree two at zero. There is a real-kernel Hermitian symbol $B_1$ with $B_1(0)=0$ such that
$$
                           R=D^*B_1 D.                              \tag{4}
$$
Here are absolute bounds for this division. Expand each Laurent monomial $z^n$ in the variables $g_i=z_i-1$, $z_i=e^{iq_i}$, retaining degrees below three. Its remainder is a sum of cubic products of $g_i$ times Laurent monomials, with absolute coefficient sum polynomial in $1+|n|_1$ and range at most $|n|_1+O(1)$. To check this write the monomial as $|n|_1$ unit signed steps. Expand products of $1+(z_i^{\pm1}-1)$ only through the choice of the third increment, leaving the remaining steps intact. There are polynomially many choices. For the negative increments use $z_i^{-1}-1=-z_i^{-1}g_i$ when three factors are present. For one or two factors expand to the needed degree using $z_i^{-1}-1=-g_i+g_i^2-z_i^{-1}g_i^3$. This proves the claimed representation.

The terms below third degree cancel in the series of $R$, since the map from $q$ to $g$ has invertible linear part. Assign one cubic factor to the right slot of $D$, one to the left using $g_i=-z_i\overline{g_i}$ on the torus, and retain the remaining factor in $B_1$. This gives (4) with zero at the origin. Symmetrize by the Hermitian transpose. All operations preserve reality of the Fourier coefficients. Polynomial factors in the range cost only a polynomial after reducing the exponential weight. In particular no division by a vanishing eigenvalue has been used.

## 4. Extending positivity to the other matrix directions

Set $B'=B_0+B_1$. Its norm and the norm of its first derivative are polynomially bounded. It is positive with a fixed lower bound on a ball of inverse-polynomial radius about zero. On the image of $D(q)$ its form is at least $\epsilon I$ by (2), since $\|D(q)y\|^2=\omega(q)\|y\|^2$. Outside the small ball we have $\omega\ge1/P$. Add
$$
                       B=B'+K(\omega I-DD^*) .
$$
The added term vanishes on the image of $D$ and is $K\omega I$ on its orthogonal complement. A polynomial $K$ suffices to give $B\ge P^{-1} I$ throughout. Indeed on the exterior of the small ball the cross term costs at most $\epsilon/2$ times the squared image norm plus $(2/\epsilon)\|B'\|^2$ times the squared complement norm. Near zero the addition is positive semidefinite. The factorization $S=D^*BD$ is unchanged.

Finally take the positive square root of $B$. For an explicit locality argument let $M$ be a polynomial upper bound for its spectrum. On the real zone $\|I-B/M\|\le1-1/P$. On a complex strip of sufficiently small inverse-polynomial width this remains at most $1-1/(2P)$ by the absolute exponential bound for $B$ and its first derivatives. Use the binomial series there. It gives an analytic square root with polynomial supremum, equal to the positive one on the real zone. Fourier inversion on displaced contours and shell summation give polynomial absolute exponential bounds on a narrower strip. The square root has real kernel by conjugation. Use $C=B^{1/2}D$ to obtain (1).

The argument uses the tensor structure of the quadratic term and longitudinal freedom. It does not assume positivity of an arbitrary covariant substitution into a nonnegative scalar or matrix Fourier symbol. The factorized identity gives control of that substitution through finite path discrepancies.
