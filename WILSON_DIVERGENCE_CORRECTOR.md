# A uniformly bounded divergence correction up to three scalar constraints

27 December 2026 · Proof for review · [Sampled expansion](WILSON_SPIN_EXPANSION.md) · [Exact horizontal fields](WILSON_HORIZONTAL_RECOVERY.md)

## 1. A right inverse on the mean-zero target

Use the box and gauge of [the spin expansion §1](WILSON_SPIN_EXPANSION.md#1-ordinary-finite-differences-and-scaling). The pressure space consists of color vectors on all $m^d$ vertices. The link fields use only internal bonds, extended by zero. Write
$$
    \|f\|_{\mathcal E}^2=\|f\|^2+\sum_{\ell,i}\|\delta_\ell f_i/h\|^2,
    \quad
    B_b f=h^{-1}B_U f,\qquad
    B_b^0 f=h^{-1}\sum_i \delta_i^* f_i .
$$
Let $\Pi_0$ subtract the three site averages in the selected gauge, separately for each color. Along every deterministic sequence with the stated empirical properties there are linear operators $T_b'$ on mean-zero pressures with
$$
     \boxed{\displaystyle
         \Pi_0 B_b T_b' p=p,\qquad
                        \|T_b' p\|_{\mathcal E}\le C\|p\|_2}          \tag{1}
$$
for all sufficiently large $b$. The fields $T_b'p$ are internal. No condition is placed on the mean of $B_b T_b'p$. The cost of handling the remaining equations by a dimension loss will be at most three, independent of $m$.

## 2. An ordinary discrete right inverse

Put $\rho=L/m$ for the mesh spacing. Embed a pressure $p$ as a piecewise constant function on the cells of the continuum cube $\Omega$. For mean zero use a fixed bounded linear right inverse $T$ of the continuous divergence
$$
            L^2_0(\Omega)\longrightarrow H^1_0(\Omega;\mathbb R^d).
$$
This is the classical Bogovskiĭ result on a cube, see [Lemma B.125 and Corollary B.127](https://people.tamu.edu/~guermond/M661_FALL_2015/chap_AF.pdf#page=35). The cube is star shaped with respect to an interior ball. For $p=2$ in that theorem, take the inverse on the orthogonal complement of the kernel in $H^1_0$ by the bounded inverse theorem. Apply it componentwise to the three colors.

For the continuum field $u=T p$ let $(T_b p)_i(x)$ be $h/\rho$ times the face average of $u_i$ on the face separating cell $x$ from $x+\hat i$. Use the zero extension of $u$ to all space. Trace zero makes the boundary averages zero. Integration of the divergence over each cell gives
$$
                     B_b^0 T_b p=p .
$$
The positive face minus the negative one has the sign of $\delta_i^*$. There is no extra exterior divergence since the link list is internal.

These operators satisfy
$$
       \|T_b p\|_{\mathcal E}\le C\|p\|_2,\qquad
       \|T_b p-(h/\rho)T p\|_{L^2(\mathbb R^d)}
                                               \le C\rho\|p\|_2       \tag{2}
$$
in cell coordinates with the common volume normalization. Indeed on a cell the squared difference of the face and cell averages is bounded by $C\rho^{2-d}$ times the gradient integral there. For smooth fields integrate along the normal and apply Cauchy, then use density for $H^1$. The squared difference of neighboring cell averages is bounded by the same expression on their union by the rectangular Poincaré inequality. These estimates also apply across the boundary on the zero extension. Sum the differences with bounded overlap, using $\rho/h\to1$. Cell Poincaré bounds the difference of each cell mean from $u$ in the second assertion of (2).

In particular if the pressure inputs are bounded then $T_b p$ is precompact in $L^{32/15}$ by [the discrete compactness estimate (3)](WILSON_SPIN_EXPANSION.md#3-expansion-with-a-relative-error). If moreover $p\rightharpoonup0$ in the continuum $L^2$ representation then $T_b p\to0$ strongly in $L^{32/15}$. This follows from compactness of $T$ into $L^2$, the second part of (2), and interpolation with the bounded $L^4$ norm.

## 3. The square of the error is small

Write $N_b=B_b-B_b^0$. The expansion gives
$$
            N_b f=R_b f+e_b f,\qquad
        \|e_b f\|_2\le o(1)\|f\|_{\mathcal E},
$$
where the matrix field $R_b$ has bounded $L^{32}$ norm and converges weakly to zero in that space. The term $e_b$ includes the use of shifted terminal values. Work on the mean-zero target with
$$
                    A_b=\Pi_0 N_b T_b .
$$
The $L^2$ operator norms are bounded by Hölder and (2). In fact
$$
                        \|A_b^2\|_{2\to2}\longrightarrow0 .           \tag{3}
$$
To see it, choose any bounded sequence $p_b$ of mean-zero inputs. On every subsequence one can extract a further sequence with $T_b p_b$ strongly convergent in $L^{32/15}$. The product $R_b T_b p_b$ then converges weakly to zero in $L^2$, by testing against fixed $L^2$ fields and using $1/32+15/32=1/2$. The negligible error and mean subtraction preserve this conclusion. Thus $A_b p_b\rightharpoonup0$ and $T_b A_b p_b\to0$ in $L^{32/15}$ by §2, still with bounded energy norm. Applying $\Pi_0 N_b$ once more gives strong convergence to zero in $L^2$. Choosing approximate norm maximizers proves (3).

Now take
$$
                  T_b'=T_b(I-A_b)(I-A_b^2)^{-1}.
$$
The inverse is bounded by two eventually by (3), and $\Pi_0 B_b T_b=I+A_b$ exactly. This proves (1). The argument needs no small bound on the first application of the random perturbation and no rate in the empirical limits. It uses only the ordinary compact right inverse, the indicated moment bound and the vanishing weak limit of the coefficient.
