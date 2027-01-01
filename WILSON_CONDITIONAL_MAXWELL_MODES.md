# Conditional Maxwell modes in a Wilson cube

28 December 2026 (New York) · Proof for review · [Projection law](WILSON_LOG_PROJECTION_LAW.md) · [Field strengths](WILSON_RELATIVE_CURVATURE_FLUCTUATIONS.md)

## 1. Orthogonal modes of the relative Laplacian

Use [the box conventions](WILSON_RELATIVE_COULOMB_OPERATORS.md), $l=m+1$ and free links with initial sites $x$. Let $q\in\{0,\ldots,l-1\}^4$ have at most one zero. For a direction $i$ with all $q_j>0$ for $j\ne i$, put
$$
    \phi_{q,i}(x)=l^{-2} c(q_i)
        \cos(\pi q_i(x_i+1/2)/l)
                  \prod_{j\ne i}\sqrt2\sin(\pi q_j x_j/l),
       \qquad c(0)=1,\quad c(n)=\sqrt2\ \ (n>0).
$$
Use this component on $i$-links only, for any one of the three colors. The full list is orthonormal and complete on the free link space by the separate sine and cosine sums. With
$$
       s_i(q)=2\sin(\pi q_i/(2l)),\qquad w_q=|s(q)|^2 ,
$$
each such list is an eigenvector of $\Delta$ with eigenvalue $w_q$ by its free ends in direction $i$ and Dirichlet ends transversely.

When $q$ is all positive, the forward gradient of the corresponding normalized vertex sine mode has direction vector $s(q)$ in this basis. Use the normalized vertex factor $\sqrt{2/l}\sin(\pi q_i x_i/l)$ and the sine difference identity in direction $i$. Thus the ordinary divergence-free subspace $\mathcal H$ in this block is the three-dimensional plane $s(q)^\perp$ in the four direction labels, in each color. For a single zero $q_i=0$, the only available direction $i$ already gives a divergence-free mode. There are no other modes. In particular the smallest eigenvalue on $\mathcal H$ is exactly
$$
                       \lambda_m=12\sin^2(\pi/(2l)).
$$
It has multiplicity twelve from the four choices of the zero direction and three colors at the other frequencies all equal to one.

## 2. A continuum normalization

On $(0,1)^4$ use the corresponding continuum orthonormal one-form functions $\Phi_{q,i}$, with the same sine and cosine factors at the continuous coordinates and without $l^{-2}$. In this basis impose the direction constraint $q^\perp$ for all-positive $q$ and keep the single direction when there is a zero. These give the divergence-free relative modes with zero tangential boundary. Choose an orthonormal frame of each such block. To get the discrete frame in the all-positive case, rotate the continuum normal $q/|q|$ to $s(q)/|s(q)|$ in their span, fixing its orthogonal complement and using identity if equal. In the one-zero case keep the original direction. This defines isometries between the frames. Write $a_{q,j}$ for a resulting discrete unit mode, now including color and polarization in $j$.

At every exterior from [the conditional projection law (1)](WILSON_LOG_PROJECTION_LAW.md#1-result-for-the-true-conditional-law), condition on that exterior and write $X_0=X-\mathbb E_F X$. For any $k$ distinct mode labels with $|q|\le K<l$ the vector
$$
                \left(l^{-1}\langle a_{q,j},X_0\rangle\right)_{q,j}
$$
has TV distance from independent real normals of variances $(\pi^2|q|^2)^{-1}$ at most
$$
                    C\sqrt{k}\big(B^{-1/1000}+K^2/l^2\big).           \tag{1}
$$
Indeed (1) of the projection law first gives the comparison to independent variances $1/(l^2 w_q)$ by rowwise scaling. Since $l^2 w_q$ is comparable to $|q|^2$ and differs from $\pi^2|q|^2$ by at most $C |q|^4/l^2$, the ratios of variances differ from one by $O(K^2/l^2)$. For a centered Gaussian variance ratio $r$ the relative entropy is $(r-1-\log r)/2$, bounded by $C(r-1)^2$ on this compact interval of positive ratios. Add the entropies and use the TV bound proved in [the replacement argument §2](WILSON_PROJECTED_NORMAL_REPLACEMENT.md#2-a-small-change-in-the-selected-coordinates).

The normalization $l^{-1}$ on the discrete unit coefficient is the volume Riemann sum weight $l^{-4}$ on the field with component values $l X_0$ measured against the corresponding unnormalized samples of the trigonometric functions, with the stated direction rotation. This supplies a precise continuum scaling on polynomially growing **bare** boxes. The conditional distribution being centered is essential in this statement.

