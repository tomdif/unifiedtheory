# Twelve spatial plaquettes at a Wilson vertex

27 December 2026 · Proof for review · [Probability estimate](WILSON_LOCAL_JACOBIAN_TRANSFER.md) · [Prediction theorem](WILSON_PLAQUETTE_PREDICTION_COST.md)

## 1. A local map with more link components than faces

On a three-dimensional spatial torus of periods at least three, fix a vertex $x$. Orient all six incident links $X_i$ outward and index them by
$$
                 +1,+2,+3,-1,-2,-3
$$
in that order. For each pair $i<j$ on different axes, there is one plaquette at this corner. Its based holonomy, choosing orientation by the pair, is $H_{ij}=X_i A_{ij} X_j^{-1}$. Write $H_{ij}=(u_{ij},a_{ij})$ with $a_{ij}$ imaginary. Use
$$
           h=(1+b)^{-1/2},\qquad t_{ij}=h^{-2}(1-u_{ij}).
$$
List the twelve pairs lexicographically. Under $X_i\mapsto\exp(s e_\ell)X_i$ at each of the six links, take the 18 derivatives in link-major order. Then the matrix $J$ of **$h$ times** these derivatives of the twelve $t$'s has row
$$
       J_{ij}= \mathbf b_{ij}\otimes (a_{ij}/h)^{\mathsf T},          \tag{1}
$$
where $\mathbf b_{ij}$ is the six-entry row $+1$ at $i$ and $-1$ at $j$. This follows by differentiating the real part of the quaternion on the left and right. For a reversed link this convention uses an orthonormal frame in the original variable as well. The twelve faces are exactly the spatial plaquettes depending on any of these six links.

Keep columns
$$
                5,\ 8,\ 9,\ 10,\ldots,18
$$
in one-based indexing, writing $M$ for that square submatrix. For arbitrary rows $v_{ij}\in\mathbb R^3$ let $\mathcal D((v_{ij}))$ be the determinant obtained by using $v_{ij}$ instead of $a_{ij}/h$. It is multilinear in the twelve vectors and nonzero. Indeed let $w_i$ be the six signed coordinate vectors of $\mathbb R^3$ in the given order. Then
$$
                  \mathcal D((w_i-w_j))=16 .                          \tag{2}
$$
A reproducible calculation uses a zero $12$ by $18$ integer matrix, adds $w_i-w_j$ to block $i$ and its negative to block $j$ in row $ij$, restricts the columns and takes the determinant. This is the rigidity matrix of the regular octahedron restricted to twelve coordinates. Only the finite determinant is used.

## 2. Independent changes in the twelve rows

For each pair select the first of the two outer links making up $A_{ij}$, in the traversal from the end of $X_i$. Every one of the twenty-four outer links belongs to just one of the twelve faces in this list. This follows from its near endpoint one step from $x$ and its far endpoint two steps from $x$ with two distinct axes. The period restriction keeps the positive and negative neighbors distinct. Thus the selected links are different and none is a star link. Other plaquettes away from $x$ may depend on these links.

For fixed initial data change the selected links, in traversal orientation, by left multiplication by
$$
      X_i^{-1}q(h z_{ij})X_i,\qquad
      q(y)=\frac{(1-|y|^2/4,y)}{1+|y|^2/4},\qquad
      z=(z_{ij})\in\mathbb R^{36},\quad |z|\le1.
$$
The corresponding change is $H_{ij}\mapsto q(h z_{ij})H_{ij}$. Write the new matrix as $M(z)$, computed using (1) at the new configuration with all outer links held fixed in the derivative. The rotation prescription is **not** differentiated when forming $M(z)$.

Set $d_{ij}(z)=1+h^2|z_{ij}|^2/4$. Clearing one denominator per row gives
$$
 N(z)=\Big(\prod_{ij}d_{ij}(z)\Big)\det M(z)
                 =\mathcal D((r_{ij}(z_{ij}))),                       \tag{3}
$$
where suppressing the pair on the right,
$$
            r(z)=(1-h^2 |z|^2/4)\,a/h+u z+z\times a .
$$
For the constant and three linear coefficients of this vector use the $3$ by $4$ matrix $L=[a/h,\ u I-[a]_\times]$, with $[a]_\times v=a\times v$. Its Gram satisfies
$$
               L L^{\mathsf T}=I+(h^{-2}-1)aa^{\mathsf T}\succeq I .    \tag{4}
$$
This holds at all holonomies, including $u=0$.

Regard $\mathcal D$ as a tensor on twelve copies of $\mathbb R^3$, using coefficient Euclidean norm. The coefficients of $N$ of degree at most one **in each separate row variable** are obtained by applying the tensor product of the $L^{\mathsf T}$'s to that tensor. Each row has distinct indeterminates, so the coefficients appear exactly once in this array. By (4) this gives
$$
     \|\operatorname{coeff}N\|_2
           \ \ge\ \|\mathcal D\|_2\ \ge\ 16/(\sqrt2)^{12}=1/4 .       \tag{5}
$$
The last step uses (2). In particular no assumption that the original matrix had full rank occurs here.

For $R_x=1+\max_{ij}|a_{ij}|/h$, every entry of $M(z)$ is at most $C R_x$ in modulus on this ball. Thus
$$
                 \|\operatorname{adj} M(z)\|_{\rm op}\le C R_x^{11}.    \tag{6}
$$
The proof uses (5) after multiplying by other polynomials and integrating over part of the ball. It does not divide pointwise by a determinant. A uniform estimate at the initial configuration alone would be false, as (1) vanishes identically there if the twelve plaquette holonomies are central.
