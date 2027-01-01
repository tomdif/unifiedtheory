# A joint Gaussian estimate for curvature averages below the cube-root scale

29 December 2026 · Proof for review · [Application](WILSON_NEUTRAL_PAIR_WINDOW.md) · [Corrected force](WILSON_CORRECTED_FORCE.md) · [Changing the frame](WILSON_CURVATURE_FRAME_COMPARISON.md)

## 1. The estimate

Use the isotropic $SU(2)$ law and chart of [the patch estimate](WILSON_LARGE_PATCH_TRANSPORT.md#1-scales-and-chart), at $S=\lfloor b^{1/3}\rfloor$ with $B=\sqrt b$, $g=B^{-1}$. In a common open patch of side a sufficiently large fixed multiple of $S$, use any one fixed root $o$. Take the periods even and at least $C_* S\log(2b)$. For $1\le r\le S$ let each of a fixed number of real readings have the form
$$
         Y=r^2\sum_i w_i\,u\cdot F_i,\qquad
         |w_i|\le C r^{-4},\qquad |u|=1.                            \tag{1}
$$
Here $F_i$ is $B\operatorname{Im}U_i$ in the common frame, with the smooth cutoff understood. Each support fits in a box of side $C r$. All supports together have diameter at most $S/4$ in the sup norm and lie deep enough in the patch for all the radius-$S$ stencils. The width restriction can be relaxed by enlarging $S$ by a fixed factor in the construction. We allow different centers, face orientations and color axes.

Let $Z$ be the corresponding centered joint Gaussian list with pairings
$$
        K(Y,Y')=r^4(u\cdot u')\sum_{i,j} w_i w'_j \Pi_{ij},\qquad
                     \Pi=d\Delta^{-1}d^*.                          \tag{2}
$$
Here $\Pi$ is the **infinite lattice** curl projection on faces, $\Delta$ the componentwise positive lattice Laplacian, and all inputs have been lifted into the same box. The operator is an orthogonal projection by Fourier transform or the cochain identities. All its diagonal entries are $1/2$ by symmetry and rank three out of six at nonzero momentum. In particular $K$ is bounded by the Euclidean norms of the two scaled lists, uniformly in $r$.

For any fixed monomial $P$ in the readings and any information $\mathcal E$ from links outside the patch with a layer of separation,
$$
       \boxed{\displaystyle
       \left\|\mathbb E[P(Y)\mid\mathcal E]-\mathbb E P(Z)\right\|_p
                                   \le C_{p,P}g r^{3/2}.}           \tag{3}
$$
Constants allow the indicated fixed list sizes and bounds. In particular $\|Y\|_p\le C_p$. When all readings also admit paths of length $O(r)$ with boundedly many straight pieces to the common root, (3) holds with the raw faces transported on those paths by [the comparison (1)](WILSON_CURVATURE_FRAME_COMPARISON.md#1-statement), Hölder and conditional Jensen.

## 2. A vector field for one reading

For every $i$ use the radius-$S$ vector from [the force construction (1)–(3)](WILSON_CORRECTED_FORCE.md#1-target-and-construction) with the shorter stencil at size comparable to $\sqrt B$. In this use $i$ need not be the gauge root. The first-order curvature formula in [the compact calculation (3)](WILSON_COULOMB_FORCE_SQUARE.md#2-local-estimates-and-the-initial-error) already allows this. In the correction the derivative at the root enters by a $K_3(o,e)$ kernel paired with a square summable row, uniformly in $o$. No square identity for an off-root component is needed.

Combine these fields with coefficients $r^2 w_i$. In frame coordinates write the resulting vector as $r^2(v+g W)$ times the cutoff, so
$$
       v_e=\sum_i w_i\beta_{i,S}(e)u,\qquad
       W_e=\sum_i w_i w^{\rm corr}_{ie}.
$$
Here $\beta_{i,S}=d^*G_S(\cdot-i)$ as before, and $w^{\rm corr}$ denotes the correction in the cited construction. Denote the vector in raw coordinates by $V$. With $D=g\nabla$, $\delta=D^*$,
$$
               Y=\delta V+O_p(r^2 S^{-2})
                        =\delta V+O_p(g r^{3/2}).                  \tag{4}
$$
The last bound follows from $gS^{3/2}\asymp1$ and $r\le S$. The sum of the unscaled absolute weights is bounded.

Let $x$ be a center for the support, $J_k(e)=(r+|x-e|_\infty)^{-k}$. Summing the [coefficient bounds (5)](WILSON_CORRECTED_FORCE.md#2-bounds-needed-for-the-quadratic-form) gives
$$
 \begin{aligned}
       |v_e|&\le C J_3(e),&
       W_e&=O_p(J_2(e)),\\
       (d W)_j&=O_p(J_3(j)\log(2+r+|x-j|_\infty)).
 \end{aligned}                                                       \tag{5}
$$
For instance inside an enlarged box sum $K_k=(1+\mathrm{distance})^{-k}$ to radius $O(r)$ and use $|w_i|\le Cr^{-4}$. Outside, use comparability of distances. A further identity holds for every field configuration. Both $v$ and $W$ have zero ordinary divergence on the open patch, since they are combinations of compact curl adjoints with coefficients independent of the output link. In particular for the open inverse gradient $J=(D_0^*D_0)^\dagger D_0^*$ one has $Jv=JW=0$.

## 3. The contraction

We claim
$$
             D Y'(V)=K(Y,Y')+O_p(g r^{3/2}).                     \tag{6}
$$
First remove the two outside factors $r^2$, accounting for $r^4$ at the end. Differentiate $F_j$ for the second reading. With the frame frozen the differential gives
$$
        (d v)_j+g(dW)_j+O_p(g r^{-3}+g^2 r^{-2})
$$
by (5), locality and the $O_p(g)$ link chords. The first term is **exactly** $\sum_i w_i\Pi_{ji}u$ because the cutoff scalar Green kernel is unchanged on the separations in question and their stencil neighbors.

Next restore the frame at $j$. By [the rooted formula (2)](WILSON_COULOMB_FORCE_SQUARE.md#2-local-estimates-and-the-initial-error) the derivative contributes a bracket with $F_j$ multiplied by $g$, whose parameter before multiplication has leading part
$$
                (J(v+g W))_j-(J(v+g W))_o=0.
$$
Only pointwise action of the derivative on a vector is used here. The remainder of the bracket term including $g$ is at most in fixed moment norms
$$
        C_p g^2 \sum_e [K_2(j,e)+K_2(o,e)]
                               (J_3(e)+g J_2(e))
                     \le C'_p(g^2/r+g^3\log(2S)).
$$
The first convolution is $O(r^{-1})$ by dyadic shells, uniformly in either center. For instance sum $K_2$ on a box of side $t$ at cost $Ct^2$ and use $J_3\le Ct^{-3}$ on a shell of radius $t\ge r$ about $x$, with the same bound for the innermost box at $t=r$. The $J_2$ term costs a constant per shell. Hölder suffices for the random products. All contributions from cutoff derivatives are negligible.

Now average with $w'_j$, contract with $u'$ and restore $r^4$. Using $gr\log(2S)\le C$, the error is bounded by
$$
            C_p\big(gr\log(2r)+g^2r^3\big)\le C'_p g r^{3/2}.
$$
This proves (6), including the case of coincident readings.

## 4. Moment recursion

The bounds on the errors in (4) and (6) are unconditional in every fixed moment norm. To see first that $Y$ is bounded in every such norm, use (4) on one factor of $\mathbb E Y^{2k}$. The divergence gives $(2k-1)\mathbb E[Y^{2k-2}D Y(V)]$. The contraction is bounded by (6) in $L^k$, and the other error is bounded in $L^{2k}$. Thus for $z=\|Y\|_{2k}$ one has $z^{2k}\le C_k(z^{2k-1}+z^{2k-2})$. This gives the claimed bound.

The fields differentiate no exterior coordinates, so the same integration by parts against arbitrary bounded exterior multipliers gives the conditional identity. On one factor of any monomial, (4) and (6) now reduce the conditional expectation to a sum over its partners of the deterministic pairings times the conditional expectations with the pair removed. The error is $O_p(gr^{3/2})$ by conditional Jensen and Hölder, using the unconditional moments just proved. Induction gives (3) by the Gaussian pairing rule. In particular no pointwise bound uniform over arbitrarily fixed exterior configurations is required.

