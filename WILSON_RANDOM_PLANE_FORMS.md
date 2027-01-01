# A random potential estimate on two-dimensional planes

27 December 2026 · Proof for review · [Source of the sub-Gaussian bound](WILSON_MIDPOINT_DOMINATION.md) · [Wilson curvature](WILSON_CURVATURE_FORM_BOUND.md)

## 1. A form inequality for all test vectors at once

On a two-dimensional periodic rectangle of sides at least $\sqrt b$ take a random orthogonal connection $R_{xy}$, transporting real vectors from $y$ to $x$ on unit bonds. Use $b\ge 2$ and a fixed vector dimension $d$. Let $F=(F_{xi})$ be a real field of fixed rank $k$ and $|F_x|\le1$. Suppose conditional on some information $\mathcal Z$ determining $R$, for every real list,
$$
           \mathbb E[e^{\langle a,F\rangle}\mid\mathcal Z]
                   \le e^{C_0\|a\|^2/(2b)}.                          \tag{1}
$$
Let $M_{xi}$ be real symmetric $d\times d$ matrices determined by $\mathcal Z$ with norms at most one. Put $V_x=\sum_i M_{xi}F_{xi}$. No independence between sites is assumed. Write
$$
           \mathcal D_R(f)=\sum_{\langle xy\rangle}
                              |f(x)-R_{xy} f(y)|^2
$$
counting positive bonds once. For every $0<\epsilon\le1$ there exist nonnegative random numbers $W_x$ bounded by a constant, independent of the test vector, such that pathwise
$$
  \boxed{\displaystyle
     \left|\sum_x f(x)^t V_x f(x)\right|
       \le\epsilon \mathcal D_R(f)+\sum_x W_x |f(x)|^2,\qquad
     \mathbb E\!\left[\exp\left(\frac{\epsilon b\, W_x}
                                     {C\log^2(2b)}\right)
                                    \,\middle|\,\mathcal Z\right]\le2 .}       \tag{2}
$$
The constant depends only on $d,k,C_0$. In particular $f$ can be chosen after seeing all random variables. A bilinear expression in two vector fields fits this statement by taking a direct sum and symmetrizing the two off-diagonal blocks.

## 2. Local inverse and a matrix estimate

On a rectangle $B$ with side lengths in $[L,3L]$, $L\ge1$, retain just interior bonds and let $\Delta_{R,B}$ be the positive operator of that form. Put $H=\Delta_{R,B}+L^{-2}I$. Its inverse satisfies
$$
                  \|(H^{-1})_{xx}\|_{\rm op}\le C\log(2L).           \tag{3}
$$
Indeed expand the inverse as a series using diagonal $\deg(x)+L^{-2}$ and orthogonal adjacency. The row norm of diagonal-inverse times adjacency in the site maximum norm is strictly less than one. Each path product has norm one, so the inverse is bounded blockwise by the scalar inverse for trivial transport. For a path of $a$ vertices the free-end Laplacian has orthonormal eigenvectors proportional to $\cos(\pi j(x+1/2)/a)$ for $0\le j<a$, with squared entries at most $2/a$ and eigenvalues $4\sin^2(\pi j/(2a))$. These formulas follow by substitution, with even extension at the ends, and the finite cosine sum. Products give the bound by $C\sum_{0\le i,j\le3L}(1+i^2+j^2)^{-1}\le C'\log(2L)$. This works for one-site intervals as well.

For $V_B$ acting by multiplication, write $T F=H^{-1/2} V_B H^{-1/2}$ as a real linear map to the space of matrices with Hilbert–Schmidt norm. The sum of squared Hilbert–Schmidt norms of its individual coefficient matrices is bounded by
$$
                \|T\|_{\rm HS}^2\le C L^2\log^2(2L).                 \tag{4}
$$
The squared norm for one $M_{xi}$ is
$\operatorname{tr}(M_{xi}(H^{-1})_{xx}M_{xi}(H^{-1})_{xx})$, at most $d\|(H^{-1})_{xx}\|^2$. Use (3) and count.

For any $\mathcal Z$-measurable vector $a$, (1) on both signs gives a conditional sub-Gaussian tail. Integrating it gives $\mathbb E[\exp(b|\langle a,F\rangle|^2/(C\|a\|^2))\mid\mathcal Z]\le2$ when $a\ne0$. Apply this to each nonzero row of $T$ in orthonormal coordinates, then Jensen with the normalized squared row lengths. Since the operator norm is bounded by the Hilbert–Schmidt norm, this yields
$$
    \Pr\big(\|H^{-1/2}V_B H^{-1/2}\|_{\rm op}>\epsilon
                       \mid\mathcal Z\big)
       \le 2\exp\left(-\frac{\epsilon^2 b}{C L^2\log^2(2L)}\right).    \tag{5}
$$
If $T=0$ the assertion is immediate. This argument does not insert a test depending on $F$ into a linear moment bound.

## 3. Paying only for the smallest scale needed at a given site

Let $L_0$ be the largest dyadic integer at most $\sqrt b$. In each circle partition into intervals of lengths from $L_0$ to $2L_0-1$ by adjoining a remainder to the final full interval. Use their products, cutting periodic end bonds if necessary. Make a deterministic tree of subrectangles by halving all intervals with rounding in either direction down to the level with parameter $L=1$. At level $j$ each side lies in $[L,2L]$ for $L=L_0/2^j$ by induction.

Call a rectangle successful when the operator norm of (5) is at most $\epsilon$. Stop at the first successful rectangle on each branch or at $L=1$. On a successful leaf put $W_x=\epsilon/L^2$ throughout it. The matrix criterion gives the claimed form bound on that leaf by testing $H^{1/2}f$. On a failed leaf at $L=1$ put $W_x=\max_{y\in B}\|V_y\|_{\rm op}$, which is bounded by $C(k)$, and use the elementary pointwise estimate. Sum over the disjoint leaves, adding any omitted positive bond terms. This establishes the pathwise assertion in (2).

For the exponential moment fix a single site. Its deterministic ancestral chain has one rectangle per level. Set $s=\epsilon b/\log^2(2b)$. At a successful top leaf $sW_x\le4$. At a successful lower leaf with $sW_x=t_L=\epsilon^2 b/(L^2\log^2(2b))$, its deterministic parent must have failed. Thus by (5) that possibility costs at most $2 e^{-c t_L}$ conditionally. The $t_L$ increase by a factor four with each descent, so summing over $t_L\ge u$ costs at most $C e^{-c'u}$ for $u\ge1$. There is no conditioning on the earlier decisions in (5).

At a failed last leaf, $\|H^{-1/2}\|\le1$ implies $W_x>\epsilon$. Consequently $sW_x\le C b W_x^2$ there. The last deterministic rectangle has at most four sites. Its component tails from (1) give $\Pr(b\max_{y\in B}\|V_y\|^2>u\mid\mathcal Z)\le C e^{-c u}$. Combining all cases gives the required exponential moment by integration and enlarging $C$. This includes arbitrarily small $\epsilon$.

A single scale with a union bound over all boxes would introduce a volume loss. The random subdivision keeps the price local. There is no claim that all leaves in a large volume have comparable size.
