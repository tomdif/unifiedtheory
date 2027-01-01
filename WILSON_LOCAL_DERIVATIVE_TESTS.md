# Local tests of configuration derivatives by transported differences

27 December 2026 (New York) · Proof for review · [Integrated conventions](WILSON_INTEGRATED_BOCHNER.md) · [Evaluation of the pairing](WILSON_TRANSVERSE_BOCHNER_PAIRING.md)

## 1. A centered finite filter

Use the sequences and bounds of [the integrated Bochner form](WILSON_INTEGRATED_BOCHNER.md), in four dimensions only. Specify real, finite coefficients $t_{ijk}(r)$ for $i,j,k\in\{1,\ldots,4\}$ and $r\in\mathbb Z^4$, with
$$
                           \sum_r t_{ijk}(r)=0 .                       \tag{1}
$$
Use the convention $(t u)_i(x)=\sum_{j,k,r}t_{ijk}(r)u_{jk}(x-r)$, with multiplier $\sum_r t_{ijk}(r)e^{-ip\cdot r}$. Fix an ordinary lattice path from $y$ to $y+r$ for each $r$, by translation, of fixed finite length. Let $P_r(y)$ be its quaternion product, transporting colors back to $y$. Define a matrix $\mathcal T_b(f)$ from link variations to link variations. For a single input link $(y,j)$ with color velocity $a$ it gives at $(y+r,i)$
$$
                \sum_k t_{ijk}(r)
                           \operatorname{Ad}_{P_r(y)^{-1}}
                                            (a\times f_k(y)).         \tag{2}
$$
Add over inputs. The matrix is gauge covariant between the two link frames. The path can pass through the differentiated link. There is no differentiation of a gauge choice in (2).

In any chosen common frame on the surrounding region, including the regular gauge, write
$$
            \Sigma_j(y)= h\,\partial_{y,j}(b S_4)
$$
as a three-vector in the frame at $y$, where the derivative is the ordinary one-link left multiplication derivative with all other coordinates fixed. Under a gauge transformation this vector rotates at $y$ because the action is invariant. Define
$$
          \widetilde f_i(y,r)=\operatorname{Ad}_{P_r(y)} f_i(y+r).
$$
For $a$ a fixed input velocity let $w_{rj}(y,a)$ be the imaginary quaternion $(\partial_{y,j,a}P_r(y))P_r(y)^{-1}$. It is linear in $a$ with norm at most the path length times $|a|$. Write $E_c$, $1\le c\le3$, for an orthonormal color basis.

## 2. Exact integration by parts with a small remainder

For $N=\nabla^{\rm conf} f$ one has
$$
 \begin{aligned}
   \mathbb E\langle N,\mathcal T_b(f)\rangle_{\rm HS}
    =m^{-4}\mathbb E\sum_{y,i,j,k,r}t_{ijk}(r)\bigg[
      &\frac{\widetilde f_i(y,r)-f_i(y)}h\cdot
                                 (\Sigma_j(y)\times f_k(y))\\
      &-\sum_c \big(2 w_{rj}(y,E_c)\times \widetilde f_i(y,r)
             +{\bf1}_{r=0,\ i=j} E_c\times f_i(y)\big)
                          \cdot(E_c\times f_k(y))\bigg]+o(1).
                                                                         \tag{3}
 \end{aligned}
$$
Use the empty path for $r=0$. For the proof first stay in the original link frames. Differentiation of the transported output in direction $(y,j,E_c)$ adds $2 w_{rj}\times\widetilde f_i$ to its transported ordinary derivative. The connection term from the covariant derivative of $f$ gives the second subtraction with the indicator. In the remaining ordinary derivative we can replace $\widetilde f_i$ by $\widetilde f_i-f_i(y)$ thanks to (1), including when the original output is zero by support. Integrate that derivative by parts against $e^{-bS_4}$ and probability Haar. This gives the first line of (3) and one other term where the derivative hits $f_k(y)$.

The other term is bounded in expectation by $C_t h$ by Cauchy. Indeed the mean squared norm of each transported increment is $O_t(h^2)$ by [the estimate (4)](WILSON_INTEGRATED_BOCHNER.md#2-normalization-and-a-hypothesis-on-concentration). The indicated ordinary derivative list has bounded mean squared norm since $N$ does and the connection adds at most a constant times $\|f\|$. This proves (3). The color sum makes the identity independent of the choice of orthonormal basis at each input. In particular the expression after integration may be evaluated in a sample-dependent common gauge. For the path derivative in that expression one transforms the velocity along with the links, using fixed rotations for the derivative itself. No derivative of those rotations occurs.

## 3. Estimates for passage to the common gauge

On the exceptional event $\mathscr G^c$ of [the integrated estimate](WILSON_INTEGRATED_BOCHNER.md#2-normalization-and-a-hypothesis-on-concentration), the first line of (3) in absolute value after summation is at most $C_t h^{-2}\|f\|^2$, using the trivial score bound $C/h$ and orthogonal transports. The second line is bounded by $C_t\|f\|^2$. Thus the exceptional contribution to (3) vanishes by (3) of the integrated estimate and $\Pr(\mathscr G^c)=O(h^{20})$. In the remaining calculations restrict to $\mathscr G$ **after** the integration by parts.

In the regular gauge let $\mathcal X_*$ stand for a fixed enlarged sum of nearby absolute values of $X$. Then
$$
 \begin{aligned}
       \Sigma&=d_1^* d_1 X+O(h\mathcal X_*^2),\\
       (\widetilde f_i(y,r)-f_i(y))/h
          &=(f_i(y+r)-f_i(y))/h
                   +2 X[y,r]\times f_i(y)+ e_{i,r}(y),\\
       |e_{i,r}(y)|
          &\le C_t h\big[\mathcal X_*^2|f_i(y)|
                  +\mathcal X_* |(f_i(y+r)-f_i(y))/h|\big],\\
       w_{rj}(y,a)&=n_{rj} a+O_t(h\mathcal X_* |a|).
 \end{aligned}                                                        \tag{4}
$$
Here $X[y,r]$ is the signed ordinary sum of $X$ along the path, and $n_{rj}$ the signed number of traversals of the very link $(y,j)$ in that path. The score formula follows by Taylor expansion in the bounded neighborhood of one link. The first derivative of the price at identity vanishes and its ordinary Hessian there is $d_1^*d_1$ by the flat curl formula. In the positive-real chart the linear coordinate is $hX$ and the quadratic remainder is bounded by $C h^2\mathcal X_*^2$ before multiplying by $h^{-1}$. The remaining expansions follow by multiplying the finite quaternion words, retaining all first-order terms for the transport and just the constant part of its derivative.

To control the remainders in (3), the empirical quantities $\|h\mathcal X_*\|_\infty$ on $\mathscr G$ are bounded and tend to zero in probability. The unshifted and translated values of $f$ have the [interpolation bound (3)](WILSON_HORIZONTAL_SPECTRUM.md#3-uniform-integrability-of-local-eigenvalue-counts) in the following useful form, with $A$ as in the integrated estimate,
$$
          \|\mathcal X_* |f|\|_2
              \le C_t A\|f\|^{7/8}(\|q\|+\|f\|)^{1/8} .               \tag{5}
$$
The right side is bounded in $L^3$ of the randomness on $\mathscr G$. Indeed $1/64+(7/8)/4+(1/8)/2<1/3$, and all three input moments are bounded there. The scaled ordinary increments of $f$ have bounded mean squared norms there by telescoping $q$. It follows by Hölder that products of these increment norms with (5), or squares of (5), are uniformly integrable. Substituting (4) into (3) costs $o(1)$, since the error terms after site summation are bounded by these products times $C_t\|h\mathcal X_*\|_\infty$, or by a vanishing multiple in expectation of the squared field norm. In the second line of (3) the transported value can also be replaced by $f_i(y)$ by the increment estimate and Cauchy.
