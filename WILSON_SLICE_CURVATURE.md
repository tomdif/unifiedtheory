# Moments of transported Wilson curvature in one slice

25 December 2026 AST · Proof for review · [Second-moment method](WILSON_SPREAD_RECTANGLES.md#2-a-gaussian-inequality-including-higher-derivatives) · [Variable coefficients](WILSON_SEAM_WINDINGS.md#2-a-spatial-one-tick-bound-without-any-period-factor)

## 1. Two estimates

Use the four-dimensional $SU(2)$ Wilson law on a finite torus with probability Haar and weight $\exp(\sum_p b_p\operatorname{Re}U_p)$, using unit quaternions. The coefficients are nonnegative and translation invariant in one spatial direction of period at least two. The other directions and coefficients can be inhomogeneous. Gauge all links in this direction on one tick to identity. Denote the resulting transverse slices by $X,Y$, in their common frame. We only read transverse slots with crossing coefficient $b>0$.

For every fixed $1\le p<\infty$ the following estimates are uniform in the data. Constants may depend on a fixed upper bound $h$ for multiplicity of a link in **each** word.

* A product $D$ of at most $R\ge1$ transverse links or their inverses satisfies
$$
                     \|D(X)-D(Y)\|_p\le C_{p,h}\sqrt{R/b}.          \tag{1}
$$
  For a path this is a bent strip one step wide. The case $p=2$ is included in [the earlier bound](WILSON_SPREAD_RECTANGLES.md#3-two-estimates-on-thin-and-wide-strips).
* For distinct slots $e$, choose a path $B_e$ of length at most $R$ in the first slice from a common root to the tail of $e$. Write $B_e$ also for its product. No restriction is needed on overlap of **different** paths. For real deterministic weights $a_e$ set
$$
       Z_e=\sqrt b\,\operatorname{Im}
           [B_e(X)Y_e X_e^{-1} B_e(X)^{-1}].
$$
  Then
$$
     \boxed{\displaystyle
       \left\|\sum_e a_e Z_e\right\|_p
          \le C_{p,h}\big(\|a\|_{\ell^2}+\sqrt{R/b}\,\|a\|_{\ell^1}\big).}    \tag{2}
$$
  Orientation can be chosen separately by signs and by using the chosen oriented slot for each unoriented link. In the original variables the plaquette first traverses the marked step, then the translated transverse link, then returns along the step at its other end and the transverse link in the first slice. The norm is gauge invariant.

Both bounds apply in particular with arbitrarily weakened temporal steps, even at coefficient zero, provided the paths and tested slots use strong crossings in this spatial transfer. For an average over $O(r^3)$ transverse slots with weights $O(r^{-3})$ and paths of length $O(r)$, (2) gives $O_p(r^{-3/2}+\sqrt{r/b})$ in the indicated moment norms. The rotations here depend on the very field being averaged.

## 2. A sign in the even moments of a kernel

The law of the two slices has density of the form
$$
         H(X,Y) G_b(X,Y),\qquad
         G_b(X,Y)=\exp(-b|X-Y|^2/2)
$$
up to normalization, with the difference restricted to the tested slots including those used in the paths. $H$ is both nonnegative and a positive semidefinite kernel. To see this use [one unprojected step and all other steps projected](WILSON_SEAM_WINDINGS.md#2-a-spatial-one-tick-bound-without-any-period-factor). The common transverse half weight times the positive transfer to the power period minus one times that half weight is positive semidefinite. Multiply by the remaining unused positive Gaussian kernels by the Gram product rule. Slots of coefficient zero have constant crossing kernel.

Use the coherent vectors $u_X$ of [the Gaussian proof](WILSON_SPREAD_RECTANGLES.md#2-a-gaussian-inequality-including-higher-derivatives) so $\langle u_X,u_Y\rangle=G_b(X,Y)$, $A_i u_X=X_i u_X$ and $[A_i,A_j^*]=\delta_{ij}/b$. Here $i$ indexes slot and real coordinate together. Given a real polynomial $F(X,Y)$, replace each monomial $X^\alpha Y^\beta$ by $(A^*)^\alpha A^\beta$, giving the operator $L_F$. Its kernel between coherent vectors is $F(X,Y)G_b(X,Y)$. Integrating against $H$ gives
$$
                \mathbb E F=\langle v,L_F v\rangle/\|v\|^2
$$
where $H(X,Y)=\langle h_X,h_Y\rangle$ and $v=\int u_X\otimes h_X\,dX$, with identity on the second factor understood. One may take a continuous Gram representation from the kernel itself. All polynomial words used here act on these vectors with absolutely summable norm bounds from the factorial tails, uniformly on each finite product of spheres.

Assume $F(Y,X)=-F(X,Y)$, so $L_F$ is formally skew-adjoint. Take $m$ a positive **odd** integer and $k=2m$. Normal ordering gives
$$
 0\ge -\|L_F^m v\|^2/\|v\|^2
        =\mathbb E F^k+\sum_{\mathcal C\ne\varnothing}
                                    \mathbb E D_{\mathcal C}(X,Y).       \tag{3}
$$
In each further term one or more pairs contract. A contraction joins a $Y$ derivative in an earlier copy to an $X$ derivative in a later copy, sums their common coordinate index and contributes $1/b$. Distinct occurrences within a monomial must be used. The equality follows by moving lowering factors to the right successively, taking either the commuting term or the commutator at each interchange. Equivalently, sum ordered lists of $j$ such derivative pairs with coefficient $1/(j!\,b^j)$, on $k$ copies with separate variables, and identify variables after differentiation. For example, multiplication of two normally ordered symbols uses the exponential of $\partial_Y\cdot\partial_{X'}/b$. Applying this successively to each next factor gives the list formula by the product rule.

In the bounds below we can discard $1/j!$. Vertices incident to no pair remain the **whole** polynomial $F$ even when its definition includes cancellations. For fixed $k$ the number of pair endpoint choices costs at most $(k^2)^j$ before choosing coordinate indices. All sums are finite for each instance.

## 3. Strip moments

Apply (3) to a real component of $F=D(X)-D(Y)$. Write $M=\|F\|_k$. For a pattern with $j$ pairs and $s$ touched vertices, $2\le s\le2j$, choose the $X$ or $Y$ word at each touched vertex. Each pair has at most $4R$ possible common indices. Each specified derivative in a quaternion product has at most $h$ choices of slot occurrence, and replacing a slot by a coordinate unit or its conjugate preserves unit norm. Thus all absolute contributions with these counts are bounded by
$$
                      (C_{k,h} R/b)^j M^{k-s}.
$$
This includes the integral of the untouched factors by Hölder. For $C_{k,h}R/b\le1/2$, sum starting at $j\ge s/2$. By (3),
$$
                  M^k\le C'_{k,h}\sum_{s=2}^k(R/b)^{s/2}M^{k-s}.
$$
If $M>\sqrt{R/b}$, division gives $M^2\le C''_{k,h} R/b$. For larger $R/b$ use the bound two. Summing over the four components and choosing $k\ge p$ proves (1). In particular $\sqrt b\,|Y_e-X_e|$ has bounded moments of every fixed order.

## 4. The moving color frame

Fix an imaginary coordinate unit $u$. A component of $Z_e$ is
$$
   \sqrt b\, v_e(X)\cdot (Y_e-X_e),\qquad
       v_e(X)=B_e(X)^{-1}u B_e(X)X_e .
$$
Each $v_e$ has length one on the product of spheres. Its polynomial uses quaternion conjugation for inverses and has length at most $2R+1$ and multiplicity at most $2h+1$. Take $h\ge1$. By (1) and Hölder the sum of interest differs in $L^p$ by at most $C_{p,h}\sqrt{R/b}\|a\|_1$ from
$$
  F(X,Y)=\frac{\sqrt b}{2}\sum_e a_e
        [v_e(X)+v_e(Y)]\cdot (Y_e-X_e).
$$
This symbol is skew, so we can apply (3) again. We give the counting details because estimating derivatives by the full word length at every pair would lose the square sum.

For each touched vertex first expand over its label $e$, its component and the choice of frame. Call $Y_e-X_e$ its difference factor. Each derivative hits the frame or the difference. If the latter is untouched, the normalized difference $\sqrt b(Y_e-X_e)$ has bounded $k$-th moment. If hit, it is hit exactly once in a nonzero contribution and costs $\sqrt b$. The following costs include the pair's $1/b$ but omit constants per vertex and pair.

| Pair endpoints | Cost |
|---|---|
| Two differences | The labels must agree and the two factors $\sqrt b$ cancel the denominator. Sum their weights at cost $\|a\|_2^2$. |
| One difference | The index is fixed up to the component. The cost is $b^{-1/2}$. |
| Two frames | For given labels the common index has at most $4(2R+1)$ choices. The cost is $R/b$ up to a constant. |

A difference-to-difference pair uses two labels exclusively for that equality since each difference can be hit at most once. The same vertices may have frame hits. The frame bounds in the other rows hold **uniformly for all fixed labels**, so those hits do not disturb the square sum. Every remaining label costs $\|a\|_1$. Derivatives of each frame have the same multiplicity bound as in §3 with $2h+1$. Moment estimates for all remaining differences and all untouched copies of $F$ hold jointly by Hölder, since at most $k$ factors need moments.

Write $\lambda=\sqrt{R/b}$, $B=\|a\|_2+\lambda\|a\|_1$ and $M=\|F\|_k$. If $j_2,j_1,j_0$ count the three rows in order, $j=j_2+j_1+j_0$, their combined bound up to $C_{k,h}^j$ is
$$
  M^{k-s} \|a\|_2^{2j_2}\|a\|_1^{s-2j_2}
          b^{-j_1/2}\lambda^{2j_0}.
$$
There is one counting subtlety. A pair hitting one difference and one frame can be the only incidence at **both** endpoints. To pay a full $\lambda$ per endpoint, keep the label restriction at such hits as detailed next.

Orient each one-difference pair from its difference end to its frame end. For any fixed label at the head there are at most $2R+1$ possible labels at the tail, so summing a tail costs at most $\sqrt{2R+1}\|a\|_2$ before multiplying by $b^{-1/2}$. Every vertex has at most one outgoing arrow. Vertices of the two-difference pairs have none. The frame-to-frame bounds have already been made uniform in the labels, so the arrows can be summed as follows.

* Repeatedly sum any arrow tail with no incoming arrows, keeping its head fixed. This costs at most $C\lambda\|a\|_2\le C\lambda B$ per removed vertex with its outgoing pair.
* Remaining directed cycles pay at most $b^{-1/2}\|a\|_1\le B$ per cycle vertex, using no restriction on their labels. Indeed any remaining vertex with outgoing arrows has an incoming one, so by counting arrows their heads are exactly those vertices, each with one incoming arrow.
* For a vertex with no outgoing arrow that belongs to no two-difference pair, pay $\|a\|_1$. Each such vertex must have been a head of a removed arrow or an endpoint of a frame-to-frame pair. Thus it can be assigned one of the spare factors $\lambda$ from the removed arrows or the two per frame-to-frame pair. Distinct such vertices can use distinct factors because an arrow has one head and the frame pairs have two endpoints.

Consequently one gets $C_{k,h}^j M^{k-s} B^s$ for $\lambda\le1$. There are at most $k$ pairs hitting differences, and at most $k$ spare factors are ever needed, so the bound also retains at least $\max(0,2j-3k)$ extra powers of $\lambda$. This gives a convergent uniform sum for sufficiently small $\lambda$ depending only on $k,h$. By (3),
$$
                  M^k\le C'_{k,h}\sum_{s=2}^k B^s M^{k-s}
                    \quad\Longrightarrow\quad M\le C''_{k,h} B .
$$
If $\lambda$ is larger, use the single-slot bound and the triangle inequality. Taking $k\ge p$ proves (2).

## 5. Averaging four coordinates

Here is a convenient application on a patch avoiding weak temporal bonds. Give the patch a coordinate tree rooted at the origin. Paths go in coordinate order, taking either sign as needed. For the $(\mu,\nu)$ plaquette array choose the spatial axis $\mu$ **first**, and transport each plaquette to the root along this tree. For each fixed $\mu$ layer all the paths have a common initial segment, hence a common rotation that does not change the norm of that layer's sum. The remaining paths are transverse and (2) applies, even if a path uses the tested slot.

Let $Z(x)$ denote the resulting scaled imaginary curvature. For weights supported in a box of radius $C r$ and bounded by $C r^{-4}$, the layer estimate and triangle over the $O(r)$ layers give
$$
                  \left\|\sum_x w_x Z(x)\right\|_p
                       \le C_p\big(r^{-3/2}+\sqrt{r/b}\big).         \tag{4}
$$
The coefficient in the bound may depend on the fixed geometric constants. This also holds on a half box, or after reflecting spatial face components evenly across its boundary, by collecting the weights. Any two spatial plaquette orientations in three spatial dimensions have a common axis, so (4) can be used on both in a **single** tree. This estimate has no mixing assumption on the four-dimensional law.
