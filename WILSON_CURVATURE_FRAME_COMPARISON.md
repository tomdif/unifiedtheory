# Comparing smoothed curvatures in overlapping Wilson gauges

29 December 2026 · Proof for review · [Separated plaquettes](WILSON_NEUTRAL_PAIR_WINDOW.md) · [Linear measurements](WILSON_SMOOTH_WINDOW_WARD.md) · [One patch](WILSON_LARGE_PATCH_TRANSPORT.md)

## 1. Statement

Work with $SU(2)$ and the Wilson law of [the large patch estimate](WILSON_LARGE_PATCH_TRANSPORT.md#1-scales-and-chart). Set
$$
       B=\sqrt b,\quad g=B^{-1},\quad S=\lfloor B^{2/3}\rfloor.
$$
Take even periods at least $C_* S\log(2b)$. Constants in the period and patch margins can be increased by fixed factors. Let $1\le r\le S$. Use two small Coulomb sections, one on a cube of side comparable to $r$, the other on a cube of side comparable to $S$. An interior list of faces $i$ lies in an $O(r)$ box with room for fixed fractional $r$-stencils in both cubes. Let $x$ be a vertex in their common interior with paths to the face bases in this intersection, made of a bounded number of straight segments with lengths $O(r)$. Root both sections at $x$. Write $F_i^a,F_i^b$ for $\sqrt b\operatorname{Im}U_i$ in the two sections. Also allow $F_i^b$ to be the raw face transported to $x$ on such deterministic paths along the original links. For any deterministic list $|w_i|\le C r^{-4}$,
$$
   \boxed{\displaystyle
      \left\|r^2\sum_i w_i(F_i^a-F_i^b)\right\|_p
                          \le C_p g r^{3/2}.}                      \tag{1}
$$
The same comparison with the raw transported vector works starting from the larger section. All $p$ here and below are fixed and finite. In particular (1) allows comparison of the **squared norms** when the roots originally differ, by constant conjugation before applying it. There is no estimate of the pointwise difference between differently rooted vectors implicit in that assertion.

The small sections, including their derivative formulas and cutoff conventions, apply also to the smaller sides. The size requirements in [§1 of the large patch proof](WILSON_LARGE_PATCH_TRANSPORT.md#1-scales-and-chart) are upper bounds on the side and a lower bound on the periods. For bounded sides use the same construction with boundedly many coordinates. Equivalently a tree gauge gives the initial small chart there by the plaquette moments and the ordinary implicit function theorem at the identity gives the Coulomb transformation, since the rooted gradient has trivial kernel. On a bad event take zero for a chart reading. We use the nested cutoffs there throughout with errors negligible to every power of $B$.

## 2. Differentiating the change of frame

Write $F_i$ in one section. The other reading is $P_i F_i$ with $P_i$ an orthogonal matrix. For a second section its matrix is $r_i' r_i^{-1}$ in the notation of the [rooted derivatives (2)](WILSON_COULOMB_FORCE_SQUARE.md#2-local-estimates-and-the-initial-error). For raw transport it is the path rotation in the first section. Put $H_i=1-P_i$. Write $K_k(y,e)=(1+|y-e|_\infty)^{-k}$ at cell bases. For a link $e$ in the first section use the derivative $D_e=g\nabla_e$ in moving input $r_e^{-1}u$ for a fixed color unit $u$. Then
$$
 \begin{aligned}
       H_i&=O_p(gr),\\
       D_{e,r_e^{-1}u} H_i
          &=g c_{ie}\operatorname{ad}_u+
                 O_p(g^2[r l_i(e)+K_2(i,e)+K_2(x,e)]),\\
       |c_{ie}|&\le C l_i(e),\qquad
        l_i(e)=m_i(e)+K_3(i,e)+K_3(x,e),                            \tag{2}
 \end{aligned}
$$
where $m_i$ counts appearances on the path in the raw case and is zero in the other case. For the section comparison take the smaller section first with the needed stencil neighborhood in the intersection.

Indeed a path in either frame differs from identity by $O_p(gr)$ by adding the individual chord bounds. The two products express $P_i$ in the two-section case since both transformations are identity at $x$. The same argument gives $r_e' r_e^{-1}=1+O_p(gr)$ at any input used below. For this comparison the inputs are in an $O(r)$ neighborhood in the intersection of the two boxes. Differentiate the two endpoint rotations using the rooted derivative formula, with leading infinitesimal parameters scalar multiples of $u$ after replacing $r_e' r_e^{-1}$ by identity. Both leading kernels are bounded by the indicated $K_3$ sums. Their errors before the outer $g$ are $O_p(g K_2)$ at the two endpoints. For a raw path first differentiate its product with the gauge frozen. Each insertion at identity gives the signed bracket, and replacing the other factors by identity costs $O_p(gr)$ per insertion before the outer $g$. Restoring the gauge contributes only at the endpoints. This proves (2). The separate $K_2$ terms permit an arbitrarily large ratio of the patch sides.

## 3. The summed error

It suffices to treat $r$ larger than a fixed constant by the first line of (2). Choose a dyadic $s$ comparable to $\min(r,\sqrt B)$, small enough for the interior margins. At each face in the first section use
$$
          F_i=\delta(\beta_{i,s}r_{\cdot})+O_p(g+r^{-2}),\qquad
                         \beta_{i,s}=d^*G_s(\cdot-i).               \tag{3}
$$
Here $\delta$ is the adjoint of $D$ with the Wilson weight, and a component $u$ uses direction $\beta_{i,s}(e)r_e^{-1}u$ with a smooth cutoff. The compact scalar Green kernel $G_s$ has the source orientation. This is the [compact force bound](WILSON_COULOMB_FORCE_SQUARE.md#1-a-single-linear-vector-suffices) localized as in [the large patch proof (3)](WILSON_LARGE_PATCH_TRANSPORT.md#1-scales-and-chart). For use in a larger section at $s\ll \sqrt B$ the following checks suffice. In the proof of the compact bound all sums over derivative inputs are restricted to an $O(s)$ box. The derivative of the potential uses the local logarithm [in (4) here](WILSON_CORRECTED_FORCE.md#1-target-and-construction), or one may keep $\log(2S)$ since $g s\log^2(2S)$ is bounded. The initial error $O_p(s^{-1}+gs)$ is $O_p(s^{-1})$. The mean transport proof there only sums the derivative loads over the same input box, and the norm of the transported vector is independent of the rooting. Its change of frame costs $O_p(g)$ as there. The quadratic sum uses only the same restricted inputs and the logarithmic loss just bounded. Thus $O_p(s^{-2})$ in (3) is uniform.

For a component $Z$ of $\sum w_i H_i F_i$, write $z=\|Z\|_{2k}$. Integrate by parts on one $F_i$ in its $2k$-th moment. The residual of (3) costs at most $C_k(g^2r+g/r)z^{2k-1}$. When the derivative lands on the same $H_i$, the leading matrix acts on $u$ itself and vanishes. The error then costs $C_k g^2r z^{2k-1}$, since
$$
   \sum_e|\beta_{i,s}(e)|[l_i(e)+K_2(i,e)+K_2(x,e)]\le C .
$$
Use $|\beta_{i,s}|\le C K_3(i,e)$, the sum along a line and the bounded convolution of $K_3$ and $K_2$ in four dimensions.

On the union $A$ of the input boxes, (2) and the rooted derivative of $F$ give
$$
     \sum_{e\in A}\|D_e Z\|_p\le C_p gr,\qquad
     \sup_{e\in A}\sum_i |w_i|\,|\beta_{i,s}(e)|\,\|H_i\|_p
                               \le C_p gr\,r^{-4}s .
$$
In the first bound the $K_3,K_2$ sums are $O(r),O(r^2)$ and the direct face derivative has bounded local multiplicity. The second uses the sum of $K_3$ to radius $O(s)$. Thus Hölder bounds the partner cost by $C_k g^2 r^{-1}z^{2k-2}$. Derivatives on the cutoffs are negligible. Taking roots in this moment inequality gives
$$
                     z\le C_k(g^2r+g/\sqrt r).
$$
Since $g r^{3/2}\le 1$, multiplication by $r^2$ proves (1).

