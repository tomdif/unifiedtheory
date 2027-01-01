# The squared corrected force and its coefficient

29 December 2026 · Proof for review · [Construction](WILSON_CORRECTED_FORCE.md) · [Potential moments](WILSON_POTENTIAL_SECOND_MOMENTS.md) · [Result](WILSON_INTERIOR_SECOND_PRICE.md)

## 1. Terms in the expansion

Keep $g=B^{-1}$, $c_0 B^{1/2}\le R\le C_0B^{2/3}$, the hypotheses of [the large patch](WILSON_LARGE_PATCH_TRANSPORT.md#1-scales-and-chart) and the vector $V$ of [the correction](WILSON_CORRECTED_FORCE.md). Denote by $\mathcal E$ any exterior information separated from the patch by at least one layer. Put $Y=\psi\,u\cdot F_f$ and use the same cutoff $\psi$ as before. There exists a uniformly bounded real number $k_u(P,R,r)$ determined solely by the finite stencils, the orientation and the chosen axis such that for each fixed finite $p$,
$$
      \boxed{\displaystyle
        \left\|\mathbb E[(u\cdot F_f)^2\mid\mathcal E]
                           -\tfrac12-g^2 k_u(P,R,r)\right\|_p
                                              \le C_p R^{-4}.}       \tag{1}
$$
The advantage of keeping the linear correction $w=Wa$ in the force vector is that only a **quadratic polynomial** in the link logs enters this coefficient. We work out the terms using the product of unit three-spheres with the round metric. The Wilson price $S$ here is unscaled.

By the conditional square identity, up to $O_p(R^{-4})$ the quantity to expand is
$$
   \mathbb E\!\left[2\langle DY,V\rangle-\nabla^2 S(V,V)
            -g^2\big(2|V|^2+\operatorname{Tr}[(\nabla V)^2]\big)
                                                   \mid\mathcal E\right]. \tag{2}
$$
Use (3)–(4) of [the scalar calculation](WILSON_COMPACT_PLAQUETTE_PREDICTION.md#2-squaring-a-local-adjoint) and square the $L^{2p}$ error in (1) of the correction. The field $F_f$ is measured at the root, where the gauge transformation is identity. As usual the chart cutoff on scalar quantities may be dropped at negligible cost. All linear forms in fields and operators below use the full finite patch, with harmless zero extension of the supported vectors.

## 2. Frozen-frame expansion

At the point of evaluation freeze the gauge transformations. Write $U^C_l=\exp(g a_l)$. On the patch evaluate the following two functionals at $\exp(\tau a)$, using fixed directions in this frame and a real expansion parameter $\tau$.

* $J(\tau)(z)$ is the derivative of $u\cdot\operatorname{Im}U_f$ under left multiplication with link velocities $z$.
* $H(\tau)(z,z)$ is the second derivative of $S$ along the product geodesic with velocities $z$. Polarize for two different directions.

Use Taylor coefficients $J_j,H_j$ at zero, including the usual inverse factorial. The zeroth terms are $J_0(z)=u\cdot(dz)_f$ and $H_0(z,z)=\|dz\|^2$. Both follow by linearizing the ordered products at identity. At first order
$$
      J_1(v)=H_1(v,v)=0,\qquad J_0(w)=H_0(v,w)=0 .
$$
The first two vanish by the real trace with two insertions of the same color and one imaginary increment. The last two vanish by $u\perp w_e$ for every $e$. The gradient in the first term of (2) has scaling $g$ which cancels $B$ in $F_f$. It follows that
$$
 \begin{aligned}
     \langle DY,V\rangle
         &=(d\beta)_f+g^2[J_1(w)+J_2(v)]+O_p(g^3\log(2R)),\\
      \nabla^2 S(V,V)
         &=\|d\beta\|^2+
                g^2[\|d w\|^2+2H_1(v,w)+H_2(v,v)]
                         +O_p(g^3\log(2R)).                       \tag{3}
 \end{aligned}
$$
At a fixed face the Taylor coefficients are homogeneous polynomials in its finitely many $a_l$ of the indicated degree, linear or bilinear in the inserted velocities. After factoring out the two velocity norms the order-three remainder is bounded by a constant times $g^3$ times a sum of cubed local log norms by smoothness on the chart. Lower-order remainders multiplying the additional $g w$ factors obey the corresponding bounds. The velocities need not be independent of the links for these pointwise estimates. Use (5) of the correction, Hölder and bounded face multiplicities to sum. In particular the squared coefficient norms of $w$ sum to $O(\log(2R))$ and the mixed absolute sum of those of $v,w$ is bounded since $K_3 K_2$ is summable.

Define
$$
       \mathcal Q_u(a)=2J_1(w)+2J_2(v)
                     -\|d w\|^2-2H_1(v,w)-H_2(v,v).              \tag{4}
$$
This is quadratic in interior logs with the sum of absolute coefficients bounded by a constant independent of the radii. For $\|d w\|^2$ use $\sum_j H(f,j)^2\le C$ with the logarithmic kernel $H(f,j)$ in (5) of the correction. The other terms use only the fixed target face, the mixed absolute sum just proved, or $\sum_e |v_e|^2$. This is the step where using the zeroth-order curl in place of a bound by a bare link norm is needed.

## 3. The derivative of the vector field

Let $J^{\rm op}=(D_0^*D_0)^\dagger D_0^*$ on the patch and $P_1=1-D_0J^{\rm op}$. In a formula with a link as the first argument of $J^{\rm op}$ use its tail. Define a deterministic operator $\mathcal N$ from link vectors to link vectors by its column at input $j,h$,
$$
  (\mathcal N_{ej})h=
      -[ (J^{\rm op}(e,j)-J^{\rm op}(o,j))h,\ v_e]
      +\tfrac12{\bf1}_{e=j}[v_e,h]
      +(W P_1)_{ej}h .                                             \tag{5}
$$
Here $P_1$ acts colorwise, $[u,v]=2u\times v$ and $W$ is precisely (3) of the correction. Then
$$
         \|\mathcal N\|_{\rm HS}\le C,\qquad
         \|\ \|r(\nabla V)r^{-1}-\mathcal N\|_{\rm HS}\ \|_p
                                           \le C_p g\log(2R).      \tag{6}
$$
The rotations on tangent vectors are block diagonal by link. For the first inequality use the bounded squared rows of $J^{\rm op}$, the square summability of $v$, and $\|P_1\|_{\rm op}\le1$ with the Hilbert–Schmidt bound on $W$. Here are the derivative details for the second.

* Differentiating $r_e^{-1}v_e$ in the direction $r_j^{-1}h$ gives the first term of (5) after rotating the output. In the unscaled derivative the error is bounded in moment norms by $C_p g |v_e|(K_2(e,j)+K_2(o,j))$. Its Hilbert–Schmidt norm costs $O_p(g\sqrt{\log(2R)})$ by squared row sums. This uses the root subtraction from (2) of [the angular frame calculation](WILSON_COULOMB_FORCE_SQUARE.md#2-local-estimates-and-the-initial-error).
* In the basis $hU$ on a sphere, the connection for a fixed component vector $v$ acting in direction $h$ adds $\tfrac12[v,h]$. In fact the ambient derivative is $v h U$ and tangent projection removes the real part. This gives the second term. The additional connection and frame derivatives on $g w$ together cost $O_p(g\sqrt{\log(2R)})$ by (6) of the correction and $\sum_j K_3(e,j)^2\le C$.
* Differentiating $g Wa$ gives $W$ applied to the **scaled** derivative of $a$. Thus the leading part is $W P_1$ with the stated rotating input convention. For a fixed log $l$ its scaled derivative error row has squared-sum norm $O_p(g)$ by (4) of the correction, including the root term. At each output $e$, sum those row norms against the absolute coefficients of $w_e$. This costs $C_p g K_2(f,e)$, with squared sum $O(g^2\log(2R))$ for the deterministic bounds. All cutoff derivatives again contribute negligible errors.

These row estimates use Minkowski in $L^{p/2}$ for $p\ge2$, with smaller orders following by monotonicity. This proves (6). Trace of the square is unchanged by the common orthogonal change of basis. By Hilbert–Schmidt Cauchy–Schwarz and (6),
$$
      2|V|^2+\operatorname{Tr}[(\nabla V)^2]
          =2\|v\|^2+\operatorname{Tr}(\mathcal N^2)
                                         +O_p(g\log(2R)).          \tag{7}
$$
We use the trace of the square even for a nonsymmetric derivative.

## 4. Taking the conditional expectation

Define a linear functional $\mathcal C$ on quadratic polynomials by substituting
$a_l^\alpha a_{l'}^\delta\mapsto{\bf1}_{\alpha=\delta} C_{ll'}$ with the finite kernels in [the potential comparison (5)](WILSON_POTENTIAL_SECOND_MOMENTS.md#3-squaring-a-deterministic-kernel). Choose all small stencils once for every required interior link. Their admissible margins follow from the fixed room around the central stencils. By that comparison and the absolute coefficient bound,
$$
                \mathbb E[\mathcal Q_u(a)\mid\mathcal E]
                        =\mathcal C(\mathcal Q_u)+O_p(R^{-1}).
$$
Put
$$
          k_u(P,R,r)=\mathcal C(\mathcal Q_u)-2\|v\|^2
                                               -\operatorname{Tr}(\mathcal N^2).
$$
This number is bounded uniformly and independent of $B$ when the patch and stencils are fixed. In (2), the zeroth term $2(d\beta)_f-\|d\beta\|^2$ differs from $1/2$ by $O(R^{-4})$ by [the projection identity](WILSON_COMPACT_PLAQUETTE_PREDICTION.md#4-projection-and-normalization). The errors left from (3) and (7) and the potential comparison are bounded by
$$
          C_p\big(g^3\log(2R)+g^2/R\big)\le C'_p R^{-4}
$$
since $R\le C_0 B^{2/3}$. This proves (1).
