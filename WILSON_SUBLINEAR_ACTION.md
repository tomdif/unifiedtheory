# Predicting a Wilson face energy below side $\sqrt b$ by any fixed power

29 December 2026 · Proof for review · [Overview](WILSON_SUBLINEAR_WINDOW.md) · [Force](WILSON_COMPARABLE_FORCE.md) · [Centered products](WILSON_SUBLINEAR_PRODUCTS.md)

## 1. Statement

Use the ordinary four-dimensional isotropic $SU(2)$ Wilson probability as in [the setup](WILSON_SIGNED_PATCH_ROWS.md#1-setup). Fix $0<\sigma<1/4$ and use $B=\sqrt b$, $g=B^{-1}$ and $\ell=\log(2B)$. Put $X_f=b(1-\operatorname{Re}U_f)$ for one face. In an infinite-lattice periodic Gibbs state, or in a periodic rectangle with all periods even and at least $C_* R\log(2b)$, for information $\mathcal E$ supported on links beyond distance $C_1 R$ from $f$ we have
$$
  \boxed{\displaystyle
  \left\|\mathbb E[X_f\mid\mathcal E]-\tfrac34-c_2/b\right\|_p
            \le C_p R^{-4},\qquad 1\le R\le C B^{1-\sigma}.}        \tag{1}
$$
Here $c_2$ is the second coefficient of [the earlier estimate](WILSON_INTERIOR_SECOND_PRICE.md#1-result). For $c\sqrt B\le R\le C B^{1-\sigma}$ let $T_{f,R}=\sum_j\phi_R(j-f)F_j$ be the terminal row in the rooted section of a fixed multiple of $R$, and set $L_{f,R}=|T_{f,R}|^2/2$ with chart cutoff. We also have
$$
 \boxed{\displaystyle
    \mathbb E[X_f^\circ-L_{f,R}^\circ\mid\mathcal E]
                    =O_{p,\ell}(g R^{-3}),\qquad
    \|L_{f,R}\|_p\le C_p R^{-4}.}                                   \tag{2}
$$
The circle means subtraction of the ordinary mean. Constants including those for the margins may depend on $\sigma$. Logarithmic allowances in (2) still give relative error tending to zero because $gR\ell^C=o(1)$ for every fixed $C$. At smaller radii one may use [the short centered replacement](WILSON_NEUTRAL_REPLACEMENT.md#1-a-centered-estimate).

## 2. Conditional square of a curvature

Take the large range in (2), $L\asymp R$, and working cube $P$ rooted at the base of $f$. Choose fixed fractional interior margins for all stencils in [the comparable force](WILSON_COMPARABLE_FORCE.md#1-formula) and [the log products](WILSON_INTERIOR_LOG_SQUARE.md#1-estimate). For unit color $u$ let $Y=u\cdot F_f$, $V=r^{-1}(v+g w)$ be the corresponding corrected field as there. Include smooth cutoffs as usual. The [adjoint square formula](WILSON_COMPACT_PLAQUETTE_PREDICTION.md#2-squaring-a-local-adjoint) is
$$
 \begin{aligned}
 \mathbb E[Y^2\mid\mathcal E]
   =\mathbb E\left[2D Y(V)-\nabla^2\mathcal S(V,V)-
     g^2\big(2|V|^2+\operatorname{Tr}[(\nabla V)^2]\big)
                          +(Y-\delta V)^2\mid\mathcal E\right],
 \end{aligned}                                                       \tag{3}
$$
where $\mathcal S$ is the unscaled action. The adjoint uses only the interior velocities.

By [the final consequence of the finite iteration](WILSON_SMOOTHED_PATCH_BOUNDS.md#4-finite-iteration) the last square equals $(u\cdot T_{f,R})^2$ up to $O_{p,\ell}(gR^{-3}+g^2 R^{-2})$. By [the improved gauge derivative (3)](WILSON_EXTENDED_GAUGE_DERIVATIVE.md#2-trace-in-the-squared-force) the trace and metric terms, including their multiplier, have conditional mean
$$
            -g^2\left(2\|v\|^2+\operatorname{Tr}(\mathcal N^2)\right)
                       +O_{p,\ell}(g^3/R+g^4).
$$
All these errors are $O_{p,\ell}(g R^{-3})$ because $g R\le C$.

For the two frozen terms use [the cubic polynomial expansion](WILSON_WIDE_FORCE_SQUARE.md#2-frozen-frame). Its coefficient estimates require only the $K_3$ bound on $v$, $K_2$ on the absolute coefficients of $w$, and $C\log(2+|f-j|)K_3(f,j)$ on those of $dw$. The last bound follows from $K_3*K_4$ by splitting at half the separation, valid for the present radii. Thus before conditioning we get
$$
 2D Y(V)-\nabla^2\mathcal S(V,V)
  =2(d\beta_{f,R})_f-\|d\beta_{f,R}\|^2
               +g^2\mathcal Q_u(a)+g^3\mathcal P_3(a)+O_{p,\ell}(g^4).
$$
The quadratic polynomial has bounded absolute coefficient sum and the cubic one at most $C\ell$. Their inputs are interior. The first-order terms vanish by the repeated color and the perpendicularity of $w$. By [the conditional log products (1)](WILSON_INTERIOR_LOG_SQUARE.md#1-estimate), the conditional means of these polynomials are $\mathcal C(\mathcal Q_u)+O_{p,\ell}(R^{-2})$ and $O_{p,\ell}(R^{-1})$ respectively. Here $\mathcal C$ contracts a pair of log components using ${\bf1}_{\alpha=\gamma} C_{ll'}$. The resulting errors in (3) are therefore $O_{p,\ell}(g R^{-3})$.

In total, with the same deterministic operator $\mathcal N$ as in the gauge derivative calculation,
$$
 \begin{aligned}
 \mathbb E[Y^2-(u\cdot T_{f,R})^2\mid\mathcal E]
   &=2(d\beta_{f,R})_f-\|d\beta_{f,R}\|^2+g^2 k_u+O_{p,\ell}(g R^{-3}),\\
   k_u&=\mathcal C(\mathcal Q_u)-2\|v\|^2-\operatorname{Tr}(\mathcal N^2).
 \end{aligned}                                                       \tag{4}
$$
These numbers are bounded and depend only on the stencils and fixed geometric choices, including the root.

## 3. The fourth moment at the target

We need
$$
               \mathbb E[X_f^2\mid\mathcal E]
                         =15/16+O_{p,\ell}(R^{-2}).                \tag{5}
$$
The previous $O_p(g)$ accuracy alone would restrict the size in (1). For each of the four target components insert the current force formula on the first component of a product, testing the other three. The undifferentiated residual including the terminal is $O_p(R^{-2})$. The derivative of a component $u'\cdot F_f$ against $V$ at the target is
$$
          (u\cdot u')/2+g\,\mathcal L(a)+O_p(g^2).
$$
Indeed at the fixed root the frame derivative vanishes. The zeroth coefficient uses $(d\beta_{f,R})_f=1/2$ by the infinite curl projection at the origin. The first-order coefficient comes from the rotations in the local derivative, the local imaginary part $F_f=(da)_f+O_p(g)$ and $(dw)_f$. It is linear with bounded absolute coefficient sum on interior inputs. The remainder uses only finitely many velocity entries and bounded log moments.

This gives the Gaussian pairing recursion also to relative order $O_{p,\ell}(R^{-2})$ in the required moments. For two components use the first line of the log product estimate in the linear term, together with the residual above. For four components the derivative's linear term is multiplied by two other face entries. Replace both there by the corresponding curls of $a$, at cost $O_p(g)$ before the outside factor $g$. Use the cubic conditional log estimate on every resulting triple. The total cost of those derivative errors is $O_{p,\ell}(g/R+g^2)$. Thus $\mathbb E[|F_f|^4\mid\mathcal E]=15/4+O_{p,\ell}(R^{-2})$, the leading term being the fourth radial moment of three independent real Gaussians of variance $1/2$. The identity
$$
                        X_f=\tfrac12|F_f|^2+\tfrac12 g^2 X_f^2
$$
and the individual moments of $X_f$ give (5).

## 4. The deterministic coefficient

Sum (4) over the three basis colors with factor $1/2$ and use (5). Up to $O_{p,\ell}(gR^{-3})$ the conditional mean of $X_f-L_{f,R}$ is the deterministic expression
$$
       \tfrac32\big(2(d\beta_{f,R})_f-\|d\beta_{f,R}\|^2\big)+g^2 k,
       \qquad k=\tfrac12\sum_u k_u+15/32 .                          \tag{6}
$$
Subtracting the ordinary expectation proves (2). For (1), the projection calculation in [the prediction proof](WILSON_COMPACT_PLAQUETTE_PREDICTION.md#4-projection-and-normalization) gives $1/2+O(R^{-4})$ for the parenthesis. The terminal norm bound follows from (1) of the smoothing estimates. Hence the conditional estimate holds with $k$ in place of $c_2$ and error $O_p(R^{-4})$ without logarithms.

Choose canonical stencils at $R_B=\lfloor B^{1-\sigma}\rfloor$ including all subsidiary ones, writing $k_B$ for their deterministic number. For $B'\in[B,2B]$ use both choices at coefficient $(B')^2$ on the same sufficiently large auxiliary periodic cube. Both choices are admissible with changed fixed constants. Comparing the ordinary means gives
$$
     |k_B-k_{B'}|\le C B^{2} R_B^{-4}\le C' B^{-2+4\sigma}.
$$
Summing along powers of two and comparing intermediate points gives a limit with this same order of error. It equals $c_2$ because comparison to [the earlier ordinary mean](WILSON_WIDE_CONDITIONAL_PRICE.md#3-removing-the-stencil-dependence) has error $o(B^{-2})$ before division by $g^2$. For any admissible smaller stencils in (2) compare similarly at fixed $B$ on a sufficiently large auxiliary cube to deduce $|k-c_2|\le C B^2 R^{-4}$. These coefficients are independent of the outside law. The resulting estimate transfers to each allowed rectangle and to the periodic Gibbs states without any extra period requirement for the canonical stencil. For $R<c\sqrt B$ the prior interior result already suffices. This proves (1).

