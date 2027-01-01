# The same conditional heat spectrum with or without the entering links

28 December 2026 (New York) · Proof for review · [Compactness](WILSON_STARTING_LINK_COMPACTNESS.md) · [Touching rates](WILSON_CONDITIONAL_RATE_QUANTIZATION.md)

## 1. Ordering resolvents on one probability space

Use [the starting geometry](WILSON_STARTING_LINK_SHELL.md). Write $F_-\subset U'\subset F$, with $U'=F_-\cup T'$ for $T'\subset T$ as there. For a link set $V$ write
$$
      \mathfrak L_V=\frac{m^2}{b}L_V,\qquad
             S_t^V=e^{-t\mathfrak L_V},\qquad R_V=(1+\mathfrak L_V)^{-1}
$$
on the full Wilson $L^2$ with exterior held fixed under each evolution. Use the same outer scaling for all three. Without any gauge assumption on the operator domains,
$$
               0\preceq R_F\preceq R_{U'}\preceq R_{F_-}\preceq1 .    \tag{1}
$$
Indeed $\langle h,R_V h\rangle$ is the supremum over smooth functions $q$ of
$$
                2\langle h,q\rangle-\|q\|_2^2-
                                    \frac{m^2}{b}\mathbb E|\nabla_V q|^2 .
$$
This follows by completing the square in the closed quadratic form. Smooth functions of all links are a common form core at each finite lattice and coefficient. The density is smooth and strictly positive on a compact product, hence the form norm at fixed parameters is equivalent to the product Haar norm with the indicated partial first derivatives. Approximation there follows by smooth product convolution, or smoothing in all factors by their product Haar heat. Comparing on the core proves (1).

Let $h_B$ be a fixed bounded trigonometric polynomial of finitely many smooth **outer** readings $f_a$, and write $h$ for the corresponding function of standard normals in the outer Gaussian space $\mathscr G$. For every fixed $t>0$,
$$
     \boxed{\displaystyle
                   S_t^{U'}h_B\longrightarrow S_t^0 h}              \tag{2}
$$
strongly in [the mode sense](WILSON_MAXWELL_BLOCK_PROJECTION.md#2-returning-the-subcube-readings-to-the-outer-space), where the Gaussian heat $S_t^0$ has rates $\pi^2|q_a|^2$.

First both $S_t^F$ and $S_t^{F_-}$ have this limit on these inputs. For $F$ use [the touching heat comparison](WILSON_EXTERIOR_COEFFICIENT_LIMITS.md#3-the-heat-pairing-sees-only-the-coefficient-trace). For the inner cube use [the nested linear approximation](WILSON_NESTED_RELATIVE_MODES.md#2-a-map-between-lists-of-modes) with $Q=D=(0,1)^4$, $T_Q=1$. For each fixed $a$ this gives $\|D_{F_-} f_a-f'_a\|_2\to0$ with inner conditional modes $f'_a$ whose colors are matched using their exterior. Here there is just one nonzero coefficient in the limiting list. Also $\|D_{F_-} f_a\|_2\to1$, so $\|P_{F_-}f_a\|_2\to0$, giving $\|f_a-f'_a\|_2\to0$. The inner heat comparison applies to $f'_a$ with time $(m/(m-1))^2 t\to t$ in its own scaling, and one can replace the inner readings by the outer ones in both input and output by the fixed Lipschitz bounds. This proves the claim at the two ends. The inner frame used in this step is just the usual one determined by the exterior of $F_-$.

By $R_V=\int_0^\infty e^{-t}S_t^V\,dt$ the quadratic pairings of the two endpoint resolvents have the same limit. Also $R_F h_B$ converges strongly to the Gaussian resolvent applied to $h$, for example by continuous functional calculus in $S_1^F$, using the continuous function $x\mapsto (1-\log x)^{-1}$ on $(0,1]$ extended by zero. Powers converge since they are the corresponding integer heats. By (1),
$$
     \|(R_{U'}-R_F)h_B\|^2\le
          \langle h_B,(R_{F_-}-R_F)h_B\rangle\longrightarrow0
$$
because the difference on the left is a positive contraction before taking the norm. Thus $R_{U'}$ has the same strong limit. Contraction and density extend this conclusion to strongly converging inputs, and iteration then handles powers. Apply continuous functional calculus with $x\mapsto e^{-t(x^{-1}-1)}$, extended by zero at $x=0$, to obtain (2). The argument uses order of the resolvents only. There is no need for operator monotonicity of the heat function.

## 2. Exterior Gram matrices and general bounded inputs

For any fixed bounded trigonometric polynomial of the outer readings its conditional expectation off $U'$ tends in $L^2$ to the Gaussian expectation. Indeed this holds off $F_-$ by the convergence to the inner readings just proved and their conditional normal law. Apply $P_{U'}P_{F_-}=P_{U'}$. This argument applies to all products of two of the bounded basis functions in [the coefficient proof](WILSON_EXTERIOR_COEFFICIENT_LIMITS.md#1-taking-a-subsequence-of-the-coefficients). Conditional Gram convergence in $L^2$ suffices for every use there, since the exterior coefficients are uniformly bounded at each fixed list size.

Take any uniformly bounded family $u_B$ invariant at $I_-$, centering by $P_{U'}$. Use [the exterior coefficient proof](WILSON_EXTERIOR_COEFFICIENT_LIMITS.md) with this exterior in place of the one off $F$. Its finite-operator hypothesis for heat is (2). Its approximation step is [the starting-link compactness estimate (2)](WILSON_STARTING_LINK_COMPACTNESS.md#1-result), applied at fixed positive time. The law of the Wilson sample and all the outer readings remain the same. Hence the trace conclusions there hold, in particular both heat limits in (4) of that proof.

It follows that [the visible-rate and projection conclusions (1)–(2)](WILSON_CONDITIONAL_RATE_QUANTIZATION.md#1-statement) hold with $\mathfrak L_{U'}$, the **outer** polynomials $H_{\alpha,B}$, $P_{U'}$ and invariance at $I_-$. Here is the detail for the potentially unbounded polynomials. Their full $L^p$ norms are uniformly bounded for every fixed finite $p$ by the outer moment estimates. Their conditional Gram matrices converge in $L^2$ by approximating each product in $L^2$ by bounded trigonometric functions, using moment convergence and conditional contraction. The coefficients $P_{U'}(H_{\alpha,B}u_B)$ have uniformly bounded $L^p$ norms by Jensen. To commute these possibly unbounded coefficients past spectral projections in the proof of (2) there, first truncate each coefficient at a fixed $M_1$. The omitted product with $H_{\alpha,B}$ has $L^2$ norm bounded by its coefficient tail in $L^4$ times the uniform $L^4$ norm of the polynomial. This tends to zero uniformly by the higher moments. The same estimate applies before a projection by contraction. Everywhere else the $L^2$ Gram convergence pairs with products of coefficients bounded in $L^2$ by Hölder. The expansion and visibility conclusions thus carry over.

In particular all limiting finite rates visible to these bounded readings are again $\pi^2\{0,3,4,6,7,\ldots\}$ in the stated configuration time units. This conclusion uses the pin geometry for the compactness of general inputs. The ordering argument alone proves (2) on the selected outer modes.

