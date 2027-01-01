# Fixed-order action bounds with small plaquettes and no restriction on integrated links

27 December 2026 · Proof for review · [Local expansions](WILSON_POSTERIOR_JETS.md) · [Spatial decay](WILSON_CONDITIONAL_CLUSTERING.md) · [Earlier normalized estimate on a link chart](WILSON_NORMALIZED_INTEGRAL.md)

## 1. Statement

Use the exact stack and polynomial convention of [the pinned energy proof](WILSON_PINNED_ENERGY.md) with $J$ doublings, $N=2^J$, $M=|\Lambda|$, all strengths based on the same $b$. Keep the unweighted convention for formulas below. Integrate the Wilson weight and the normalized pins against all lower Haar link measures, leaving $V$ fixed. Write $\mathcal A_b=-\log I_b$ for the negative log of that integral, with no division by the Wilson partition function. There are $n=49M(N^4-1)/15$ free group links and $h$ runs over all the pins.

For fixed $m\ge0$ and fixed derivative order $p\ge1$ there is a polynomial $P=C N^k$ such that, for $b\ge P$ and $\delta(V)\le1/P$,
$$
 \begin{aligned}
 \mathcal A_b(V)&=c_{b,J,M}+b H(U_*,V)+W(V)+
                       \sum_{\ell=1}^{m}b^{-\ell} F_\ell(V)+R_m(V;b),\\
 c_{b,J,M}&=n\log(2\pi^2)+\tfrac{3n}{2}\log(b/(2\pi))+
                                      \sum_h\log w(b\alpha),\\
 W(V)&=\tfrac12\log\det K(V)-\tfrac32\sum_h\log r(t_h(U_*)),            \tag{1}\\
 |R_m(V;b)|&\le M P b^{-m-1},\\
 |\partial_{v_1}\cdots\partial_{v_p} R_m(V;b)|
               &\le P b^{-m-1}e^{-\operatorname{diam}(v_1,\ldots,v_p)/P}.
 \end{aligned}
$$
Here $K$ denotes the free real Hessian of the classical action at $U_*$, and $v_i$ are unit tangent directions at individual output links in left exponential coordinates. Repetition is allowed. $F_\ell$ are the ordinary finite-period formal stationary coefficients including the radial density and Haar. Each of $H(U_*,V),W,F_\ell$ obeys the last two estimates without $b^{-m-1}$. Exponential row sums in the $p-1$ unanchored positions follow by decreasing the rate. One $P$ works for a fixed finite list of orders.

The hypothesis constrains the **output plaquettes**, not its individual links in a global gauge. The statement is a real derivative estimate, with all winding contributions kept. At $m=0$ it retains the whole one-loop action, as required by [the two different probe responses](WILSON_ALTERNATING_CURVATURE.md). At fixed depth the constants are independent of volume. For a sufficiently small positive multiple of $\log b$ doublings the constants grow only as small powers of $b$, by choosing the multiple after the orders.

## 2. Finite-volume coefficients and the extensive bound

First hold the number of variables fixed. The global energy comparison gives a unique nondegenerate stationary minimum in the simultaneous section. Terms outside a small neighborhood are exponentially small relative to the leading contribution, with at most polynomial normalizer losses at fixed volume. On the neighborhood substitute $U_e=\exp(b^{-1/2}Y_e)U_{*,e}$. The Haar constant is $(2\pi^2)^{-1}$ per group variable. The Gaussian determinant and the limit of each $w(b\alpha r)/w(b\alpha)$ give exactly $c_{b,J,M}$ and $W$ in (1). The formal corrections are the coefficients in minus the log of the normalized Gaussian integral with the remaining Taylor interactions, as in [the real Laplace method](WILSON_SYM27_REAL_LAPLACE.md#1-a-local-laplace-estimate).

At this fixed volume the expansion can be differentiated to any fixed order in $V$ and once in $b$. To make the justification explicit, localize smoothly in left coordinates centered at the varying minimum. On a smaller moving chart the shifted phase has no constant after subtraction and has vanishing linear term for **all** nearby parameters. Its derivatives in the parameters thus start at quadratic degree in the shifted coordinates as well. One may first subtract the stationary value and the displayed scalar factors. Truncate the scaled variables at radius $b^\eta$ for sufficiently small fixed $\eta>0$ with a smooth cutoff. The complement, including derivatives on the cutoff, has Gaussian tails times fixed powers of $b$ by positivity of the Hessian and (2) of the energy proof. On the truncated region each required Taylor expansion, also after applying $b\partial_b$, has an integrable polynomial remainder against a slightly widened Gaussian, by Taylor's formula and the local normalizer expansion. The derivative of the original integrand on remote rough configurations is controlled by the smooth exponential density divided by its Haar integral. This proves the differentiation assertion. The bounds in this paragraph can depend on the finite volume. They identify coefficients and integration constants only.

For a volume-uniform estimate differentiate **before** expanding:
$$
    \partial_b\mathcal A_b
       =\mathbb E_\nu\left[H+\sum_h
        \alpha r(t_h)\frac{w'(b\alpha r(t_h))}{w(b\alpha r(t_h))}\right].
                                                                         \tag{2}
$$
The bracket is a sum of at most $M P$ marked functions of the type in [the local expectation estimate](WILSON_POSTERIOR_JETS.md#1-an-estimate-on-marked-expectations). They are bounded globally since $|w'/w|\le2$, and have differentiated local expansions. Expand through $b^{-m-1}$ with error $M P b^{-m-2}$ and subtract the known scalar derivative $\partial_b c_{b,J,M}$, expanding it to the same order. By uniqueness of asymptotic coefficients the remaining terms are precisely
$$
                  H(U_*,V)-\sum_{\ell=1}^m
                               \ell b^{-\ell-1} F_\ell(V).
$$
Thus $|\partial_b R_m|\le M P b^{-m-2}$. At each fixed period $R_m\to0$ by the stationary calculation, and the assumptions continue to hold for **every larger** $b$ at fixed $N,V$. Integrating proves the asserted extensive error. The same argument bounds the $F_\ell$ by $M P$ using (2) at the needed order. For $W$ use the spectral interval of $K$, the number of variables and $t_h(U_*)\ge1/2$.

## 3. Derivatives before spatial decay

For a list of $p$ marked output derivatives use the partition formula in [the conditional correlation proof §3](WILSON_CONDITIONAL_CLUSTERING.md#3-a-derivative-estimate-at-every-fixed-order). Each expectation in the resulting products of moments involves at most $p$ marked factors. Each such factor, divided by $b$, satisfies the hypotheses of the local expectation expansion. Indeed the last normalizer is independent of the associated output link, and differentiating the exponent in that link only uses the smooth vector $M_h/D(t_h)$. Use the expansion through order $m+p$ in these moments. The fixed number of products and the prefactor of at most $b^p$ leave error at most $P b^{-m-1}$, without any multiplier $M$.

Again uniqueness of coefficients at each finite volume identifies the result as the $p$-th derivative of (1) with remainder bounded by $P b^{-m-1}$. In particular the powers higher than $b$ cancel, although simple absolute estimates of separate terms would allow them. We have not differentiated a uniform absolute error estimate.

## 4. Recovering exponential locality without differentiating the remainder estimate

Write $d$ for the diameter of the marks and $f(b)$ for the given derivative of $\mathcal A_b$. By (4) of the correlation proof and §3, for any fixed $l$,
$$
  |f(b)|\le P b^p e^{-d/P},\qquad
  f(b)=\sum_{j=-1}^l c_j b^{-j}+O(P b^{-l-1}).                       \tag{3}
$$
Use $l\ge 2m+p+2$ and take a common polynomial for both bounds. The first estimate uses a rounded-up power. To bound all $c_j$ pointwise use (3) at the $l+2$ values $b_i=iD$, $i=1,\ldots,l+2$. Invert the fixed matrix $i^{-j}$, which is a Vandermonde matrix after row rescaling. For $-1\le j\le l$ this yields
$$
          |c_j|\le C_l P(D^{p+j}e^{-d/P}+D^{j-l-1}).
$$
Take $D=P\exp(d/[2P(p+l+1)])$. Then every coefficient is bounded by $P'e^{-d/P'}$ with polynomial $P'$. This calculation is allowed because the centers, coefficients and curvature restriction are independent of $b$. It would not work from an expansion known only at a single cutoff value.

Now the derivative remainder after order $l$ is bounded by $P'b^p e^{-d/P'}$ as well as by $P'b^{-l-1}$. The geometric mean is bounded by $P'' b^{-m-1}e^{-d/P''}$. Reinsert the intervening terms $m<j\le l$ with their exponential bounds. This proves (1).

The proof avoids an infinite-volume exchange inside a formal Wick calculation. It controls true finite-period derivatives **including** the order-$1/b$ and higher coefficients when the depth and curvature hypotheses hold. No conclusion is obtained on the coarse law at arbitrary curvature. In particular the bound $C(2^J)^k\le b$ does not cover the scale count $J$ proportional to $b$ of the asymptotically free running prescription.

