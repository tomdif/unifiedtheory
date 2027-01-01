# The exact normalized Wilson integral through a growing stack of time-plane observations

26 December 2026 · Proof for review · [Stationary determinant](WILSON_RADIAL_DETERMINANT.md) · [Ward estimate](WILSON_FLUX_WARD.md) · [Chain controls](scripts/wilson_normalized_integral.py) · [Data](data/wilson_normalized_integral.json)

## 1. Range and result

Use four-dimensional $SU(2)$, the 79-path time-plane mean, $\kappa=(16/3,12,12,12)$, and the entire family of [normalized densities (1)](WILSON_RADIAL_DETERMINANT.md#1-result-and-conventions), including $c=0,1/401,1$. The parameter $c$ is the same at all levels. The estimates on the integral also allow separate $c$'s. Write $U^0$ for the Wilson field, $V=U^J$ for the last field, $N=2^J$ for the ratio of spacings, $J\ge1$, and $M=L^4$ for the number of final sites. Use the **same** bare $b$ in all the observations. Define
$$
 \begin{split}
 I_{b,c}(V)&=\int e^{-b S_W(U^0)}
          \prod_{i=1}^J p_c(U^i\mid U^{i-1})\prod_{i=0}^{J-1}dU^i,\qquad
 A_{b,c}=-\log I_{b,c},\\
 \Phi_c&=S_W(U^0)+\sum_{i,e}m_{i,e}(1-U^i_e\cdot B_{i,e}),\qquad
 m_{i,e}=\kappa_e r_c(|M_{i,e}|).
 \end{split}                                                        \tag{1}
$$
Here $M_{i,e}$ denotes the path mean, distinct from the site count. All integrated links range over the whole group with probability Haar. No restriction is put on any intermediate field.

**Theorem.** There is a polynomial bound $P=C N^k$, independent of $L,b,c$, with the following properties. For $b\ge P$ and $\sup_e|\log V_e|\le P^{-1}$, or fields gauge equivalent to these, the classical price has a unique global minimum modulo the internal gauges. Denote its value by $\mathcal T_c$, its tree-gauge free-link Hessian by $H_c$, and use stars to indicate evaluation at the minimum. Put
$$
 W_c(V)=\tfrac12\log\det H_c(V)-\tfrac32\sum_{i,e}\log r_{c,i,e}^*(V).
$$
Then
$$
 \boxed{\displaystyle
    A_{b,c}(V)=a_{b,J,L}+b\mathcal T_c(V)+W_c(V)+\mathcal R_{b,c}(V).} \tag{2}
$$
The scalar $a_{b,J,L}$ is independent of $c,V$. On a possibly smaller identity chart of inverse polynomial radius,
$$
 \begin{split}
 |\mathcal R_{b,c}|&\le PM/b,\qquad
 |\partial_e\mathcal R_{b,c}|\le P/b,\qquad
 |\partial_e\partial_f\mathcal R_{b,c}|\le(P/b)e^{-d(e,f)/P}.          \tag{3}
 \end{split}
$$
These hold on a complex polydisk as well. The third derivatives satisfy the corresponding maximum-distance bound by Cauchy. The same estimates with $1/b$ replaced by one apply to $W_c$ and $\mathcal T_c$. Distances are in final cells. The constants are not optimized.

For a plane $\pi$, let $\bar h_\pi(F)$ be the symmetrized flat stiffness of [the Ward estimate (2)](WILSON_FLUX_WARD.md#1-a-large-box-estimate-for-gauge-invariant-actions), with unit Wilson stiffness. Write $V_\Theta$ for the [one-plane flux](WILSON_RADIAL_DETERMINANT.md#3-a-flux-on-a-growing-torus), $\Theta=2\pi/L^2$, and $\delta_\Theta F=F(V_\Theta)-F(1)$. Increasing the polynomial $P$ as necessary, for $b,L\ge P$,
$$
 \boxed{\begin{aligned}
 \tfrac12\bar h_\pi(A_{b,c}-A_{b,0})
    &= c\,C_J^\pi+O(P/b+P e^{-L/P}),\\
 \frac{\delta_\Theta (A_{b,c}-A_{b,0})}{L^4\Theta^2}
    &= c\,C_J^\pi+O(P/b+P/L^2).
 \end{aligned}}                                                     \tag{4}
$$
The constants $C_J^\pi$ are the all-depth coefficients of [the stationary calculation](WILSON_RADIAL_DETERMINANT.md). In particular, for some $\epsilon>0$, $J=\lfloor\epsilon\log_2 b\rfloor$ and $L\ge b$ both left sides tend to $c C_\infty^\pi$. At $c=1/401$ the difference of the spatial and temporal **changes** in the second line tends to at least $0.0008401/401>2\cdot10^{-6}$. The first line has an expression entirely in terms of conditional correlations by [the Ward identity (8)](WILSON_FLUX_WARD.md#5-a-flat-conditional-correlation-for-a-normalized-final-observation).

This is an estimate on the **interacting marginal density** at the specified backgrounds. It does not say the observed field is typically in the prescribed chart. The exponent $\epsilon$ can be small. Reaching $J$ of order $b$ would require a different depth estimate. Equation (4) measures the change of the radial convention and leaves open the common running and the transfer pressure.

The argument builds on [the fixed-depth integral](WILSON_SYM27_INTEGRAL.md). There are three quantitative issues. A vanishing path mean can switch off the entire pin. The normalizer depends on the integrated field, even at the stationary order. Finally bounding a marginal Gaussian by a constant per **coordinate** would introduce an exponential of a polynomial in $N$ per selected label. Section 5 handles that last issue by charging such a constant only on a simultaneous large-deviation event.

## 2. Uniform classical comparison on the identity chart

Throughout the proof $P$ may increase a finite number of times and means a bound by $C N^k$. A reciprocal polynomial is always at least $1/(C N^k)$ for some fixed $C,k$. In particular a fixed number of sums, products or fixed powers of polynomial bounds is allowed. Where a procedure is repeated $J$ times we give its growth separately.

Use the simultaneous cell trees of [the joint gauge argument](WILSON_SYM27_INTEGRAL.md#2-one-gauge-and-one-comparison-for-the-entire-stack). At each level below the final one, set 15 links of each binary four-cell to identity, choosing a tree rooted at its retained vertex. Start with the coarsest of those levels and let each transformation act also on all finer copies of that vertex. The path mean is equivariant and its norm invariant, including the given convention at zero. Thus the free measure is product probability Haar, with
$$
                 m_{\rm free}=49M(N^4-1)/15,\qquad D=3m_{\rm free}.
$$
Before gauge fixing the internal group is the finest site group fixed at the last vertices. Every such orbit meets the tree section exactly once, since fixing an anchored tree determines the transformations at all its other sites. Changes of section induced by symmetries preserve the quotient measure by this disintegration. At a stationary field this also preserves the determinant in orthonormal Haar tangent coordinates, by the Hessian transformation law and unit absolute Jacobian.

Start with $V=1$. Let $d_l$ be level-$l$ face chords from 1, $a_l$ the corresponding link chords, and let $u_i$ consist of $d_0$ and the lengths of the weighted pin errors $\sqrt{m_{i,e}}(B_{i,e}-U_e^i)$. Write $\mathcal N$ for a sum on a bounded one-step neighborhood, with all incidences both ways bounded by an absolute constant. Then
$$
 \begin{aligned}
 d_{l+1}&\le C\mathcal N(d_l+u_{\rm pin,l+1}),\\
 a_l&\le C\mathcal N(d_l+u_{\rm pin,l+1}+a_{l+1}),\qquad a_J=0 .
 \end{aligned}                                                       \tag{5}
$$
To verify this, the difference of any detour from a straight double is bounded by a sum of face chords on a fixed filling. If their local sum is small then $t\ge1/2$, $r_c(t)\ge t$ and the difference of the observed link from the straight double costs at most $C\mathcal N(d_l+u_{\rm pin,l+1})$. Otherwise the face sum alone pays the bounded chord, **also at $m=0$**. Compare an observed face to its four straight doubles, which bound a square of four faces. For a link in a cell, close it along the fixed tree if its ends belong to the same cell. For a crossing link, use the two cell trees and the reverse straight double between their roots. Each closed path has a bounded filling on the lattice cover. This proves (5), also on short periods by projection with multiplicity.

First iterate the face inequality upwards then the link inequality downwards. Row and column sums of the resulting nonnegative comparison matrix are at most $C_1^{2J+2}$, a polynomial in $N$. Support ranges in final cells are at most $C_2(1+J)$, since each substitution is local in its level. Work in log coordinates $X$ about identity, extending to all real $X$ with auxiliary costs $(|X_e|-\pi)_+^2$ per free link. The lengths $|X_e|$ are bounded by a constant times their chords plus these extra unsquared errors. Every original local cost is half the corresponding square. Each cost is at most $C|X|_i^2$ where $|X|_i$ is the norm on a bounded stencil, by smoothness at zero and boundedness outside a smaller neighborhood. The auxiliary costs have the same upper bound.

Write $h_i$ for these costs, $q_i$ for their quadratic parts at zero. For $0\le\theta_i\le1$ obtained by evaluation at the assigned cells of one function with sufficiently small reciprocal-polynomial nearest-neighbor variation,
$$
          \sum_i\big(\theta_i h_i+(1-\theta_i)q_i\big)
                    \ \ge\ P^{-1}\|X\|^2.                           \tag{6}
$$
Indeed square the comparison by weighted Cauchy–Schwarz and sum against the weights on links. Move the weights to the cost positions. With nearest-neighbor variation $\eta$ this gives
$\sum_e\theta_e |X_e|^2\le P\sum_i\theta_i h_i+P\eta\|X\|^2$
by the range and row and column bounds. Repeat with $1-\theta$ on $\epsilon' X$, divide by $\epsilon'^2$ and let $\epsilon'$ decrease to zero. This gives the quadratic part, proving (6) by taking $\eta$ small. In particular the joint Hessian has a reciprocal-polynomial lower bound and a polynomial upper bound.

The Hessian is finite range with polynomially many coordinates per final cell. Its inverse has entries bounded by $P e^{-d/P}$, and polynomial absolute row and column sums even after multiplying by $e^{d/P'}$ for a larger polynomial $P'$. Indeed use the geometric series for $I-H/\|H\|$ in the inverse formula, taking any polynomial upper spectral bound in place of $\|H\|$. Only terms of index at least distance divided by the range can contribute. Exponential summation over four-dimensional cells with polynomially many coordinates costs another polynomial. This argument also works on the infinite cover.

Near zero every path mean is in a regular analytic chart with bounded derivatives independent of $c$. The implicit equation for the free stationary log $Z_*(V)$ is solved by subtracting the inverse flat Hessian times the gradient from the current iterate. On a sufficiently small inverse-polynomial ball the derivative in the free variables has row norm at most $1/2$ by the local derivative bounds and inverse estimate. A smaller inverse-polynomial radius for $V$ maps the ball into itself. The convergence is uniform there, also for complex log parameters. The variable Hessian is a small perturbation in the exponential norm, so the derivatives of $Z_*$ are exponentially local with polynomial constants by implicit differentiation. Higher fixed derivatives follow either by repeating the differentiation or by Cauchy on a smaller ball. These estimates concern the stationary branch. Global minimality follows in §3.

## 3. Moving the branch without moving a singular denominator

Use the cutoff change of variables [in (7)–(10) of the fixed-depth proof](WILSON_SYM27_INTEGRAL.md#3-analytic-variations-without-differentiating-a-singular-polar-map) at reference identity,
$$
                    U_e=\exp X_e\exp(\chi_e(X)Z_e).
$$
Initially the shifts $Z$ and final log parameters are independent and written together as $\xi$. Each $\chi_e$ is 1 if all its neighbors are small and zero if any is above a fixed small radius. Include $e$ and every input of every pin whose mean uses $e$. There are boundedly many such inputs independent of depth. For small real shifts this is an invertible change on the product log charts by the sup-norm contraction for its inverse. Every moving component stays strictly inside the principal ball. For any pin either all its mean inputs are fixed or they lie in the regular analytic chart. Its output can still move when its mean is fixed. The classical price is analytic in that output with bounded coefficients even at a zero mean. These facts hold for each fixed $X$ as functions of the small complex shifts. Taylor arguments in $X$ itself will only be used at small $X$.

Redefine $h_i(\xi,X)$ by subtracting the value and the linear term in $X$ at zero of each transformed classical cost, retaining the auxiliary terms. Let $q_i(\xi,X)$ be the quadratic Taylor part. Near zero the local Taylor bounds are uniform. Elsewhere boundedness of the original costs and their parameter derivatives suffices after the polynomial subtractions. In particular
$$
 \begin{split}
 |h_i(\xi,X)-h_i(0,X)|+|q_i(\xi,X)-q_i(0,X)|
      &\le P\|\xi\|_\infty |X|_i^2,\\
 |h_i-q_i|&\le P |X|_i^3,\qquad
 |h_i-q_i-p_{3,i}|\le P |X|_i^4 ,
 \end{split}                                                        \tag{7}
$$
using enlarged cutoff stencils and the homogeneous cubic $p_{3,i}$. This proves (6) for real parts on a smaller parameter polydisk. At $Z=Z_*(V)$ all linear terms sum to zero. With $\theta=1$, (6) now proves unique global minimality for real parameters. The estimates extend to chart boundaries by the same pointwise comparisons, using the unchanged boundary components.

The Haar factors are $J_e(X)=\mathbf1_{|X_e|\le\pi}(\sin |X_e|/|X_e|)^2$ times $(2\pi^2)^{-1}$. There is also a Jacobian $\det(I+B')$ for the change. Factoring the ordinary exponential derivatives gives the matrix with entries $\partial_{X_f}\chi_e[(d\exp)_{X_f,\rm left}^{-1}(\operatorname{Ad}\exp X_f)Z_f]$, using the left variation $(d\exp)_X \exp(-X)$. Only a compact regular chart occurs where the derivative of a cutoff is nonzero. Each such row requires a neighboring coordinate above a fixed positive radius. Thus for $Y=\sqrt b X$,
$$
 |J_e-1|\le |Y_e|^2/b\ \text{up to a fixed factor},\qquad
   |\det B'_{T,T}|\le\prod_{e\in T} (P/b)|Y|_e^2.                     \tag{8}
$$
This follows by row norms and holds for every principal minor, which factors on separated supports. These are the same estimates as for the fixed-depth change, now with polynomial constants.

## 4. Keeping the input-dependent normalizer

For a pin of flat precision $\kappa$ put
$$
 d_b(m)=\log(e^{-bm}\mathcal I(bm))-\log(e^{-b\kappa}\mathcal I(b\kappa)).
$$
The negative log of the pin is
$b m(1-U^i_e\cdot B)+d_b(m)+\log\mathcal I(b\kappa)-b\kappa$.
For real $0\le m\le\kappa$,
$$
       0\le d_b(m)\le C(1+\log b),\qquad
       d_b(m)=-\tfrac32\log(m/\kappa)+O(b^{-1})\quad(m\text{ near }\kappa).
                                                                    \tag{9}
$$
The inequalities follow by monotonicity of the Laplace integral in [the determinant proof, §2](WILSON_RADIAL_DETERMINANT.md#2-the-cancellation-for-a-general-aligned-history). Its asymptotic estimate holds on a fixed small complex disk about $\kappa$. In the integral, replace $\sqrt{2-u}$ by $\sqrt2+O(u)$ on $[0,1]$ and bound the other part by exponential decay using $\operatorname{Re}m$ bounded below. The leading term is nonzero with relative error $O(1/b)$ there, giving analytic logs and the same error for any fixed derivatives on smaller disks.

After the substitution set $g_i(\xi,X)=d_b(m_i(\xi,X))-d_b(m_i(\xi,0))$, zero on non-pin labels. Let $\ell_i(\xi,X)$ be its linear part in $X$. Uniformly on the complex shift domain,
$$
 \begin{split}
 \operatorname{Re} g_i(\xi,Y/\sqrt b)&\ge -P |Y|_i/\sqrt b ,\\
 |\ell_i(\xi,Y/\sqrt b)|&\le P |Y|_i/\sqrt b ,\\
 |g_i(\xi,Y/\sqrt b)-\ell_i(\xi,Y/\sqrt b)|
        &\le (P/b)(|Y|_i^2+|Y|_i^3).
 \end{split}                                                        \tag{10}
$$
For small local $X$ these are Taylor bounds. Otherwise $|X|_i$ is bounded below. If the mean moves it is still regular with bounded $d_b$. If fixed it is real, possibly zero, so use the nonnegative lower bound in (9). For the last estimate absorb $1+\log b$ by $C\sqrt b\, |X|_i^3$ on this region. In particular there is no differentiation of $\log m$ at a rough mean.

Choose normalized translates $w_a(i)$ of a sufficiently wide box indicator on final cells, using periodic multiplicity, so that the sum of **any** subset satisfies the variation assumption of (6). A polynomial box width suffices. Use the exponential labels
$$
 D_a(Y)=\sum_i w_a(i)\big\{b(h_i-q_i)(\xi,Y/\sqrt b)
                               +g_i(\xi,Y/\sqrt b)\big\},\quad f_a=e^{-D_a}-1.
$$
The remaining labels are $J_e-1$ and the rows of the principal minor in (8). The number of labels per cell, the cardinality and radius of each support and every overlap count are bounded by polynomials. Enlarge supports to read all cutoffs and local parameters. For a selection $S$ let $W_S$ be the product of selected exponential and Haar labels times the single selected principal minor. The Taylor estimates imply
$$
 \begin{split}
 |D_a|&\le (P/\sqrt b)(1+|Y|_a^4),\\
 |D_a-b^{-1/2}p_a^{\rm odd}(Y)|&\le(P/b)(1+|Y|_a^4)                 \tag{11}
 \end{split}
$$
where $p_a^{\rm odd}$ is the sum with box weights of the cubic and normalizer linear parts, the latter with their actual $b$-dependent coefficients.

Write $C(\xi)$ for the inverse total quadratic Hessian. At stationary shifts the remaining Gaussian integral is exactly
$\mathcal Z(\xi)=\sum_S\mathbb E_{C(\xi)} W_S$,
where the empty set gives one. At real parameters this follows by expanding the finite product and determinant. The extracted constants in (2) are
$$
 a_{b,J,L}=\sum_{i,e}(\log\mathcal I(b\kappa_e)-b\kappa_e)
      +\tfrac D2\log(b/(2\pi))+m_{\rm free}\log(2\pi^2).
$$
The remainder is $-\log\mathcal Z$ plus the sum of the stationary $O(1/b)$ terms in (9). We next justify the expectations, the log, and the polynomial bounds.

## 5. A marginal bound with polynomial cost per label

Here is the main quantitative step. Let $S$ have $s$ labels, $Q$ their union of free coordinates. For any symmetric complex covariance $C'$ on $Q$ within a sufficiently small reciprocal-polynomial operator distance of $C(0)_{QQ}$,
$$
 \int |W_S|\,|d\gamma_{C'}|\le(P/\sqrt b)^s,\qquad
 \left|\int W_S\,d\gamma_{C'}\right|\le P/b\quad(s=1).                \tag{12}
$$
In the second inequality the absolute value is taken **after** expectation. The estimates are uniform for independent complex shifts of inverse-polynomial radius. The determinant branch is the one continued from the positive real matrix.

Fix $K\ge 100$ polynomially large to dominate all the following data, before choosing the radius in (12). Include in $K$ the dimensions per label, support multiplicity, coefficients of (7)–(11), upper bounds and inverse lower bounds on all real covariance eigenvalues and a reciprocal coercivity bound in (6) after its small complex shift. Increase $K$ for fixed factors and overlap sums. Every principal covariance marginal has the same spectral bounds. The choices below use only fixed powers of $K$.

**Normalized domination.** A change by operator norm $\delta$ changes the precision by at most $2K^2\delta$ when $K\delta\le1/2$. The modulus of the determinant prefactor ratio is bounded by $\exp(CK\delta |Q|)$. This follows by bounding singular values of the relative matrix. Hence the modulus of the complex density is dominated by a real centered Gaussian with the original marginal precision decreased by $2K^2\delta I$, times $\exp(CK^3\delta |Q|)$. The latter bound includes renormalizing that Gaussian. Take, for example, $\delta\le K^{-12}$ and shrink the shifts accordingly. Since $|Q|\le Ks$, the prefactor is at most $e^s$. The covariance of the dominating Gaussian changes by at most $C K^4\delta$ in norm, so the precision of **any further marginal** differs from the corresponding original precision by at most $C K^6\delta$. These comparisons cost a fixed constant per label before any large powers of the dimension appear.

**Rare labels.** Set $R=K^5$. Split the domain according to the exact set $T\subset S$ of labels with $|Y|_a>R$. On every other label, (8), (11) and $|e^{-z}-1|\le |z|(1+e^{-\operatorname{Re}z})$ give a pointwise upper bound $K^C/\sqrt b$ for $b\ge K^{C'}$ with fixed sufficiently large exponents. For a determinant this means using the product of its row bounds, before separating the labels. On the labels of $T$ use the same estimates with the explicit factors $(1+|Y|_a^4)$ and expand the exponential options. There are at most $2^{|T|}$ choices. The resulting bound, after dropping all small-label restrictions, depends only on $Q_T$, the union of the large-label supports. Thus the real normalized measure can now be marginalized to **only these** coordinates.

For any chosen subset of exponential terms there, the sum of the original marginal quadratic exponent and their classical exponents $b\sum_i w_a(i)(h_i-q_i)$ has real part at least $K^{-1}\|Y_{Q_T}\|^2$. Indeed the original real marginal exponent is the minimum over the omitted variables of the flat quadratic form. Use (6) for the sum of the chosen box weights at zero parameters and then (7) for the perturbation on the selected stencils. Only the difference terms with selected weights need the shift bound. This is the Schur argument of [the fixed-depth estimate (13)](WILSON_SYM27_INTEGRAL.md#5-a-bound-stable-under-partial-gaussian-decoupling). The precision change in the preceding paragraph consumes at most a quarter of this lower bound. The normalizer terms by (10) add at worst a sum of $-K|Y|_a/\sqrt b$ over the chosen labels, absorbed by another quarter and $-K^C |T|/b$ using overlap. By increasing the polynomial threshold for $b$ this last cost is at most one per label.

Use $\prod_{a\in T}(1+|Y|_a^4)\le K^{C|T|}\exp(\|Y_{Q_T}\|^2/(8K))$, by the scalar Gaussian bound with coefficient $1/(8K^2)$ and the overlap bound $K$. Also
$$
          \|Y_{Q_T}\|^2\ge |T|R^2/K .
$$
Of the remaining decay keep $1/(8K)$ in the exponent for the event and $1/(4K)$ for integration. Including the marginal prefactor, the resulting cost **in addition** to the polynomial factors per label is at most
$$
       (C K)^{K|T|}\exp\!\left(-\frac{R^2}{8K^2}|T|\right)\le1 .     \tag{13}
$$
Here one may increase the fixed lower cutoff on $K$. This is why the large stencil does not force $b$ to be exponential in $N$. If $T$ is empty there is no dimensional prefactor at all. The $2^s$ choices of $T$ are harmless. This proves the first estimate in (12).

**Singleton.** For a single exponential label use
$|e^{-z}-1+z|\le |z|^2(1+e^{-\operatorname{Re}z})$.
The previous argument with degree eight gives $P/b$ for this error. The odd polynomial in (11) integrates to zero against every centered complex Gaussian. The rest costs $P/b$ by normalized domination and polynomial Gaussian moments. The Haar and determinant singleton bounds already have that order. This proves (12). In particular the normalizer linear term causes no $b^{-1/2}$ change in the log density.

## 6. The logarithm and its derivatives

We give the depth bookkeeping in the connected expansion, since another exponential in the support size here would undo (13).

The inverse quadratic matrix $C(\xi)$ is exponentially local with polynomial constants as in §2. It differs in operator norm from its real value by less than a quarter of the tolerance in (12) on an inverse-polynomial shift domain. Choose a polynomial distance $R_0$ larger than four support radii. Include all short edges between labels of $S$ at distance $\le R_0$. Distinct connected components have disjoint coordinate supports. For each unordered pair of coordinates $i,j$ in different components of $S$, multiply their two symmetric covariance entries by one complex variable $z_{ij}$. Uniformly for
$$
                       |z_{ij}|\le e^{\lambda d(i,j)}
$$
with $\lambda$ a sufficiently small reciprocal polynomial, the variation stays below another quarter of the tolerance in (12). Indeed the sum of the changes in a row or column is at most $P e^{-R_0/P}$ by first choosing $\lambda$ from the inverse bound and then taking $R_0$ large enough. Only a polynomial $R_0$ is needed. The expectation is analytic also for independent sufficiently small reciprocal-polynomial operator perturbations of the modified marginal. This follows by the density integral, (12) and the strict slack in its proof.

Expand in the covariance variables at zero and evaluate at one. The coefficient for powers $n_{ij}$ is bounded by
$$
              (P/\sqrt b)^s e^{-\lambda\sum_{ij}n_{ij}d(i,j)} ,       \tag{14}
$$
with the stated singleton improvement. Assign every free coordinate in a short component to a containing selected label there by a fixed order. Each positive power puts an additional edge between the labels of its two endpoints. Every Taylor coefficient factors across the resulting graph components. To see this, set the zero-power variables to zero before computing it. The marginal and the minor then separate. The assignment is unchanged under restriction to a union of whole short components. Thus the sum is exactly the gas of nonempty connected label sets $X$ with activities $a(X)$ obtained by summing their connected coefficients, compatible if distances exceed $R_0$. This is [the finite graph identity](WILSON_SYM27_INTEGRAL.md#6-an-exactly-factorized-expansion).

Put $\ell(X)$ equal to the minimum sum of distances in a spanning tree of the label bases, zero for a singleton. With $s_0>0$ a sufficiently small reciprocal polynomial, $s_0 R_0\le1$, one has
$$
         \sup_a\sum_{X\ni a}|a(X)|\,e^{s_0\ell(X)+3|X|}
                       \le P/b .                                   \tag{15}
$$
Here are the quantitative details. Take $s_0\le\lambda/8$. Short spanning edges cost at most $e$ each. A long edge has label distance at most twice its coordinate distance, so half of its exponential still remains after paying the length weight. For a fixed pair of labels at distance $d>R_0$ at most polynomially many variables are assigned to it. The sum over powers not all zero is bounded by $P e^{-\lambda d/4}$ by multiplying geometric sums and subtracting one. Increase $R_0$ so that this last bound has row sum at most one, including the polynomial count of labels per cell. The sum over optional long edges outside a chosen spanning tree costs at most $e^{|X|}$. Short edges are deterministic. The tree kernel has polynomial row sum, since even the entire short neighborhood has polynomial size. Sum positions from leaves towards a fixed root. There are $s^{s-2}$ labeled trees at size $s\ge2$, with divisor $(s-1)!$ for rooted sets. The resulting bound at size $s$ in (15) is $(P/\sqrt b)^s$ with a new polynomial, since $s^{s-2}/(s-1)!\le e^s$. Sum from two upwards after increasing the polynomial threshold for $b$, and use (12) for size one.

For the logarithm expand the hard incompatibilities, retaining connected families. The absolute connected coefficient is bounded by the number of incompatibility spanning trees. This follows by ordering the edges, assigning each connected subgraph to its greedy minimum spanning tree and summing the signs over its independently optional later edges. To pay an exponential of the diameter of a connected tuple, retain $e^{s_0\ell(X)+s_0 R_0}$ per polymer. The sum of these weighted absolute activities times $e^{2|Y|}$ over $Y$ incompatible with $X$ is at most $P|X|/b$, by (15) and the polynomial neighborhood size. Increase $b$ so this is $\le |X|/2$. The rooted tree iteration
$T_{h+1}(X)=w(X)\exp(\sum_{Y\sim X}T_h(Y))$, $T_0=w$,
with $w$ the weighted activity, stays below $w(X)e^{|X|}$ even with extra small exponential factors in total label count. This proves absolute convergence of the connected series and the bound $P/b$ rooted at any label. Its exponential equals the original sum by the finite graph expansion at zero activities and analytic continuation to full activities. Thus it is an analytic logarithm, bounded by $PM/b$.

For the local derivative bound use first the independent shift coordinates. A parameter near a selected support costs a reciprocal-radius Cauchy estimate, at most polynomial. A parameter $i$ far from all selected supports enters only through the covariance. Its derivative is
$-C(\partial_i H) C$ with the middle matrix local at $i$. Multiplying by the allowed $z$ radii still gives operator norm at most $P e^{-d(i,X)/P}$ on the selected marginal, by entrywise decay and the triangle inequality, decreasing $\lambda$ as needed. Cauchy's estimate on the independent covariance perturbation allowed after (14) now gains this exponential on each graph coefficient, with a polynomial cost. A second derivative uses this argument first for the farther parameter and then a usual Cauchy estimate in the other on a smaller domain. Thus one gains the exponential of minus the maximum of the two distances to $X$, divided by a polynomial.

Differentiate the convergent connected expansion with these majorants. The choices of up to two factors are absorbed by the spare exponential in label count. For derivatives distributed over the tuple, use the diameter already paid and the distances of the inputs to the union of the tuple to extract $e^{-d(i,j)/P}$. Retain half a distance exponent to sum the position of a root label. The position sum costs only a polynomial. This proves (3) for $-\log\mathcal Z$ before substitution, by the [rooted derivative argument](WILSON_SYM27_INTEGRAL.md#7-logarithm-and-local-derivatives). Substitution of $Z_*$ costs polynomially bounded convolutions of the same kind by §2. The stationary error in (9) has the same bounds by Cauchy and locality.

Finally $W_c$ satisfies the stated estimates by the same implicit derivatives and the identities for derivatives of $\log\det H$, beginning with $\operatorname{Tr}(H^{-1}\partial H)$. Its value bound uses the polynomial eigenvalue bounds at zero and a small relative perturbation elsewhere. For $\mathcal T_c$ use its local costs. This completes (2)–(3), with a single polynomial enlarged to dominate the finitely many choices. In particular no step of the gas argument takes a product of depth-dependent constants over the $J$ levels. The gas was formed once on the joint integral.

## 7. Flat moments, flux and depth

On the flat stationary field all the tree quadratic laws coincide for all $c$. Thus $\mathcal T_c-\mathcal T_0$ has zero Hessian at identity. At the quantized flux, take the common smooth periodic gauge of [the Ward estimate, §4](WILSON_FLUX_WARD.md#4-the-quantized-test-is-covered) on every level. Straight doubles agree across levels. The aligned history is stationary as in [the radial calculation, §3](WILSON_RADIAL_DETERMINANT.md#3-a-flux-on-a-growing-torus). Its links before tree fixing have distances at most $C/L$ from identity. Tree fixing increases these distances by at most a fixed factor per level, since tree paths have bounded length and their changes of frame act also on finer copies. For $L$ above a sufficiently large polynomial it is in the stationary uniqueness ball. Thus the two classical values agree at the flux as well. This removes the term multiplied by $b$ **exactly** in both lines of (4).

The real stationary quantities are invariant functions, even though their calculations use trees. Uniqueness, equivariance, invariance of the quotient volume from §2 and stationarity give this assertion. The local $79$-path rule commutes with coordinate reflections. The exceptional choice at zero also does. The exact action and the remainder enjoy the same symmetries. Consequently the Ward estimate applies separately to $W_c-W_0$ and $\mathcal R_{b,c}-\mathcal R_{b,0}$. Its constants here are polynomial in $N$, since its proof only uses fixed smooth gauges, finite orders of derivatives, reciprocal radii, and fixed moments of the exponential bounds. In particular the **whole flux response** of the remainder divided by $L^4\Theta^2$ is $O(P/b)$ for $L\ge P$.

For completeness the stiffness of $W_c-W_0$ at finite $L$ approaches its infinite-volume value with error $P e^{-L/P}$. At the identity the Hessian used in the stationary equations is translation invariant on the final cells with polynomially many types. Its inverse on the period is the periodization of its inverse on the cover, by absolute convergence of §2 and multiplication by the finite-range operator. Two derivatives of the stationary value of a local term, or of $\log\det H$, produce a **fixed** number of operations: local derivatives of the original stencils up to order four, contractions with that inverse and the differentiated stationary maps. The latter are themselves such contractions by differentiating the stationary equation twice. Every summand is connected to the two marked inputs. For instance the trace terms are $\operatorname{Tr}(H^{-1} H'')$ and $-\operatorname{Tr}(H^{-1}H' H^{-1}H')$. All vertices and lines have polynomial exponential row sums and a bounded number of legs. There is no log-value term without a derivative in the moment (2) of the Ward estimate.

Expand the periodizations and lift a spanning tree from the first mark to the cover. Each remaining edge has an independent period displacement. Terms not agreeing with the cover either have nonzero winding around a cycle or a displacement between the two marks differing from the shortest lift. In either case the total lifted length is at least $L/2$. Use half of the exponential for this event, and sum a tree by the remaining row bounds, with absolute periodized bounds for the other edges. The second-moment weight is absorbed by another decrease of the exponent. This gives the claimed polynomial times exponential estimate, including ties at half-period.

At each fixed $J$, the large-$L$ limit of the normalized flux response of $W_c-W_0$ is $c C_J^\pi$ by the [endpoint determinant identity](WILSON_RADIAL_DETERMINANT.md#2-the-cancellation-for-a-general-aligned-history). By (3) of the Ward estimate this limit equals half the limiting flat stiffness. The preceding finite-size bound therefore identifies that stiffness with controlled error for every $J$. This proves the first line of (4). Apply (3) of the Ward estimate to the order-one part to obtain the second. If $P=C N^k$, choose for example any sufficiently small $\epsilon<1/(2k)$ with $k\ge1$. For $J=\lfloor\epsilon\log_2 b\rfloor$ and $L\ge b$, all error terms vanish, and the all-depth estimate $1.4\,2^{-J}$ gives the claimed limits.

## 8. A small exactly summable normalization check

The [independent script](scripts/wilson_normalized_integral.py) tests the normalizer and determinant in a chain with the same group and frozen radial multipliers. This is a test of conventions, separate from the proof on the four-dimensional lattice. Begin with an isotropic probability density of strength $b$ about 1 and apply $J$ normalized convolution kernels with strengths $b m_i$. Write $m_0=1$. The exact final density at 1 and the stationary negative-log difference from polar, respectively, are
$$
 Z=\sum_{d\ge1}d^2\prod_{i=0}^J\frac{I_d(bm_i)}{I_1(bm_i)},\qquad
 \Delta_{\rm stat}=\tfrac32\log
   \frac{1+\sum_{i=1}^J m_i^{-1}}{1+\sum_{i=1}^J\kappa_i^{-1}} .
$$
The density formula follows from the sine characters on the three-sphere and convolution. For the second formula add independent infinitesimal displacements of variances $1/(bm_i)$ per color, or use (4) of the stationary determinant proof. The test fixes $\kappa_i=12$, $m_i=12 r_c(\cos^2(0.8/4^h))$ for $0\le h<J$, $c=1,1/401$, $J=1,3,6,12$ and $b=16,64,256,1024$.

The backward recurrence for $I_{d+1}(x)/I_d(x)$ starts from the bounds 0 and $x/(2(d+1))$ at a larger index, which follow from positivity and the Bessel recurrence. For $d\ge D=\max(128,2b)$, the $m_0$ term alone bounds the tail using table ratios $d^2 I_d(b)$ of at most $b(D+1)/(2D^2)$. All other normalized character factors lie in $[0,1]$. At $J=1$ the script checks the independent three-sphere integral $\mathcal I(b(1+m_1))/(\mathcal I(b)\mathcal I(bm_1))$. The [32 enclosures](data/wilson_normalized_integral.json) agree at 160 and 256 bits, and in all cases $b|\log(Z_0/Z_c)-\Delta_{\rm stat}|<1$.

**Limit of the result.** The joint integral treats every integrated configuration, but the output domain and the range of depths are restricted. In particular polynomial dependence on $N=2^J$ is still exponential dependence on $J$. There is no control here at $N=\exp(\text{const}\cdot b)$, nor a bound on the final two-cut pressure at such spacings.
