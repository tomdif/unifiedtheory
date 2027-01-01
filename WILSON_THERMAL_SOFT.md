# A fourth-power finite-size error for the first Wilson pressure coefficient

Analytic argument for review, 24 December 2026 · [Definition and flat determinant](WILSON_THERMAL_HALF.md) · [Wick sum replay](scripts/wilson_thermal_half.py)

In the notation of the pressure calculation, the coefficient at zero background satisfies
$$
 \boxed{|C_{\mathcal H}(0)-C_*|
             \le C h^4(1+|\log h|),\qquad
        h=\max\{r^{-1},\max_i n_i^{-1}\}.}                         \tag{1}
$$
Here at least three periods must be $\ge r$. The fourth may be shorter. The constant is independent of the periods under this condition. In particular, omitting only zero on $n^4$ gives $O(n^{-4}\log n)$, even though the individual terms in the [numerical table](WILSON_THERMAL_HALF.md#6-independent-finite-checks) need only converge at order $n^{-2}$ up to logarithms. The proof isolates the terms with one small momentum and sums them **before** taking absolute values. The thermal theorem only needs the weaker second-power estimate proved separately.

## 1. What survives one small momentum

Use the normalized finite sums and continuum integrals of [the pressure proof, §3](WILSON_THERMAL_HALF.md#3-matching-the-gaussian-coefficients). Denote the link covariance without cutoff by $P(p)$, and the link-to-site symbol by $G(p)=d(p)^*/\Lambda(p)$. In these paragraphs zero arguments of a symbol in a finite sum are always omitted. A link line means a factor of $P$ from one Gaussian contraction. A site line means a factor of $G$. The high restriction is on each such line. The possible terms, apart from finite color and direction sums, are

| Term | Lines | Extra small-frequency bounds on numerator |
|---|---|---|
| Haar | $P(p)$ | bounded |
| $\operatorname{tr} N$ | $G(q),P(p)$ | one difference at $q$ |
| Quartic | $P(p),P(q)$ | bounded |
| $\operatorname{tr} M^2$ | $G(q),G(q+p),P(p)$ | bounded |
| Cubic pair | $P(p),P(q),P(p+q)$ | one difference per vertex |

Shifts, reflections and transposes are permitted. All vertex multipliers are smooth trigonometric polynomials. In particular the last numerator vanishes to order at least two when both independent momenta go to zero because each curl vanishes. There are no cubic self-pairings by color antisymmetry. In the term with $N$ the difference is the $h_y-h_x$ in its site column. The orders used below follow also for any fixed number of rescaled derivatives, by smoothness of these numerators and the quadratic zero of $\Lambda$.

Write $\rho(p)=\sqrt{\Lambda(p)}$. For each possible isolated small line use coordinates $(p,q)$ with $p$ the selected momentum and $q$ one of the other line momenta. These changes are integer unimodular for the three-line terms, hence preserve both product grids and Haar measure. Localize this line by a fixed smooth even cutoff $\chi(\rho(p)/\rho(q))$ equal to one up to $1/32$ and zero from $1/16$ onwards. For $\rho(q)=0$ use zero when $\rho(p)>0$. The supports for different selected lines are disjoint by the triangle inequality for $\rho$. On the remaining part every line is comparable to the largest frequency, up to fixed constants. All uses of these cutoffs are on nonsingular arguments, with zero-measure choices immaterial in integrals.

Suppose $\rho(p)\asymp t\ll s\asymp \rho(q)$ on a selected part. At a selected link the integrand before multiplying by the cutoff has leading term
$$
             P_{-2}(p):L(q),\qquad
 P_{-2}(p)=\frac{I-pp^{\mathsf T}/|p|^2}{|p|^2},                  \tag{2}
$$
with a color identity understood. $L(q)$ is the open tensor obtained by removing this covariance and setting its two incoming momenta to zero. A fixed small-coordinate neighborhood of zero suffices for (2), since $\rho(q)\le4$. $L$ and its order $j$ derivatives are $O_j(s^{-2-j})$. The remaining term homogeneous of degree $-1$ in $p$ is odd in $p$. Indeed the next term of $P$ is odd by the Taylor expansion of $d$, and the first variation of the remaining factors is linear in $p$. Thus it vanishes both on the symmetric finite grid with the small-line cutoff and in its integral. The same conclusion holds for a selected site line, now with the leading degree $-1$ term of $G$ and no term (2). The support is away from the coordinate seam in $p$, so there is no unmatched Nyquist point.

After these removals the remainder on each selected box is bounded by
$$
                      C s^{-4}                                   \tag{3}
$$
with the same estimate after any fixed number of $t\partial_p,s\partial_q$ derivatives including the cutoff. To check this explicitly, at a selected link the remaining factors before Taylor expansion scale at worst as $s^{-2}$ with derivatives costing $s^{-1}$ each. Thus two derivatives in $p$ cost at most $s^{-4}$. Multiply the Taylor remainder of order two by $t^{-2}$. The next term of $P$ times one derivative and its bounded remainder times the undifferentiated factors cost no more. At a selected site the remaining factors scale at worst as $s^{-3}$ and only one derivative is needed. These estimates hold on the Taylor segment since the other momenta stay comparably large. For the Haar term there is no $q$ and the remainder is bounded, with rescaled derivatives. When all lines have comparable scale $s$, the original integrands are bounded by $C s^{-4}$ with all rescaled derivatives by the table.

## 2. Error of quadrature

Here are the details for the sharp cutoff on the **lines**, including the case where some grid spacings are much smaller than $h$. An annulus of scale $t\ge1/r$ in a selected or independent variable has normalized discrete count at most $C(t+h)^4$. For $t\lesssim h$ use instead $C t^3(t+h)$ since at least three periods are $\ge r$. This refinement is important. In the continuum the corresponding count is $O(t^4)$ with no lower cutoff. All constants below allow fixed enlargements of dyadic annuli.


For a smooth dyadic box in two variables at scales $t\le C s$ and $t\ge C_0 h$ the normalized product-rule error is at most
$$
           C_J t^4 s^4\,M\,(h/t)^J,                               \tag{4}
$$
where the rescaled derivatives up to order $J>8$ are bounded by $M$. Use smooth partitions in $\rho$, apply Fourier summation on both variables and integrate $J$ times in a largest rescaled frequency coordinate. Every nonzero dual-grid frequency then gains the displayed factor times a summable inverse power. Here $C_0$ is sufficiently large that all relevant cutoffs equal one on retained lines. The corresponding one-variable estimate uses the same proof.

For the remainder (3) the absolute sum and integral on a selected box with $t\lesssim h$, $s\gtrsim h$, are bounded by $C h t^3$. Sum first over $t$ then over $s$ for a total $O(h^4(1+|\log h|))$. With $s\lesssim h$ as well the bound is $C h^2 t^3/s$, summing to $O(h^4)$, including the comparable region. At $t\gtrsim h$ use (4), giving $C_J t^4(h/t)^J$ per box. The sum is again $O(h^4(1+|\log h|))$. The one-variable bounded remainder costs $O(h^4)$. These estimates are for the discrete sum minus the **uncut** integral. On the small boxes absolute bounds on each handle all discontinuous cutoffs.

It remains to evaluate the error of the leading parts (2). Fix a smooth even bump $\beta$ equal to one near zero, compactly supported in the coordinate neighborhood. Define the single common tensor
$$
 E=\left(\frac1W\sum_{p\in\mathcal H}-\int_{\mathbb T^4}dp\right)
                                  \beta(p)P_{-2}(p).
$$
Then $\|E\|\le C h^2$ by the same dyadic bounds, using $h t^3/t^2$ at $t\lesssim h$ and smooth quadrature above it. With one line only, insert the bump at zero. Its smooth complement costs arbitrarily high powers of $h$ and the leading part contributes $E$ contracted with the constant open tensor.

For two variables first decompose $q$ into smooth annuli at scale $s$. Those with $s\lesssim h$ contribute at most $O(h^4)$ in total to either the leading sum or integral, by the count for $t\lesssim s$ and the bound $C t^{-2}s^{-2}$. Also $\|E\|\int_{\rho(q)\lesssim h}|L(q)|\,dq=O(h^4)$. For $s\ge C_0 h$ the restrictions on the other lines are inactive. At fixed $q$ replace the $p$ sum of $\chi(\rho(p)/\rho(q)) P_{-2}(p)$ by its integral plus $E$. The error is bounded by
$$
                 C_J s^2(h/s)^J.
$$
Indeed the difference of this cutoff and $\beta$ vanishes for $\rho(p)\le c s$ with a fixed $c>0$. Sum the smooth one-variable bounds at scales $\gtrsim s$ with $C_0$ enlarged accordingly. The $p$ integral and all its rescaled $q$ derivatives are $O_J(s^2)$ by localization and integrability. Thus after multiplication by $L(q)$, replacing the $q$ sum of the integral and $E$ terms by the $q$ integral costs at most $C_J s^4(h/s)^J$ per annulus. The preceding $p$ error has the same bound after summing $q$. In total one selected link gives
$$
                   E:\int L(q)\,dq+O(h^4).                       \tag{5}
$$
This computation leaves the hard variable in an **integral**, which avoids multiplying its own second-order sum error by a fixed nonzero tadpole integral.

## 3. The tensor multiplying the common error is zero

To identify the tensor in the sum of (5), replace one $Y$ covariance in every Wick pairing by a constant covariance $a\otimes a$ in direction and color, and sum over all choices of which line to replace. The value is exactly the quadratic coefficient in the expectation at background $a$. For a quartic polynomial this follows by choosing the two constant entries and pairing the remaining two. For the product of two cubic vertices, each selected line joins them. The two constant entries have to lie one at each vertex because $S_3(Y,a,a)$, interpreted by polarization, vanishes upon summation of the curl. All remaining pairings are the ordinary cross pairings, since a contraction inside a color-antisymmetric vertex is zero. For the gauge trace, replacing a link line sets its momentum to zero, leaving the two site momenta opposite or equal according to orientation. In all cases the unselected hard variables at zero inserted momentum are integrated with no cutoff. This is precisely $L$ in (2) contracted against $a\otimes a$, including the one-line terms. Equivalently one may use a centered scalar Gaussian times $a$ as the additional constant field and take the derivative in its variance at zero.

The resulting quadratic coefficient in the continuum momentum integrals is zero by [the flat determinant identity (2)](WILSON_THERMAL_HALF.md#2-constant-links-and-the-flat-determinant). Indeed pass to the limit along cubes omitting only zero, using integrability of the hard tensors $O(|q|^{-2})$ and their grid convergence by dyadic summation. The right hand side of that identity has zero limit after division by volume. The symmetric part of the summed open tensor therefore vanishes by polarization. Since $E$ is symmetric with the color identity and is the same for every selected link, the sum of all leading contributions in (5) vanishes. The estimates of §2 prove (1).

The result concerns **only** the Gaussian first correction at zero background. In particular it does not remove $O(k\ell)$ from the gauge-volume estimate, or turn a short-time trace upper bound into an energy separation.

