# How well can the outside of a time slice predict a plaquette polynomial?

27 December 2026 · Proof for review · [Derivative estimate](WILSON_PLAQUETTE_DERIVATIVE_BUDGET.md) · [Earlier comparison in link degree](WILSON_SPARSE_POLYNOMIAL_COST.md)

## 1. A cost independent of bare coupling

Use the four-dimensional $SU(2)$ Wilson measure of [the local estimate](WILSON_LOCAL_JACOBIAN_TRANSFER.md#1-statement) and the same spatial slice. In this note let $g=F(t)$ be any polynomial of degree at most $m\ge1$ in the spatial plaquette half traces, written in the variables $t_f=(1+b)(1-\operatorname{Re}U_f)$. Coefficients may vary arbitrarily with the lattice and coupling. Let $\mathcal A$ be any nonempty list of nonzero multi-indices containing every nonzero $\alpha$ coordinatewise dominated by an exponent of a monomial in $F$. Use distinct indices and truncate at degree $m$. For $k$ faces one can always use $\binom{k+m}{m}-1$ indices. A sum of $n$ degree-$m$ readings each using at most $k_0$ faces can use at most $n(\binom{k_0+m}m-1)$.

Write $\mathcal O$ for all links outside this spatial slice, including the time links. Then
$$
 \boxed{\displaystyle
        \operatorname{Var}_\pi g \le |\mathcal A|\,[C(1+m)]^{C m}
                       \ \mathbb E\operatorname{Var}(g\mid\mathcal O) .} \tag{1}
$$
Time may be stationary or periodic. This uses no pressure derivative, transfer trace estimate or assumption of weak coupling. It includes arbitrary spatially distributed sums and products. The exponent is the degree in plaquette traces alone, and **the base does not grow with $b$**. There is still a cost for the number of distinct indices. The [earlier linear covariance comparison](WILSON_PLAQUETTE_LIMIT.md) gives much more information in the linear case on prescribed cubes under its additional assumptions.

## 2. Proof

Let $t'$ be an independent copy of $t$ with the same cut marginal. At every fixed $t$, by polynomial Taylor expansion and the definition of variance,
$$
 \begin{aligned}
  \sqrt{\operatorname{Var}_\pi g}
   &\le \|F(t')-F(t)\|_{2,t'}\\
   &\le\sum_{\alpha\in\mathcal A}
       |(\partial^\alpha F)(t)|\,\|(t'-t)^\alpha\|_{2,t'}/\alpha! .
 \end{aligned}
$$
Average in $t$ and apply Hölder to each term with exponent $s_j=2-j/(2m^2)$ for $j=|\alpha|$. The conjugate $s'_j$ lies between 2 and 3. Therefore
$$
   \left\|\|(t'-t)^\alpha\|_{2,t'}\right\|_{s'_j,t}
       \le\|(t'-t)^\alpha\|_{3,(t,t')}
       \le (C j)^j .                                                   \tag{2}
$$
Indeed the [face estimate](WILSON_FACE_LAPLACE_ORDER.md) gives $\|t_f\|_r\le Cr$ for $r\ge1$, using the trivial bound for $b\le1$. Apply Hölder with $j$ factors at order $3j$ including repetitions. The stationary case follows as in [local recovery](WILSON_LOCAL_JACOBIAN_TRANSFER.md#3-integrating-in-the-wilson-probability). Independence among the coordinates of a single sample is not used.

Apply Cauchy to the sum with $|\mathcal A|$ terms. The sum of the squared $L^{s_j}$ norms of the derivatives is bounded by [the simultaneous estimate (1)](WILSON_PLAQUETTE_DERIVATIVE_BUDGET.md#1-result), summed over the orders $1\le j\le m$, since it includes at least one ordering of every multi-index. The resulting power of $1+m$ and (2) are absorbed in the stated factor. This proves (1).

## 3. Implications and limitations

Set $K=|\mathcal A|[C(1+m)]^{Cm}$, choosing the constant so $K\ge1$. On a finite spatial torus in stationary time let $P$ be the positive one-tick transfer in the physical space and $E_\lambda$ its projection on $[e^{-\lambda},1]$. For any centered unit-norm $g$ as above,
$$
 \|P g\|^2\le1-1/K,\qquad
 \|(1-E_\lambda)g\|^2\ge \big(1-e^{2\lambda}(1-1/K)\big)_+ .            \tag{3}
$$
Indeed $\mathbb E\operatorname{Var}(g\mid\mathcal O)\le1-\|P g\|^2$ by retaining only the preceding slice, and $\|P g\|^2\ge e^{-2\lambda}\|E_\lambda g\|^2$. If $u$ is any centered unit vector in this spectral window then
$$
  \inf_{G}\|u-G(t)\|\ \ge\
       \frac{(1-\sqrt{K(1-e^{-2\lambda})})_+}{1+\sqrt K} .              \tag{4}
$$
The infimum uses the indicated degree and fixed downward list, including constants. Center the approximant $v=G(t)$, decreasing the error $\epsilon=\|u-v\|$. By (1),
$$
      1-\epsilon\le\|v\|\le\sqrt K\|(I-P^2)^{1/2}v\|
                     \le\sqrt K(\sqrt{1-e^{-2\lambda}}+\epsilon).
$$
This gives (4).

For $D$ ticks per physical unit tending to infinity, take $\lambda=A/D$ with $A$ fixed. The estimate excludes a fully low-energy centered unit polynomial whenever $K(1-e^{-2A/D})<1$. In particular it applies if $m\log(1+m)=o(\log D)$ and $|\mathcal A|\le D^{1-\eta}$ for any fixed $\eta>0$. There is no restriction on the growth rate of $b$. For fixed degree and a sum of readings on a fixed number of faces per term, even $n=o(D)$ terms suffice.

Even when $K=o(D)$, a bound of order $1/\sqrt K$ on the approximation error may vanish. The argument gives no invariance of the polynomial space under heat evolution. It cannot be iterated by applying (1) to successive heat images without controlling them. A general bound for the scalar spectrum at physical time or a positive continuum mass does not follow.
