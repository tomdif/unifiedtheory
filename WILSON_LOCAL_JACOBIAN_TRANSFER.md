# Recovering scalar plaquette derivatives from a Wilson gradient

27 December 2026 · Proof for review · [Local matrix](WILSON_OCTAHEDRAL_FACE_CHART.md) · [Simultaneous derivatives](WILSON_PLAQUETTE_DERIVATIVE_BUDGET.md)

## 1. Statement

Use the four-dimensional $SU(2)$ Wilson measure with $b\ge0$, on a periodic lattice of spatial periods at least three and time period at least two, or in the stationary time law on a finite spatial torus. Write $\pi$ for the marginal of one spatial slice. Denote its set of plaquettes by $\mathcal F$. Use the variables
$$
 t_f=(1+b)(1-\operatorname{Re}U_f),\qquad
             h=(1+b)^{-1/2},\qquad f\in\mathcal F .
$$
Let $G$ be any polynomial of total degree at most $m$ in this scalar list, complex coefficients allowed. Write $g(X)=G(t(X))$ on spatial fields. Use $\partial_f$ for differentiation of the **polynomial in independent scalar variables**, and $\nabla_x$ for the eighteen orthonormal link derivatives on the six spatial links incident to $x$. Then for any incident face $f$ and any $1\le p\le2$,
$$
     \big\|R_x^{-11}(\partial_f G)(t)\big\|_{p,\pi}
                            \le C_m h\,\|\nabla_x g\|_{p,\pi},           \tag{1}
$$
where $R_x=1+\max_{f'\ni x}|\operatorname{Im}H_{f'}|/h$ uses the twelve spatial faces through $x$. The constant is independent of the periods, all coefficients and $b$. For $1\le q<p\le2$ the unweighted estimate is
$$
        \|(\partial_f G)(t)\|_{q,\pi}\le
                      C_{m,p,q} h\,\|\nabla_x g\|_{p,\pi}.             \tag{2}
$$

## 2. A polynomial bound over a half ball

Fix an initial configuration $X$ on the slice and perform the changes $X(z)$ of [the matrix calculation](WILSON_OCTAHEDRAL_FACE_CHART.md#2-independent-changes-in-the-twelve-rows). Let $B_+$ be any half of the unit ball in $\mathbb R^{36}$ cut through the origin. If $Q$ is a scalar polynomial of total degree at most $m$ in the face variables, then
$$
   |Q(t(X))|^p
       \le C_m\int_{B_+}
           |\det M(z)\, Q(t(X(z)))|^p\,dz .                             \tag{3}
$$
Indeed $D(z)=\prod_{ij}d_{ij}(z)$ is between $1$ and $(5/4)^{12}$ and $D(0)=1$. Each spatial face uses each of the changed links at most once. Hence $W(z)=D(z)^m Q(t(X(z)))$ is an ordinary polynomial of bounded degree depending only on $m$. Its constant coefficient is the value on the left before taking the power. By (3) and (5) of the matrix calculation the numerator $N$ of the determinant has degree at most 24 and coefficient norm at least $1/4$.

For such bounded degrees, $\int_{B_+}|N W|^p$ is bounded below by $c_m\|\operatorname{coeff}N\|_2^p\|\operatorname{coeff}W\|_2^p$. To prove it, normalize both coefficient norms to one and use compactness of the two unit spheres, the closed interval of exponents and the unit normals of the half balls. The continuous integral is positive since a product of two nonzero polynomials is nonzero and cannot vanish on an open set. Zero polynomials satisfy the claimed bound directly. Removing the bounded denominators proves (3).

At the configuration $X(z)$ the chain rule in the twelve selected columns of the star gives
$$
             h(\nabla_x g)_{\rm sel}= M(z)^{\mathsf T}
                                ((\partial_{f'}G)(t(X(z))))_{f'\ni x} .
$$
All other spatial faces are constant in those derivatives. Multiply by the adjugate and apply [the bound (6)](WILSON_OCTAHEDRAL_FACE_CHART.md#2-independent-changes-in-the-twelve-rows). Setting $Q=\partial_f G$ in (3) gives
$$
  R_x^{-11p}|(\partial_f G)(t(X))|^p\le C_m h^p
                  \int_{B_+}|\nabla_x g(X(z))|^p\,dz .                \tag{4}
$$
Here $R_x$ refers to the initial configuration. The half ball remains free to depend on all original variables.

## 3. Integrating in the Wilson probability

Condition on all spacetime links except the twelve selected outer links. In particular the six links used for the conjugations are fixed. Let $\rho$ be the normalized Wilson conditional density on the selected links relative to Haar. Along the changes with argument $s z$, $0\le s\le1$, one has
$$
     \left|\frac{d^2}{ds^2}\log\rho(X(s z))\right|
                              \le C b h^2 |z|^2\le C.                 \tag{5}
$$
Indeed the first and second derivatives of $q(s h z_{ij})$ are bounded by $C h|z_{ij}|$ and $C h^2|z_{ij}|^2$, respectively. Inverses and the fixed left and right factors preserve these estimates. Use the four-factor product rule on each affected face, and at most six incidences per changed link. This also works when a temporal neighbor is identified across periodic time.

At each initial field choose $B_+$ where the first derivative of this log density at zero is nonnegative. That derivative is linear in $z$, and in the zero case choose a fixed half. By (5), $\rho(X)\le e^C\rho(X(z))$ throughout the chosen half. Multiply (4) by $\rho(X)$, substitute this upper bound inside the integral and enlarge to the full unit ball. At **fixed** $z$, the changes preserve conditional product Haar because the conjugating links are held fixed. Integrating gives (1) after removing the conditioning. This step also proves (1) in any fixed such exterior before integration in it.

By the [simultaneous face bound](WILSON_FACE_LAPLACE_ORDER.md#1-bound), $R_x$ has moments of every fixed order uniformly in the parameters. For $b\ge1$, use $|\operatorname{Im} H|^2\le2(1-\operatorname{Re} H)$ and $(1+b)/b\le2$. For $0\le b\le1$ use the deterministic bound. The periodic estimate passes to stationary time by taking the time period to infinity on a fixed spatial lattice, using the positive transfer kernel and the simplicity of its top eigenvalue. Hölder in (1) with $1/q=1/p+1/r$ gives (2) with cost $\|R_x^{11}\|_r$. The unweighted estimate uses the sampled Wilson marginal. It need not be uniform under arbitrary changes of the exterior law.

The argument controls derivatives of a scalar face polynomial despite constraints on the underlying group links. Only its dependence through spatial plaquette traces is used. A general Wilson loop extending through the star adds terms to the chain rule and is outside this assertion.

## 4. A polynomial cost in the degree

For $m\ge1$ the constants in (1) and (2) can be taken as
$$
       C_m\le [C(1+m)]^C,\qquad
       C_{m,p,q}\le [C(1+m)]^C\,r^{11/2},
                     \qquad 1/r=1/q-1/p .                              \tag{6}
$$
The moment bound follows by integrating the tail $\mathbb P(R_x\ge s)\le C e^{-c s^2}$ from the same face inequality. To check the degree dependence in (3), use the part of $B_+$ of radius $a=(1+m)^{-1/2}$. On this set $D^{m+1}\le e^3$. Rescale it to the unit half ball. The coefficient norm of $N(a\,\cdot)$ is at least $a^{24}/4$. Let $K$ be the maximum of $|W(a\,\cdot)|$ on the unit half ball, attained at $z_*$. The degree of $W$ is at most $24m$ since each affected numerator over $D$ has degree at most 24.

A scalar polynomial of degree $n$ on $[0,1]$ has derivative bounded in modulus by $C(1+n)^3$ times its supremum. To see this, substitute $(1+\cos t)/2$ and use the cosine expansion through $n$. Each coefficient is bounded by twice the supremum, and differentiating $\cos(jt)$ in the original variable costs at most $2j^2$ by $|\sin jt|\le j|\sin t|$. Apply the bound on every segment from $z_*$ to the fixed interior ball of radius $1/4$ centered at half the inward unit normal. With a common parameter $\gamma=c(1+m)^{-3}$ the image of the interior ball under $y\mapsto (1-\gamma)z_*+\gamma y$ is a ball of radius $\gamma/4$ on which $|W(a\,\cdot)|\ge K/2$.

For a polynomial $P$ of degree at most 24, on any ball of radius $\eta\le1$ and center of norm at most one its $L^p$ norm in ordinary Lebesgue measure is at least $c\,\eta^{24+36/p}\|\operatorname{coeff}P\|_2$. Indeed rescale and translate to the unit ball, use equivalence of norms there uniformly for $1\le p\le2$, and bound the inverse transformation on coefficients by $C\eta^{-24}$ by the binomial formula. Apply this to $N(a\,\cdot)$ on the small ball. All losses, including the rescaling volume $a^{36}$, are polynomial in $1+m$. Since $K\ge|W(0)|$, this proves (6).
