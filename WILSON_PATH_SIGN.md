# Exponential suppression of a sign under a Wilson path flip

[Progress](WILSON_MASS_GAP_PROGRESS.md) · [Motion and earlier bound](WILSON_CUT_ROTATIONS.md#6-a-sign-test-on-the-raw-reading) · [All link gradients](WILSON_TOTAL_GRADIENT.md) · [Finite checks](scripts/wilson_path_sign.py) · [Record](data/wilson_path_sign.json) · [Lean](UnifiedTheory/Audit/WilsonPathSign.lean)

Use the ordinary stationary isotropic $SU(2)$ Wilson transfer with coefficient $b\ge1$ multiplying $1-\operatorname{Tr}(U_p)/2$. Write $a$ for the tick and $\pi$ for the stationary cut law. In numerical constants $\pi_{\rm math}$ denotes the circle constant.

On one spatial cut choose a path of $m$ distinct links. Use the [transported rotation](WILSON_CUT_ROTATIONS.md#6-a-sign-test-on-the-raw-reading) that flips the product in one step. For **any** square-integrable physical reading satisfying $g(R_1 x)=-g(x)$ almost everywhere, the one-tick Perron Markov operator and its spectral projection onto physical energies at most $E_*$ satisfy
$$
 \boxed{\displaystyle
    \|Pg\|_\pi^2\le 16e^{-m/(19b)}\|g\|_\pi^2,\qquad
    \|\Pi_{E_*}g\|_\pi^2\le
        \min(1,16e^{\,2aE_*-m/(19b)})\|g\|_\pi^2 .}              \tag{1}
$$
This includes the vacuum. There is no pressure or gap assumption. The sign is required for the actual reading before mean subtraction. The bound improves the power estimate at large $m/b$ even when the reading depends on individual links in the path. A path spanning a fixed physical length with $m$ of order $1/a$ has suppression exponential in $1/(ab)$.

## 1. The orbit and the conditional law

Write the oriented links as $u_j$, and set $P_j=u_1\cdots u_j$, $P_0=1$. For a unit imaginary quaternion $V$ chosen from retained links or fixed in a starting frame, set
$$
   u_j(t)=P_{j-1}^{-1}\exp(t\pi_{\rm math}V/m)P_{j-1}u_j .
$$
The prefixes become $\exp(jt\pi_{\rm math}V/m)P_j$. Hence the generators are constant along each orbit, the real transformations form a group and $P_m(1)=-P_m$. The triangular Haar change of variables preserves product Haar. Inverse links have the corresponding constant right velocity. The squared speeds sum to $d^2=\pi_{\rm math}^2/m$, and each speed is at most $r=\pi_{\rm math}/m$.

Use the [normalized temporal-gauge kernel](WILSON_CUT_ROTATIONS.md#1-statement) $K$, Perron vector $h$ and $P=h^{-1}Kh$. On three successive cuts $Y,X,Z$ the joint density against product probability Haar is
$$
             h(y)K(y,x)K(x,z)h(z).
$$
Fix $y,z$ and put $J(x)=K(y,x)K(x,z)$. The middle-cut conditional density is proportional to $J$. We prove the stronger pointwise estimate
$$
 \left|\int g(x)J(x)\,dx\right|
      \le \rho \int |g(x)|J(x)\,dx,\qquad
 \rho=\min\left(1,\frac{2\exp(9\pi_{\rm math}^2 b/(4m)-m/(38b))}
                                   {1-\exp(-m/(9b))}\right).    \tag{2}
$$
One can also condition on all retained links on the middle cut, for almost every such choice. The rotations act on the remaining product Haar with the same bounds. Multiplying $g$ by any bounded function invariant under $R_1$ preserves its sign.

## 2. Continuing only the action

For real $t$ let $\ell_x(t)=\log J(R_t x)$. Continue each exponential of a link generator to complex $t$. Use quaternion multiplication and scalar part, extended complex linearly. Inverted links continue by the inverse exponential. Thus $\ell_x$ has an entire extension given by the action and a real normalization constant. No continuation of $g$ or of a choice of velocities as a function of the links is needed.

In either copy of the kernel each spatial plaquette has coefficient $b/2$. Its derivative of order $k\ge2$ on the real axis is bounded in magnitude, before that coefficient, by the $k$th power of the sum of its four link speeds. This follows from the product rule and multiplicativity of the real quaternion norm. Each link belongs to four spatial plaquettes, and the temporal factor costs at most $b$ times the $k$th power of its speed. By the four-term square bound,
$$
       |\ell_x^{(k)}(u)|\le18b d^2(4r)^{k-2}\quad (u\in\mathbb R).
$$
Taylor expansion at $u$, keeping only the even terms in the real part, gives
$$
  \Re \ell_x(u+is)\le \ell_x(u)+9b d^2s^2\cosh(4r s).             \tag{3}
$$
Indeed $2/(2j+2)!\le1/(2j)!$. The real second derivative is at least $-18b d^2$. Interpolating between the two endpoints for $0\le u\le1$ and using the arithmetic-geometric mean inequality yields
$$
 J(R_u x)\le e^{9b d^2u(1-u)}
                 [(1-u)J(x)+uJ(R_1x)] .                         \tag{4}
$$

## 3. The odd Fourier modes

The function $B(t)=\int g(x)\exp(\ell_x(t))\,dx$ is entire. At fixed regulator the group is compact, the kernel is strictly positive and bounded, and the integrand on each bounded strip is dominated by a constant times $|g|$. A change of variables gives $B(u+1)=-B(u)$ on the real line, hence everywhere. Also $|g|$ is unchanged under $R_1$. Equations (3) and (4) therefore give, on the entire horizontal line,
$$
 |B(u+is)|\le
    \exp[9b d^2/4+9b d^2s^2\cosh(4r s)]\int |g|J\,dx .           \tag{5}
$$
The endpoints in (4) have the same integral against $|g|$. This avoids any stationarity assumption for the bare path flip under the conditional law.

The period is two and the even Fourier indices vanish. Shift the integral for the coefficient with odd index $k$ by $-i\,\operatorname{sign}(k)s$, for $s>0$. The vertical edges cancel by periodicity. The coefficient is bounded by (5) times $\exp(-\pi_{\rm math}|k|s)$. Summing the absolutely convergent series at zero gives
$$
 |B(0)|\le
 \frac{2\exp[9b d^2/4+9b d^2s^2\cosh(4r s)-\pi_{\rm math}s]}
             {1-\exp(-2\pi_{\rm math}s)}\int |g|J\,dx .           \tag{6}
$$
This estimate holds more generally for the Haar flows of the rotation test with the stated total and maximum speeds and constant generators on each orbit. The maximum speed matters in choosing $s$.

For the path choose $s=m/(18\pi_{\rm math}b)$. Then $4rs=2/(9b)\le1/4$ and $\cosh(4rs)\le32/31$ by summing the geometric majorant of its Taylor series. Consequently
$$
       9b d^2s^2\cosh(4rs)-\pi_{\rm math}s
          \le (32/31-2)m/(36b)\le-m/(38b).
$$
This proves (2). For $m/b\le52$ one has $4e^{-m/(38b)}\ge1$. Above 52 the prefactor $2\exp(9\pi_{\rm math}^2b/(4m))/(1-e^{-m/(9b)})$ is less than four. Hence $\rho\le4e^{-m/(38b)}$ throughout.

## 4. Transfer consequence and scope

By conditioning twice, (2) implies
$$
  |Pg(Y)|=|\mathbb E[g(X)\mid Y]|
     \le \rho\,\mathbb E[|g(X)|\mid Y]=\rho\, P|g|(Y).
$$
The stationary $L^2$ contraction gives the first bound of (1). On the specified spectral band the eigenvalues of $P$ are at least $e^{-aE_*}$, giving the second.

A fundamental trace of a closed simple path has the required sign. Here is an example using the interior. Close the first $j<m$ links by a retained path to make a based holonomy $H$. Choose $V$ covariantly from the normalized imaginary part of another retained based loop, ignoring its Haar-null degenerate set. The complex number $A=\operatorname{Re}H-i\operatorname{Re}(VH)$ is gauge invariant and transforms by $e^{ij\pi_{\rm math}/m}$ in one step. When $j$ divides $m$, the real and imaginary parts of $A^{m/j}$ satisfy the sign identity.

The conclusion applies individually to readings with this sign. An arbitrary linear combination with different path flips need not have any one common sign. For [overlapping axis-aligned rectangles](WILSON_RECTANGLE_SPAN.md) one can control the cancellations by a separate conditional density estimate. There is no uniform bound here for cancellations in a cutoff-dependent expansion into such readings. In particular oddness under an exchange of spacetime axes does not imply this link identity. Equation (1) by itself cannot exclude all signals reaching arbitrarily small positive energy.

The [replay](scripts/wilson_path_sign.py) checks transported motion, a sign depending on an internal link, complex plaquette estimates and conditional orbits on aligned straight rows. The [Lean checks](UnifiedTheory/Audit/WilsonPathSign.lean) cover scalar steps. The conditional argument and analytic continuation are mathematical proofs for review.
