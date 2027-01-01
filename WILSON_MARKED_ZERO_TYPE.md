# An analytic trace estimate uniform in all momentum markings

26 December 2026 · Proof for review given the trace limits · [Shifted limit](WILSON_SHIFTED_TRACE_LIMIT.md) · [Earlier slope comparison](WILSON_INVARIANT_TUBES.md#3-a-bound-independent-of-the-denominator) · [Companion determinant method](../yang_mills_mass_gap/circle/plaquette_gap_20261211/physical/swarm/transfer/swap_branch.md)

## 1. Result

Use the limiting Wilson list of the first link. Fix the scale parameter, two positive spatial lengths and a real clock $t>0$. Let $x$ be the third spatial length. For $k\in\mathbb Z^3$ put
$$
                p_k(t,x)=\sum_{j:k_j=k} e^{t\eta_j(x)} .
$$
Use the true bulk subtraction, or subtract in addition a common planar term linear in $x$ in the exponents. Let $Z(t,x)=\sum_k p_k(t,x)$. Assume the trace limits and positive transfers there. In particular all arbitrarily short fixed clocks and arbitrarily small positive widths are available. This is important below.

The map $x\mapsto (p_k(t,x))_{k\in\mathbb Z^3}$ extends **holomorphically with values in $\ell^1$** to $\Re z>0$. Define
$$
           D_t(w,z)=\exp\!\left(-\sum_{n\ge1}
                             Z(nt,z)\frac{w^n}{n}\right)
$$
initially near $w=0$. It is entire in $w$ of order zero or polynomial, with no zero at the origin. With multiplicities included,
$$
 \boxed{\displaystyle
     \sum_k |p_k(t,z)|\ \le\
        \sum_{\omega:D_t(\omega,z)=0}|\omega|^{-1}
            \ \le\ C_{t,K}\qquad(z\in K\Subset\{\Re z>0\}).}         \tag{1}
$$
The constant on the right uses only ordinary rectangular data. The compact bound can be taken uniform on compact positive sets of the clock and fixed lengths. Consequently at every real interior length the **sum** of the absolute $n$-th derivatives of the marked parts is at most $C n!r^{-n}$ for any fixed circle of radius $r$ inside the half-plane. Arbitrary momentum masks of modulus at most one are allowed, including actual translations by real fractions of all spatial lengths. The differentiation is in the **length at fixed mask**.

## 2. Finite congruences

At first replace $k$ by a residue vector modulo $m$. Write $p_A$ for the sum over a union of residues $A$ and form the corresponding $D_{t,A}$. Let the empty and full sets be allowed. For each fixed $m$,
$$
           |p_A(nt,z)| \le C_m e^{c_m n}\qquad(\Re z>0)             \tag{2}
$$
locally uniformly in $z$, with $p_A$ holomorphic there. In detail one Fourier-projects by the finite translation group. For a time closing with shift fraction $p/q$ of the variable width, $q\mid m$, read that width as a clock divided by $q$, with length $qnt$ as the new spatial period. If the closing also shifts spectators, the period $qnt$ has the corresponding accumulated spectator shift. Drop the new unitary closing in modulus, take the real part of the new clock and read $qnt$ as time to drop its spectator shift also. This gives the ordinary bound $Z(qnt,\Re z/q)$. The geometry and the continuation from fine grid limits are detailed in [the invariant comparison §2](WILSON_INVARIANT_TUBES.md#2-lattice-projections-and-the-complex-variable), using only its translation terms here. More explicitly the first bound supplies locally bounded holomorphic lattice-clock functions, using neighboring integer powers for the real majorants. On a dense set of real widths with compatible rounding their limits are known by the shifted trace theorem. Normal families and uniqueness give the extension on the full half-plane. Both subtractions are linear in the width and preserved by the new area. Summing the finitely many Fourier terms and bounding each ordinary power sum by its first power sum raised to $n$ gives (2). For the full set take $m=1$.

It is not adequate to use (2) directly as $m$ grows. We first transfer a stronger real-axis determinant estimate at **each fixed** $m$.

## 3. Order zero

Write $D_{t,A}(w,z)=\sum_{l\ge0} d_l(z) w^l$ near zero. The coefficients are holomorphic on the half-plane, and on each compact subset $|d_l|\le C^{l+1}$ by (2), with $C$ possibly depending on the marking. On a compact interval of real widths it is the ordinary convergent product over the selected entries. For $0<s<1$,
$$
          \log |D_{t,A}(w,x)|
        \le\sum_{j:k_j\in A}\log(1+|w|e^{t\eta_j(x)})
        \le C_s|w|^s Z(st,x).                                     \tag{3}
$$
The last trace is bounded on that interval. On the circle $|w|=l^{1/s}$, Cauchy's estimate therefore gives
$$
               |d_l(x)|\le \exp(C'_s l)\,l^{-l/s}\qquad(l\ge1).
$$
This is where the availability of **all** small clocks improves the fixed-order regularization.

On any compact subset $K$ of the half-plane, for each $B>0$,
$$
                    |d_l(z)|\le C_B^{l+1} l^{-B l}.                 \tag{4}
$$
To see this, cover by finitely many discs centered on the positive real ray with closures inside the half-plane. Any point can be covered by moving the center sufficiently far to the right. Slit each disc along a compact real subinterval of its interior away from the point being estimated. On a smaller neighborhood the harmonic measure of the slit is bounded below by $\epsilon>0$. This follows by positivity and continuity of the harmonic measure in the connected slit disc. Apply the subharmonic maximum principle to $\log|d_l|$ with the improved real bound on the slit and the first exponential bound on the outer circle. Take $s<\epsilon/B$, then use the finite cover. This proves (4) with constants independent of the marking for the full determinant.

In particular all these functions extend jointly holomorphically to every finite $w$. For each $\alpha>0$,
$$
         \log^+|D_{t,A}(w,z)|\le C_{\alpha,K,A}(1+|w|^\alpha).
                                                                    \tag{5}
$$
For example, in (4) choose $1/B<\alpha$ and split the series at $(2 C_B |w|)^{1/B}$, beyond which it has a geometric tail. Constants can be uniform in the real parameters indicated in §1 because only compact bounds on real traces with fixed positive clocks were used. For any partition into finitely many residue classes, the determinants of the parts multiply to the ordinary determinant by their defining series.

## 4. Recovering the traces, with no remainder

Fix $z$ and first take $D=D_{t,A}$. Bound (5) with $\alpha=1/2$ and Jensen's formula at $2R$ give $O(1+\sqrt R)$ zeros with $|\omega|\le R$, and there is a small disc free of zeros by the expansion at zero. Thus the reciprocals are absolutely summable by dyadic shells. For the ordinary determinant the inner radius and sum bound can be uniform on the compact sets above.

For clarity, the first derivative at zero is determined entirely by the zeros. On $|w|<R$, with no zero on the circle, take the holomorphic logarithm vanishing at zero of
$$
          D(w)\prod_{|\omega|<R}
                 \frac{1-\bar\omega w/R^2}{1-w/\omega}.
$$
On the boundary each displayed quotient has modulus $|\omega|/R$, so the real part of this logarithm is bounded above by $C(1+\sqrt R)$. Its derivative at zero is $O(R^{-1/2})$ for large $R$ by the disc estimate for a holomorphic function with real part bounded above, or the first Fourier coefficient after subtracting from the upper bound. The terms $\bar\omega/R^2$ sum in modulus to $O(R^{-1/2})$ also. Letting $R$ increase gives exactly
$$
                p_A(t,z)=-D'_{t,A}(0,z)=
                       \sum_{\omega:D_{t,A}(\omega,z)=0}\omega^{-1}.
                                                                    \tag{6}
$$
The prime here denotes the $w$ derivative. No contribution can be hidden in a zero-free factor.

For any finite disjoint union of residue tests with a common modulus, include the complementary test. Their zero lists partition the ordinary list, even when there are multiple roots. Summing absolute values in (6) gives (1) for the finite partition with the **ordinary** right hand side, independent of the modulus.

## 5. Passing to the integer labels

Use successive factorial moduli and the residue containing one given integer vector. On the real line these sums decrease to the actual $p_k$ by finiteness of the total mass. The holomorphic functions are locally bounded independently of modulus by §4, hence converge locally uniformly to the unique extension. Any finite number of distinct integer labels are separated at large enough modulus, so the same absolute-sum bound holds over them. This proves (1).

For vector holomorphy, center a circle of radius $r$ in the domain and take coordinatewise Taylor coefficients. Sum the Cauchy bounds under the integral, obtaining an $\ell^1$ bound $C r^{-n}$ on each coefficient vector. The series therefore converges in $\ell^1$ on the open disc and equals the prescribed list in every coordinate. In particular the tails are uniformly small in that norm on every compact set by compactness of the image. Any union of residues is recovered by summing its integer parts, by analytic continuation. There is no extra mass on profinite characters at complex lengths.

One consequence is that for every bounded mask $a_k$, even one selected adversarially on the integer lattice, $\sum_k a_k p_k(t,x)$ is **jointly real analytic in the four positive lengths**, locally uniformly over all masks of norm at most one. In each spatial variable repeat this proof with the other lengths fixed, with uniform bounds there. In time use absolute convergence at the real part of the clock. On any compact product of intervals, continuation in one coordinate to a fixed small ellipse bounds the multivariate Chebyshev coefficients by $C\rho^{-\max_j n_j}$, for some $\rho>1$, by moving the largest-index contour. The series converges on a smaller product of ellipses, for example with radii less than $\rho^{1/4}$. This argument works in $\ell^1$ directly, by summing the absolute Cauchy bounds. In particular changes of the lengths can be expanded to any fixed order without a factor depending on a translation denominator.

This does not establish analyticity in the **angle** of translation, or a quantitative upper bound on the highest momentum that can occur below energy $E$. For that, a uniform bound with weights growing in the integer label would be useful. A bounded mask alone gives no such weight.
