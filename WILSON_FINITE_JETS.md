# A real derivative test at the asymptotic-freedom scale

24 December 2026 AST · Proof for review · [Sparse pressure theorem](WILSON_SPARSE_PURITY.md) · [Small complex disk](WILSON_TANGENT_TRACES.md) · [Gemini Route D Wave 39](mass_gap_swarm_20261221/route_d_rg_bridge/WAVE39_NEUTRAL_TORELON_VESENTINI_AND_BINARY_CUBE_REAL_AXIS.md)

## 1. Statement

This gives a sufficient condition for a uniform physical lower bound along a Wilson trajectory with the indicated mesh scaling. The condition concerns finitely many derivatives of **real ordinary pressures** at each tested size. There is no assumption on zeros or spectra of complex Wilson transfers outside a fixed strong-coupling disk. The derivative estimate in (3) at large real couplings remains open.

Use the ordinary four-dimensional $SU(2)$ Wilson law with plaquette factor $\exp(b\,\operatorname{Tr}U/2)$. As in the [sparse pressure theorem](WILSON_SPARSE_PURITY.md) write
$$
    d_{t,N}(b)=\frac{2\log Z(t,N,N,N;b)-\log Z(2t,N,N,N;b)}
                        {2tN^3}.
$$
Use even $t$, with $N=2t$, or send $N\to\infty$ through even integers at fixed $t$. Call the latter function $d_{t,\infty}$. In that case one direction is periodic and the other three are infinite. A common scalar per site cancels, including all its derivatives. Set
$$
 h=\frac{11}{6\pi},\quad \kappa=\frac{\pi}{2h}=\frac{3\pi^2}{11},
 \quad G(x)=-\log\tanh(\kappa x/2)\quad(x>0).
$$
Choose an odd, strictly increasing smooth real coordinate $b=\psi(x)$, analytic on $|w|\le0.58$ with
$$
 \psi(0)=0,\qquad
 \max_{|w|\le0.58}|\psi(w)|\le0.585,\qquad
 \max_{|w|\le r_0}|\psi(w)|\le0.096,\quad r_0=0.09595.              \tag{1}
$$
Only real derivatives of $\psi$ are used elsewhere. Examples include the identity and the maps in §6.

Fix $X>r_0$, $B=\psi(X)$ and $A=X+1$. For either choice of spatial size let $F_t(x)=d_{t,N}(\psi(x))$ and
$$
               K_t(x)=1+\left\lceil\frac{7\pi t}{2\cosh(\kappa x)}
                                                \right\rceil .     \tag{2}
$$
In particular $K_t(x)\le11t+1$. On any unbounded sequence of even $t$, suppose
$$
 \boxed{\qquad M_t=\max\left(1,\
         \sup_{\substack{0\le x\le A\\0\le k\le K_t(x)}}
                 \frac{h^k}{k!}|F_t^{(k)}(x)|\right)
                               =\exp(o_B(t)). \qquad}              \tag{3}
$$
For the thermodynamic version assume $F_t$ has continuous derivatives on this interval through the maximum order used, or use the finite-volume alternative in §5. The cost in (3) includes the *difference* of the two normalized derivatives. Bounds uniform in $B$ or an absolute bound independent of $t$ are unnecessary. The test need hold only for a sequence depending on $B$.

Then for that sequence
$$
 \boxed{\quad 0\le F_t(X)\le \exp[-m(X)t+o_B(t)],\qquad
 m(X)=7[G(X)-G(2A-X)-G(2A+X)]>13.8\,e^{-\kappa X}.\quad}             \tag{4}
$$
For $N=2t$, the [finite conclusion](WILSON_SPARSE_PURITY.md#2-finite-cubes-including-odd-intermediate-sides) is $\liminf_L\gamma_L(B)\ge m(X)$, with convergence of the long thermal trace to the vacuum and exponential clustering on periodic-cube limits. For $N=\infty$, the [infinite-volume conclusion](WILSON_SPARSE_PURITY.md#3-infinite-spatial-volume-with-just-a-subsequence-of-good-clocks) excludes energies in $(0,m(X))$ for those limits, with a simple vacuum in almost every time-ergodic component. The second version can discard subextensive finite-volume contributions.

## 2. A common small disk for both spatial prescriptions

On even tori each partition is even in $b$. Multiply each positive link in direction $\mu$ at $j$ by the central sign $(-1)^{\sum_{\nu<\mu}j_\nu}$. The transformation is periodic and flips every plaquette sign. Thus all real bounds (3) hold on $[-A,A]$. No values at a negative physical coupling have to be estimated separately.

Here is a uniform strong-coupling estimate for all even $N\ge2t$ and for $N=\infty$,
$$
    \sup_{|w|\le r_0}|d_{t,N}(\psi(w))|
          \le C\exp[-c_0 t],\qquad
    c_0=4\log(3.5/0.096)>7G(r_0)+0.0176 .                         \tag{5}
$$
For $N=2t$ this follows for $t\ge2000$ by [trace interpolation (1)](WILSON_TANGENT_TRACES.md#1-a-finite-volume-bound) at both clocks. The Perron terms cancel. Use $|\log(1+s)|\le2|s|$ at $|s|\le1/2$ and divide by $2tN^3$. The branches are fixed at zero.

For larger $N$ we do **not** sum that trace estimate in arbitrarily large volume. Use the [absolute cluster bound](WILSON_LOWEST_SITE.md#5-from-the-finite-checks-to-the-spectrum) with the [complex coefficient comparison](WILSON_FISHER_SOURCE.md#4-an-independent-disk-excluding-the-loss-measure). This gives analytic log partition germs in $|b|<0.590$ for all periods at least 52. Indeed the absolute majorant controls the entire finite-torus log expansion at the complex coefficients, including wrapping clusters. One may scale all activities from zero inside that majorant and exponentiate the convergent log. Removed one-plaquette scalars are nonzero there. The logs per site are uniformly bounded at $|b|\le0.585$. Alternatively their real parts are at most $6|b|$ from the original integral and they vanish at zero, so the same local bound follows by the disk estimate for positive real part.

The difference $d_{t,N}-d_{t,2t}$ vanishes through Taylor order $8t-1$ at zero. Change the three spatial directions separately, once on each of the two time shapes. For the side being changed the two lengths are at least $2t$ with all other lengths fixed. The rank-one transfer germ [equation (6)](WILSON_SINGLE_DOUBLING.md#2-strong-coupling-order-for-one-finite-difference) gives the claim per site for each change. Apply Schwarz on the disk of radius $0.585$. The resulting error is bounded by
$$
                  C(0.096/0.585)^{8t},\qquad
                 8\log(0.585/0.096)>c_0 .
$$
This proves (5). At fixed $t$ the real film limit exists by (1) of the sparse theorem and pressure monotonicity. Normality and uniqueness on a real interval give the same analytic limit in the small disk. We have also proved a common bound for $F_t$ on $|w|\le0.58$.

## 3. An extension using the real measurements

Put $w=x+iy$, $v=|y|/h$ and
$$
  s(x)=1/\cosh(\kappa x),\quad a_t(x)=(7\pi/2)t s(x),\qquad
  \chi_k=\chi(k-a_t(x)).
$$
Use $\chi(u)=1$ for $u\le0$, $1-3u^2+2u^3$ for $0<u<1$, and zero for $u\ge1$. In the rectangle $|x|\le A,|y|\le h$ set
$$
             U_t(w)=\sum_{k\ge0}\chi_k\frac{(iy)^k}{k!}F_t^{(k)}(x).
                                                                    \tag{6}
$$
This agrees with $F_t$ on the real axis. It has degree at most $\lceil a_t(x)\rceil$ and uses (2) on differentiation. With $2\bar\partial=\partial_x+i\partial_y$,
$$
  2\bar\partial U_t=\sum_{k\ge0}\frac{(iy)^k}{k!}
     [(\chi_k-\chi_{k+1})F_t^{(k+1)}(x)+\chi_k' F_t^{(k)}(x)] .
$$
The terms in parentheses are supported at $k>a_t-1$ and $k>a_t$, respectively. There are at most three active indices, with $|\chi_k'|\le C t$. Thus $|U_t|\le(11t+2)M_t$ and $|\bar\partial U_t|\le C(t+1)M_t v^{a_t(x)-1}$. We will use a sharper bound near $v=0$.

On the circle $|w|=r_0$, use analyticity on the disk of radius $0.48$ around $x$, contained in $|w|\le0.58$. The Taylor error in (6) is at most $C(0.096/0.48)^{a_t(x)}$. Here $\frac{7\pi}{2}\operatorname{sech}(\kappa r_0)\log 5>c_0$. Consequently $|U_t|\le C e^{-c_0t}$ on this circle.

## 4. Extracting the rate by the Cauchy–Pompeiu formula

Set $D(w)=\tanh(\kappa w/2)$. On the rectangle with the disk $|w|\le r_0$ removed, the holomorphic multiplier
$$
        J_t(w)=\left(\frac{D(2A-w)D(2A+w)}{D(w)}\right)^{7t}
$$
has modulus at most one on the outer boundary. On the horizontal edges every factor has modulus one. On either vertical edge one numerator has the same modulus as the denominator, and the other has modulus at most one. Everywhere inside, $|J_t|\le |D(w)|^{-7t}$. On $|w|=r_0$ use $-\log|D(w)|\le G(r_0)$ by the [circle comparison](WILSON_FISHER_SOURCE.md#3-from-3-to-1). With (5) and the Taylor error this gives $|J_t U_t|\le C$ on the inner circle.

To bound the area term, the identity and convexity estimate
$$
 -\log|D(w)|=\operatorname{arctanh}(s(x)\cos(\pi v/2))
            \le s(x)\log\cot(\pi v/4)                              \tag{7}
$$
hold for $0<v\le1$. The derivative of $\log\tan(\pi v/4)$ with respect to $\log v$ is $(\pi v/2)/\sin(\pi v/2)\le\pi/2$. Integrate up to one to obtain $\tan(\pi v/4)\ge v^{\pi/2}$. Therefore $|J_t|\le v^{-a_t(x)}$. On $v\ge1/2$ the single lost power of $v$ in §3 costs at most two. On $v\le1/2$ use $\tan(\pi v/4)\ge(\pi/4)v\ge v^{3/2}$ instead. For all sufficiently large $t$ at fixed $A$,
$$
          a_t(x)-1-\frac{21}{2}t s(x)
             \ge \frac{7(\pi-3)}{2} t\,s(A)-1\ge0.
$$
This also bounds the product as $v\to0$. Hence $|\bar\partial(J_t U_t)|\le C(t+1)M_t$ throughout the punctured rectangle.

Apply the [Cauchy–Pompeiu formula](https://www.mat.univie.ac.at/~armin/lect/complex_analysis.pdf#page=52) to $J_t U_t$ at the real interior point $X$. The integral of $1/|w-X|$ is finite over the area and over both boundaries. This gives
$$
    |F_t(X)|e^{m(X)t}=|J_t(X)U_t(X)|\le C_X(t+1)M_t,               \tag{8}
$$
where $C_X$ is independent of $t$. This works for a nonanalytic real function with just the stated derivatives. In particular no identity theorem is being applied to the truncation (6).

Since $G(u)=2\operatorname{arctanh}(e^{-\kappa u})$, convexity gives $G(u+d)\le e^{-\kappa d}G(u)$ for $d\ge0$. Both reflected arguments exceed $X$ by at least two. Thus $m(X)\ge14(1-2e^{-2\kappa})e^{-\kappa X}>13.8 e^{-\kappa X}$. This proves (4).

## 5. Which measurements enter

For a finite periodic rectangle $\mathscr L$, let $S=\sum_\square\operatorname{Tr} U_\square/2$ over its unoriented plaquettes. With ordinary real expectation at $b=\psi(x)$, write $C_j(S)$ for the $j$th cumulant. For $k\ge1$ each normalized log derivative is given by
$$
 \frac{1}{k!\,|\mathscr L|}\partial_x^k\log Z_{\mathscr L}(\psi(x))
     =\frac1{|\mathscr L|}\sum_{j=1}^{k}\frac{C_j(S)}{j!}
                   [u^k]\left(\sum_{i=1}^k
                              \frac{\psi^{(i)}(x)}{i!}u^i\right)^j .
                                                                    \tag{9}
$$
This follows by composing the Taylor polynomials of the cumulant generating function and the reparametrization. Difference the two shape densities **before** bounding the absolute value. The $k=0$ quantity is bounded uniformly on a compact real coupling range by the plaquette bound. The test asks for bounds over a real interval. A finite set of sampled values with statistical error would not establish it.

For the film version one may use finite $N\to\infty$ through any subsequence at each fixed good $t$. It suffices to replace $M_t$ by a lower limit of the finite-volume maxima in (3) over these $N$. Indeed (5) holds uniformly for $N\ge2t$ and all constants in (8) are independent of $N$. Pass to the real limit at $X$ first. No differentiability of a thermodynamic pressure or exchange of derivatives with an infinite-volume limit is needed in this variant.

A more flexible option in either test is to use approximating real functions $\widetilde F_t$ which agree with the analytic germs in the strong disk up to the bounds used in §3. Precisely, require (3) on the symmetric interval for these functions and $|\widetilde U_t(w)|\le e^{-7G(r_0)t+o_B(t)}$ on the inner circle for their extensions (6). If $|F_t(X)-\widetilde F_t(X)|\le e^{-m(X)t+o_B(t)}$, (8) gives the same conclusion. This specifies the error needed if a separate method discards a contribution.

## 6. Power correction and finite crossover region

For $0\le\rho\le1$ take the odd coordinate
$$
 \psi(x)=x+\rho\left[
    \operatorname{arsinh}(x/10)-x/\sqrt{100+x^2}\right].             \tag{10}
$$
The derivative of the bracket is $x^2/(100+x^2)^{3/2}$. On a disk of radius $r\le0.58$ the bracket is bounded by $r^3/[3(100-r^2)^{3/2}]$ by integrating along radii. This verifies (1). One may additionally subtract $\lambda D_0\tanh(x/D_0)$ with $0\le\lambda<1$, $D_0\ge10$ fixed once for the trajectory. This preserves strict increase and (1). Indeed
$$
 |w-D_0\tanh(w/D_0)|\le \frac{4r^3}{3D_0^2}
$$
there by integrating $\tanh^2(w/D_0)$ and using $|\tanh z|\le2|z|$ at $|z|\le0.058$ from the power series for $\sinh,\cosh$. Combine this with $(1-\lambda)w$ and the bracket estimate. The subtraction permits a long stretch of the real coordinate in a bounded interval of bare couplings.

For fixed such choices and $B=\psi(X)\to\infty$,
$$
       e^{-\kappa X}\asymp B^{\kappa\rho}e^{-\kappa B}.
$$
In particular $\rho=17/(11\pi^2)$ gives $\kappa\rho=51/121$. Along any trajectory with lattice spacing $a(B)\asymp B^{51/121} e^{-\kappa B}$, condition (3) at each $B$ gives a positive lower bound in physical units. The thermodynamic limit is taken **first at each fixed mesh**. The onset lengths in this argument may grow arbitrarily fast with $B$.

For example, suppose the resulting states have a limit with a dense family of positive-time words whose reflected pairings at nonnegative physical separations are limits of the corresponding lattice pairings, with convergence at zero separation in the reflected form and for translated copies. In a clustering sequence of these states, the centered lattice spectral bound at gap $m(X)$ passes at time $s$ by rounding $s/a(B)$ down. If keeping a whole ground space instead, apply the same bound to differences over one fixed positive physical displacement. These annihilate the lattice invariants. On the limiting spectral measures the squared multiplier is $(1-e^{-dE})^2$ for displacement $d>0$, strictly positive for finite positive energy. Thus spectral exclusion passes on that dense family. This argument assumes the required limits, normalizations and reconstruction. It does not establish convergence of a mesh-first sequence on shrinking finite tori, nontriviality of the fields, or the continuum Yang–Mills problem for any group.

## 7. What the test avoids and what is open

A sector contribution with real action of order $t^2$ can produce complex zeros very close to the real axis on the scale relevant to a holomorphic argument. Derivatives only through order $O(t)$ may be insensitive to it. For example the real function $\log(1+\exp[-t^2 e^{-2\kappa x}])$ is $O_A(e^{-c_A t^2})$ on $|\Re x|\le A+1$, $|\Im x|\le h/3$, for some $c_A>0$, using the analytic log near one. Hence all its normalized derivatives through $11t+1$ on $[-A,A]$ satisfy (3) even after multiplication by any fixed polynomial in $t$. Its logarithmic singularities occur at $|\Im x|=h/2$ for suitable real parts, since the exponent can be an odd multiple of $i\pi$. This is a control example for the [Wave 38–39 torelon argument](mass_gap_swarm_20261221/route_d_rg_bridge/WAVE38_2LOOP_ANTISTOKES_COMPLEX_MK_AND_SINGLE_CUBE_DYADIC.md). It does not identify an actual part of the Wilson pressure.

The missing input is a bound such as (3) on Wilson pressure differences at weak coupling. Neither the location of the known strong-coupling disk nor pointwise boundedness of the real pressure supplies it. The proof above is consistent with the possibility that (3) fails.

## 8. Reproduction

Run `python3 -B scripts/wilson_finite_jets.py` to reproduce the [saved record](data/wilson_finite_jets.json). The 224-bit intervals check the complex disk, derivative order, image loss and power correction constants. Independent finite controls include 540 exact collar identities from (7) of the sparse note, 1,008 tests of the moment comparison, 540 cumulant compositions and six singularity checks. The [derivative algebra](UnifiedTheory/Audit/WilsonFiniteJets.lean) and [sparse clock algebra](UnifiedTheory/Audit/WilsonSparsePurity.lean) contain 22 and 21 Lean results respectively. [First audit](scripts/CheckWilsonFiniteJets.lean) · [Second audit](scripts/CheckWilsonSparsePurity.lean). They check the indicated finite deductions. The operator and complex analysis, the real Wilson derivative bounds and the continuum hypotheses are outside these checks.
