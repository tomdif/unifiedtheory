# What one reading determines about all its masses

29 December 2026 · Proof for review · [Joint shell density](WILSON_ANALYTIC_SHELL_DENSITY.md) · [Overview](WILSON_READING_SHELL_DENSITY.md)

## 1. Full orbits for the support of one reading

Fix a single measure $\nu$ as in the first link. Work on its positive-energy part, with finite damping $\mu=e^{-lE}\nu$ as there. Define
$$
        \lambda=m_*\mu,\qquad
        \mathcal M_\nu=\operatorname{supp}\lambda\subset[0,\infty).
$$
Damping can change $\lambda$ but does not change its null sets. With the convention that support on $E>0$ uses the relative topology,
$$
 \boxed{\displaystyle
     \operatorname{supp}\nu|_{E>0}
       =\{(E_m(p),p): m\in\mathcal M_\nu,\ E_m(p)>0\}.}             \tag{1}
$$
Moreover $\nu$ there is **equivalent in measure class** to $d\lambda(m)\,d^3p$ under this parametrization. Indeed [the analytic density](WILSON_ANALYTIC_SHELL_DENSITY.md#1-statement-at-fixed-invariant-mass) on almost every mass either vanishes identically or is strictly positive for Lebesgue-almost every momentum. The first alternative is exactly discarded by the marginal $\lambda$, since $d\lambda/d\tau=\int f_m(p)d^3p$. The map of parameters is a homeomorphism onto the closed forward cone at positive energy. This proves the assertions, including at accumulation masses.

In particular, restriction to **any fixed Lebesgue-positive momentum set**, even of empty interior, leaves a mass marginal equivalent to $\lambda$ if one uses $\mu$ for finiteness. One can also use measurable sets varying with $m$ as long as their momentum sections have positive volume at almost every mass of interest. This last conclusion uses the density statement and does not follow from a closed-support result alone.

## 2. A continuous energy density

Write $r_m(E)=\sqrt{E^2-m^2}$ for $E\ge m$. For $E>0$ set
$$
   \rho_\nu(E)=e^{lE}\int_{[0,E)}
          E r_m(E)\int_{S^2} f_m(r_m(E)\omega)\,d\omega\,d\tau(m).  \tag{2}
$$
Here $d\omega$ is ordinary area. This is the energy density of $\nu$ by $r^2 dr=E r\,dE$ at fixed $m$. There is no positive-energy atom, including at a one-particle rest energy. The zero-weight conclusion for $p=0$ at positive energy follows from absolute continuity in $p$.

The representative in (2) is locally Hölder continuous of exponent $1/2$ on $(0,\infty)$. For $0<A<B<\infty$, take $A\le E_1\le E_2\le B$. The two radii with the radicands replaced by their positive parts differ by at most $\sqrt{2B(E_2-E_1)}$. For $m<E_1$ the segment on a fixed ray between the radii has energy at least $A$, so the uniform zeroth and first derivative estimates from [the density bound (2)](WILSON_ANALYTIC_SHELL_DENSITY.md#1-statement-at-fixed-invariant-mass) apply. If $E_1\le m<E_2$, only the second contribution appears and its radius is at most the same square-root bound. Integrate against the finite $\tau$. Also
$$
                       E e^{-lE}\rho_\nu(E)\le C\,\|\tau\|
$$
directly from $r_m(E)\le E$ and $|f_m|\le C E^{-3}$. For the analytic part of the density away from each threshold, the derivatives may be taken under the integral on compact ranges uniformly separated from the relevant masses.

## 3. Which zeros would force a gap

Suppose the positive measure is nonzero and put $m_*=\min\mathcal M_\nu$. The zeros of $\rho_\nu$ in $(m_*,\infty)$ are locally finite. In fact, fix $A>m_*$ and retain only masses $m\le A$ in (2). The result is a nonnegative real analytic function on $(A,\infty)$. On each compact subinterval, the square roots, the density (2) of the first link and the other factors have uniform complex neighborhoods with uniform bounds there. This follows by the factorial derivative estimate and the strict separation from the radicand zero. The integral thus has the claimed analyticity. It cannot vanish identically since the retained marginal is nonzero and by §1 charges every energy interval above $A$. Its zeros are isolated, and every zero of the full density above $A$ must be such a zero. Varying $A$ proves local finiteness.

Consequently for $M>0$ each of the following suffices for $\nu(0<E<M)=0$.

* There are distinct zeros of the continuous density tending to $M$.
* Along some $E_j\to M$, $E_j\ne M$, the density is $o(|E_j-M|^k)$ for every fixed $k\ge0$.
* The integral over $(M-\delta,M+\delta)$ is smaller than every power of $\delta$ along a sequence $\delta\downarrow0$.

Indeed if $m_*<M$, take $m_*<A<M$. The retained analytic function has either a positive value at $M$ or a zero of finite even order. In either case it bounds the full density below by a positive constant times a finite power of $|E-M|$ near $M$. The zero measure case is immediate. The third test is phrased without pointwise densities.

A zero of finite order of one reading is insufficient. For instance a time difference with spectral multiplier $e^{-tE}-e^{-tM}$ inserts the squared modulus of that multiplier in the energy density. It can force a zero at $M$ without removing any lower open interval that the original measure charges. The [common-zero result for an entire word domain](WILSON_ONE_ENERGY_GAP.md) uses additional covariance and domain assumptions to handle a single common zero.

## 4. Scope

This gives a proof of the individual [mass orbit statement](WILSON_MASS_ORBITS.md) in the present setting of whole-lattice laws at each mesh and bounds on displaced reflected norms. It also describes densities and null sets. The earlier argument uses different limit assumptions. A selected Wightman theory, convergence to it, and a dense family with a common lower mass are separate inputs. No vanishing in §3 at a physical Wilson energy is established here.

