# Two ordinary Wilson integrals at consecutive physical sizes

[Vacuum criterion](WILSON_SCALE_ENDPOINT.md) · [Strict growth improvement](WILSON_SCALE_MARGIN.md) · [Earlier finite test A216](../yang_mills_mass_gap/circle/plaquette_gap_20261211/physical/gap/three.md)

**Sufficient test.** This applies to the same isotropic four-dimensional $SU(2)$ Wilson extraction as [D216–21](../yang_mills_mass_gap/circle/plaquette_gap_20261211/physical/thermo/plateau.md), including its reference-pressure, rectangular-limit and local-field assumptions. Only ordinary periodic integrals are used in the proposed additional estimate. The estimate itself is open. [The stronger clock tests](WILSON_DYADIC_TRANSPORT.md) allow a strict threshold $0.45434\ldots$ in place of $3/8$ below, or a logarithmic allowance after changing the time lengths. The [averaged test](WILSON_PRESSURE_WINDOWS.md) increases that allowance to a strict $15/16$ in the stated normalization.

Fix a physical $L_0$ sufficiently above the reference. Let $L_j=2^j L_0$ and $m_j=(j+1)^2$ for $j\ge1$. At resolution $D$ ticks per physical unit choose an even $n_0$ approaching $DL_0$ to within two ticks and use **exact** doublings $n_j=2^j n_0$. At the actual coefficient $b$ of the reference define
$$
 Z_j^{\rm raw}=Z_b(m_j n_j,n_j,n_j,n_j),\qquad
 \Delta_j^{\rm raw}=\frac{\log Z_j^{\rm raw}}{m_j}
                -\frac{\log Z_{j+1}^{\rm raw}}{16m_{j+1}} .        \tag{1}
$$
Use one $b$ for every integral within this comparison. The pressure per site is nonincreasing in every period by positive transfer power sums, so $\Delta_j^{\rm raw}\ge0$. Adding any common log weight per site has zero effect on (1). The clocks may exceed the size of the original reference.

Write $\Delta_j$ for the limit on a common rectangular extraction, taking the mesh and physical reference limits first for each fixed $j$. Upper bounds on the corresponding ordered upper limits also suffice. Then
$$
 \boxed{\qquad \limsup_{j\to\infty} j\,\Delta_j\le 3/8
      \quad\Longrightarrow\quad E_H((0,\mu))=0\quad
                       \text{for some }\mu>0.\qquad}             \tag{2}
$$
Here $H$ is the reconstructed Hamiltonian, and the conclusion uses the field assumptions just specified. The number $3/8$ is a threshold for a log partition difference. It is **not a mass**. This test needs a sequence at unbounded physical sizes. A finite list of values cannot certify (2). The [one-scale test](WILSON_FINITE_ENTROPY.md) has a different hypothesis at a single size for each mesh.

## 1. Recovering a bound on the vacuum term

Let $Z(T,X)$ be the positive rectangular partition **after** bulk subtraction in the common limiting family. Put
$$
 B_j=m_j^{-1}\log Z(m_j L_j,L_j,L_j,L_j),\qquad
       c_j=L_j h(L_j,L_j,L_j).
$$
Then $0\le c_j\le B_j$ by retaining the largest exponent, and $\Delta_j=B_j-B_{j+1}/16$ because the two bulk terms cancel before taking any limit. By the clock power-sum bound and the one-reference [four-side secant estimate D58](../yang_mills_mass_gap/circle/plaquette_gap_20261211/physical/thermo/tiles.md),
$$
 B_j\le \log Z(L_j,L_j,L_j,L_j)\le C L_j^3 .
$$
The stronger [companion A77 comparison](../yang_mills_mass_gap/circle/plaquette_gap_20261211/physical/gap/exterior.md#5-restoring-finite-periods) improves the final bound to $O(L_j^2)$ in the rectangular limits. Even this gives only $0\le\Delta_j\le B_j=O(4^j)$ at the doubling index. For the following identity any fixed power below four suffices. It excludes an undetected common residual bulk term. Telescoping now gives
$$
      B_j=\sum_{r\ge0}16^{-r}\Delta_{j+r},\qquad
      \limsup jB_j\le(16/15)\limsup j\Delta_j.                    \tag{3}
$$
The tail vanishes by $8/16<1$. Thus under the data in (2) we have $c_j\le B_j\le C/j$. In the full interval $L_j\le L\le2L_j$, normalized monotonicity gives $L h(L,L,L)\le16 c_j$.

## 2. The cost between successive cubes

A better integrated bound uses separate convexity of $h$ in its three spatial arguments, inherited from the clock-normalized log partitions. In this paragraph put $a=L_j$. For $r=0,1,2,3$ let $h_r$ be $h$ with $r$ lengths $2a$ and the rest $a$. At $L=(1-t)a+t(2a)$, successively taking the chord in each spatial argument gives
$$
 h(L,L,L)\le\sum_{r=0}^3 {3\choose r}t^r(1-t)^{3-r} h_r.
$$
Each of the four coefficient functions has integral $1/4$ on $[0,1]$. By normalized monotonicity $a h_1\le2c_j$, $a h_2\le4c_j$, and at the endpoints $a h_0=c_j$, $a h_3=c_{j+1}/2$. With $u=\log(L/L_0)$ and $c(u)=Lh(L,L,L)$ we obtain
$$
 \int_{j\log2}^{(j+1)\log2}c(u)\,du
        =\int_a^{2a}h(L,L,L)\,dL
        \le \tfrac74 c_j+\tfrac18 c_{j+1}
        \le 2\Delta_j+\tfrac14(B_{j+1}-B_j).                    \tag{4}
$$
The last step follows by substitution, since $2(B_j-B_{j+1}/16)+(B_{j+1}-B_j)/4=7 B_j/4+B_{j+1}/8$.

Consequently $A(u)=\int_0^u c$ has $\limsup A(u)/\log u\le3/4$ by telescoping (4) and summing the harmonic series. We already have $c(u)=O(1/u)$. For the absolute $\lambda<4/3$ in [the strict growth theorem](WILSON_SCALE_MARGIN.md), $J=\exp(\lambda A)$ is $O(u^p)$ for some $p<1$ and $J'=\lambda cJ\to0$. The criterion there proves (2).

If $j\Delta_j\le3/8$ **eventually**, the direct [bounded-increment proof](WILSON_SCALE_ENDPOINT.md) suffices without the strict margin. In that case $A(u)\le(3/4)\log u+O(1)$, so $G=e^{4A/3}=O(u)$ and $G'=O(1)$. In either case the companion four-length conclusion first gives separation above finitely many levels, followed by the field implication of D216–21.

## 3. Scope of the choice of clocks

Any nondecreasing sequence of positive integer $m_j$ gives the same sufficient implication. The choice $(j+1)^2$ avoids charging a fixed finite multiplicity against the threshold. In fact if the rectangular separation [K1346](../yang_mills_mass_gap/circle/plaquette_gap_20261211/physical/swarm/sign/thermal_four.md) holds with $k$ levels, then $\log Z(m_j L_j,L_j,L_j,L_j)=\log k+o(1)$. Each low exponent has $m_j L_j|\eta|\le m_j e^{-\mu L_j}\to0$, and the remaining trace is bounded by its value at clock $L_j$ times $e^{-(m_j-1)\mu L_j}$. The equal-side traces stay bounded in that theorem. Thus $j\Delta_j\to0$ in this case. This check is a consequence of separation and supplies no independent upper bound for the Wilson action.

## 4. A gapless control with exactly the same rectangular symmetry

This example tests whether positivity, symmetry and a uniform equal-side trace could already imply the needed estimate. It uses a different action from Wilson. The failure occurs even though every clock admits a discrete positive transfer spectrum with integer multiplicities.

For positive lengths define the half-integer heat sum
$$
 K_a(s)=\sum_{n\in\mathbb Z} e^{-4\pi^2s(n+1/2)^2/a^2}
       =\frac{a}{\sqrt{4\pi s}}\sum_{k\in\mathbb Z}(-1)^k
                              e^{-a^2 k^2/(4s)}
$$
by Gaussian Poisson summation. This lies strictly between zero and $a/\sqrt{4\pi s}$ by the original positive series and the alternating series in the second form. With four periods $\ell$ use
$$
 \log Z(\ell)=-\frac12\int_0^\infty
       \left[\prod_{\nu=1}^4 K_{\ell_\nu}(s)
                      -\frac{\prod_\nu\ell_\nu}{(4\pi s)^2}\right]\frac{ds}{s}.
$$
At zero the Poisson form gives exponential suppression after subtraction. At infinity the bulk term is integrable and the original heat sums decay exponentially. The expression is symmetric and unchanged by common rescaling, by changing $s$ by the square of the scale factor.

With time $T$ and spatial lengths $X=(x,y,z)$ put $V=xyz$ and
$$
 h(X)=-\frac12\int_0^\infty
      \left[K_x(s)K_y(s)K_z(s)-\frac{V}{(4\pi s)^{3/2}}\right]
                       \frac{ds}{s\sqrt{4\pi s}}>0 .
$$
Expand the Poisson form of the time sum alone. Its zero winding gives $Th(X)$. With $\omega_p=2\pi\sqrt{\sum_{\nu=1}^3 (p_\nu+1/2)^2/X_\nu^2}$ use
$$
 \int_0^\infty s^{-3/2} e^{-(Tr)^2/(4s)-s\omega_p^2}ds
      =\frac{2\sqrt\pi}{Tr}e^{-Tr\omega_p}\qquad(r\ge1).
$$
The integrated series is absolutely summable over $r,p$ since $\min_p\omega_p>0$ and the frequencies grow linearly at infinity. Pairing opposite windings and summing the alternating logarithm gives
$$
        Z(T,X)=e^{Th(X)}\prod_{p\in\mathbb Z^3}(1+e^{-T\omega_p}).
$$
Expansion over finite subsets gives the required trace, and the same derivation works in every orientation. The first energy above the vacuum on a cube is $\pi\sqrt3/L$. Thus the equal-side trace is constant while the gap goes to zero. By scaling, $c_j=h(1,1,1)>0$, and for the clocks of §1 the product correction to $B_j$ goes to zero. Consequently $\Delta_j\to (15/16)h(1,1,1)>0$ and (2) fails, as it must.

For a numerical consistency check, the [replay](scripts/wilson_dyadic_test.py) evaluates $h$ by the substitution $t=1/(4s)$, using the rapidly convergent heat sum at either endpoint. It then sums the log product on a finite frequency grid. It finds $h(1,1,1)\simeq0.19571016$ and a limiting difference near $0.18347828$. The four readings of $(0.8,1,1.25,1.5)$ agree to the displayed digits in the [record](data/wilson_dyadic_test.json). These numerical checks are illustrative. The failure of (2) follows analytically from strict positivity of $h$.

## 5. Reproduction

The [Lean audit](UnifiedTheory/Audit/WilsonDyadicTest.lean) verifies the bulk cancellation, finite weighted telescoping, chord arithmetic and cumulative bound. Run `lake build UnifiedTheory.Audit.WilsonDyadicTest` and `lake env lean scripts/CheckWilsonDyadicTest.lean`. The [Python replay](scripts/wilson_dyadic_test.py) checks 4,464 finite sums with exact rationals, integrates the four chord coefficients symbolically, and tests examples with one or several low levels as well as the gapless control. Run `python3 -B scripts/wilson_dyadic_test.py` for the full record. These checks provide no proof of the Wilson large-size bound.
