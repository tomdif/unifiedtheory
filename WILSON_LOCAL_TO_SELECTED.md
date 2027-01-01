# From bounded local spectral tests to the full selected mass gap

26 December 2026 (New York) · Proof for review, with explicit assumptions · [Selected spectrum](WILSON_SELECTED_HOLE.md) · [Four-cube measurements](WILSON_THERMAL_HOLE.md) · [M20](../yang_mills_mass_gap/circle/plaquette_gap_20261211/physical/transfer/products.md) · [M31 and the generic placement argument](../yang_mills_mass_gap/circle/plaquette_gap_20261211/physical/transfer/decay.md#4-removing-the-large-bounds-of-the-primary-approximations)

## 1. Statement

On the actual Wilson four-cubes of the reconstruction assume the continuum, copy and generic point inputs of the first two links and the selected history, primary and slow calendar hypotheses and estimates of M20, with the reflection, translation and read-cone properties in the fourth link. We use M20 here as an analytical input. In particular the coefficients and the two subsequences must be those of the same family. Put $m>0$. Suppose that for every family of positive-time bounded local readings $F$ of fixed bounded physical support, with $|F|\le1$, at delay zero its positive reflected measure satisfies
$$
      \limsup_{P\to\infty}\limsup_{D\to\infty}
                \nu_F([a,b]\times\mathbb R^3)=0
                     \qquad(0<a<b<m).                              \tag{1}
$$
Use the ordered mesh and period subsequences. The energy in this measure is the **signed difference** of energies of the original periodic Wilson transfer. The initial and final absolute energies may both be large. Multiplying (1) by any finite reading-dependent constant is harmless.

Then the **selected Wightman theory** has mass gap at least $m$ above its vacuum. No rate loss occurs in this passage. There is no need for a proof of decay of the unselected connected two-point functions to zero or uniqueness of their stationary sector. The M27 infrared hypothesis of the fourth link is not assumed.

## 2. A difference test that tolerates stationary weight

Use any two bounded families $F,G$ of fixed physical supports, common slab thickness with free padding, and finite fixed sup bounds. For integer $n\ge0$ write
$$
     C_{FG}(n)=\langle(\Theta F)\tau_n G\rangle
             =\int x^n\,d\mu_{FG}(x),\qquad x=e^{-\Delta E}.
$$
As in (6) of the second link these are positive matrix measures indexed by the readings. Their diagonals at $n=0$ are bounded by the squared sup norms. The same bound holds at every fixed $n$ for all sufficiently large periods, simply by the probability law. Take any ordered limit of the finitely many scalar pairings needed below, passing to a further extraction so the measures converge weakly and all moments pass to the limit. Tightness at large $x$ follows from the first moment, uniform integrability for each moment from the next one, and all diagonal moments in the limit are bounded by the same constant. Hence the limiting measures are supported on $[0,1]$, and by (1) on $[0,e^{-m}]\cup\{1\}$. Positivity and Cauchy–Schwarz transfer the support to the off-diagonal entries. An atom at zero is allowed.

Now $x^n(1-x)$ on this support lies between zero and $e^{-mn}$. Thus for every fixed $n\ge1$,
$$
 \limsup_{\rm ordered}|C_{FG}(n)-C_{FG}(n+1)|
    \le e^{-mn}\sqrt{\left(\limsup_{\rm ordered} C_{FF}(0)\right)
                     \left(\limsup_{\rm ordered} C_{GG}(0)\right)}. \tag{2}
$$
The argument applies on sequences approaching any putative violation. More explicitly the inequalities on compact energy bands hold with arbitrarily small errors eventually in $P$ and then eventually in $D$. Along a violating sequence impose these inequalities for successively many bands exhausting $(0,m)$. The probability bounds on the moments at all fixed delays hold eventually as $P$ grows. No convergence of individual lattice eigenvectors and no quantitative rate in (1) are needed.

## 3. Recovering the unbounded primaries

Fix a strictly ordered positive-time primary word $A$. Let $2\sigma>0$ be smaller than every time and time spacing. For each sufficiently fine **fixed** intermediate level $h$, take two approximations $A_1,A_2$ of the locations on that level, within $O_A(1/D_h)$ of the original ones, so all spatial coordinate projections in the combined list are distinct. This is possible by avoiding a fixed finite number of integers when rounding each coordinate. The reflected earlier list and the later list translated by $n$ or $n+1$ both have all their time projections distinct as well. All placements embed in later grids.

Use the M20 approximations on grid $h$ and take the conditional averages of the products over the forward sampling given the fine configuration, separately on the two words. These give bounded fine readings $F,G$. Their (possibly extremely large) bounds depend on $h$, and their read neighborhoods shrink in physical units as $h$ grows by the cone estimate in the fourth link. Take $h$ so large that these neighborhoods preserve strict separation and stay in positive time. On all the tested pairings the two cones are disjoint. Thus the two conditional averages multiply to the joint conditional average. Translation by an integer physical unit and reflection through the site plane are aligned on grid $h$. Use the reflected conjugates of the chosen approximations on the reflected half, as justified in the fourth link.

By M20 the errors on each pairing tend to zero as $h\to\infty$, in ordered upper limit at each fixed $n$. This includes the **uncentered** diagonals at zero, whose original separated copies are bounded by §2 of the second link. In particular the two factors under the square root in (2) are bounded by a common $K_A$ independent of $h$ and of the eventual delay $n$. This is the uncentered version of the M31 argument. Use only the diagonal **bounds** here, without asserting generic convergence on a reflected diagonal.

For the cross pairings the two original lists are generic by construction. At each fixed $h$ their true primary values have the specified ordered limits, first by Meshes.onK and then VolumePoints on the no-tie lists. Apply (2), transfer its left side up to the M20 errors, then let $h$ grow. Smoothness at separated configurations proves
$$
              0\le C_A(n)-C_A(n+1)\le K_A e^{-mn}.
$$
The approximations used for the two delays are identical before translation. All uses of bounded-family compactness preceded the limit in $h$. Now apply (3) of the first link, proving §1.

## 4. Explicit sufficient inputs on the four-cubes

In addition to the inputs in §1 take the hypotheses of the indicated transfer arguments. The following are alternatives, all requiring new Wilson estimates. Use $SU(2)$ as in those arguments and only the original periodic measurements with temporal length $P$. Write $\mathcal V$ for the simultaneous spatial translation, electric center and full cubic invariant space, $Z_{\mathcal V}$ for its trace, $Y_P$ for the log of the full Perron-normalized trace and $N_{\mathcal V}(G)$ for the number of invariant levels through energy $G$ above the Perron energy, including multiplicity.

* The [projected pressure density](WILSON_PROJECTED_PRESSURE_DENSITY.md#1-thresholds) at fixed even integer physical clocks $u$ is
$$
 b_{\mathcal V}(u)=\limsup_{P}\limsup_D P^{-3}
             \log\frac{Z_{\mathcal V}(u)^2}{Z_{\mathcal V}(2u)} .
$$
If along any sequence $u\to\infty$ this is $\le\exp(-mu+o(u))$, the conclusion holds with that $m$. The bounded positive-energy exclusion on compact momentum windows follows from (5) there. Use the first-cone tightness in that proof to obtain (1).
* At clocks $u\sim\alpha\log P$ with the prescribed rounding, the bound $P^{3-\delta+o(1)}$ on the **log ratio**, $0<\delta\le3$, gives $m=\min(\delta,1)/\alpha$ by the same result. Under the additional [planar estimates](WILSON_CUBE_THERMAL_COST.md) with $a=0$ this is $\min(\delta,2)/\alpha$. The full unprojected log ratio at these clocks gives $\delta/\alpha$.
* Under the [thermal diagonal hypothesis (5)](WILSON_THERMAL_DIAGONAL_VECTOR.md#2-a-long-period-and-a-short-buffer) **at $T=P$**, a bound $N_{\mathcal V}(G)=o(P^3)$ in the ordered upper limit gives $m=G/2$. More generally $o(P^{3(n-1)})$ gives $G/n$ for any fixed even $n\ge2$. The volume count in that argument would be violated by a positive band weight strictly below this value. For a failure of (1) along extracted meshes use the bounds with slack on those same meshes. The open-row estimates are uniform in the bounded readings.

When using the logarithmic clocks, keep the original coupling and spatial mesh even in the traces at other lengths. Nothing here allows changing the measurement boxes to $P^5\times P^3$ and importing their correlations back to $P^4$. The automatic long-clock estimate in that geometry does not prove the four-cube hypothesis. Nor does a finite fixed-bare-coupling lattice gap imply any of these infrared bounds along the refining history.

