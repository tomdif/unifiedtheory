# How much of a local Wilson reading can have low energy?

[Progress](WILSON_MASS_GAP_PROGRESS.md) · [Momentum bound](WILSON_MOMENTUM_UPPER.md) · [Reflection signs](WILSON_ODD_UPPER.md) · [Scaling limit](WILSON_BAND_RIGIDITY.md) · [Difference test](WILSON_SIGNAL_THRESHOLD.md) · [Finite checks](scripts/wilson_band_upper.py) · [Record](data/wilson_band_upper.json) · [Lean](UnifiedTheory/Audit/WilsonBandUpper.lean)

This argument uses the momentum bound **again with a spatial coordinate as time**. It gives explicit constants relative to the ordinary second moment, for every fixed physical support size. It uses only §§1–4 of the momentum note. In particular it gives a separate route to its §5 density conclusion without the additional small-box interpolation input.

## 1. Upper bounds

Use the ordinary four-dimensional isotropic $SU(2)$ Wilson cube, with the one-reference and diagonal transfer assumptions and ordered limits of [the momentum estimate](WILSON_MOMENTUM_UPPER.md). Coordinates below are physical. Put a real uniformly bounded reading $F$ in a spatial cube of **side** $a>0$. Either it reads spatial links on the cut at time zero, or its time support lies in $[0,a]$. Allow different readings at every mesh and volume. In the latter case use the time reflection at zero for its pairing. Write $U$ for a limiting ordinary second moment $\mathbb E|F|^2$ and $\nu_F$ for any corresponding limiting local spectral measure on finite energies and momenta. One may use an upper limit for $U$. Center the reading first to replace $U$ by variance, since subtracting a constant changes only the zero-energy, zero-momentum part.

For every $v>0$,
$$
 \boxed{\displaystyle
 \nu_F\{0<E\le v\}\ \le\ U\min\!\left\{1,\
 \begin{cases}
 \frac{26}{5}(1+av/3)(av)^2 & \text{one cut},\\
 64(1+av)(av)^2 & \text{a slab}.
 \end{cases}\right\}.}                                            \tag{1}
$$
The estimate also holds for the ordered upper limit on a closed band $[u,v]$ with $u>0$, using $U$ along the extraction in question. This version only needs the bound on the cutoff readings and the stated transfer inputs. Near zero the order matters. Weight whose energies collapse to zero in the limit is outside (1). All the estimates are absolute in the cutoff limits. Division by $U$ requires $U>0$.

For example, at $av=1/100$ the limiting positive low-energy weight is at most $0.0522\%$ of the ordinary variance on a cut and $0.6464\%$ in a slab. This excludes a fixed fraction persisting as $av\to0$, even if the readings vary with $v$ after taking the two limits. It does not exclude a small weight at every positive scale.

The more precise bound is on the spatial projection. Use the following parameters, with $\tau=ta$, $W_b(y)=(1-e^{-y})(1-b e^{-y})$.

| Reading | $t$ | $b$ | $k$ | $d$ | $M$ |
|---|---:|---:|---:|---:|---:|
| One cut | $1/3$ | $1/3$ | $1/6$ | $1/3$ | $1$ |
| Slab | $1$ | $3/5$ | $1$ | $3/2$ | $2$ |

Here $b$ is a filter coefficient, independent of the plaquette coupling. Set
$$
 C=\frac{8(1+d)^3+24k(4t/e)^4
               (d^{-1}+d^{-2}+(3d^3)^{-1})}{(2\pi)^3}.
$$
For every Borel set $A\subset\mathbb R^3$,
$$
 \boxed{\displaystyle
 \int_{\mathbf p\in A,\ E>0} W_b(\tau E)\,d\nu_F
                \le M C U a^3 |A|.}                              \tag{2}
$$
This controls all positive energies at once, without an upper energy cutoff. In particular no positive-energy portion of a fixed local reading can be supported on a momentum set of zero volume.

## 2. A filter with two transfer readings

In the slab case split $F$ into its two parities under reflection in $t_{\rm phys}=a/2$. Denote one piece by $A_0$, its parity by $\sigma=\pm1$ and its ordinary second moment by $U_0$. Extract both parity moments together along a subsequence if necessary. For the cut take $A_0=F$, $\sigma=1$. Use $\ell=a$ in the slab and $\ell=0$ on the cut. Round lengths consistently on the lattice, using a side divisible by six ticks and enlarging it by a vanishing amount if necessary. For the individual piece put
$$
 c(s,\mathbf x)=\mathbb E[(\theta A_0)\tau_{(s,\mathbf x)}A_0],
 \qquad R(s,\mathbf x)=\mathbb E[A_0\tau_{(s,\mathbf x)}A_0].
$$
The symbol $\tau_{(s,\mathbf x)}$ denotes translation. We have $c(s,\mathbf x)=\sigma R(\ell+s,\mathbf x)$ and $R$ is even in its first argument, by reflection in the center of the support. Take
$$
 K(\mathbf x)=c(0,\mathbf x)-(1+b)c(\tau,\mathbf x)+b c(2\tau,\mathbf x).
$$
In the original time direction this is the spatial Fourier transform of $W_b(\tau E)d\nu_{A_0}$ projected to momentum. Use a full intermediate basis at zero separation, including zero transfer eigenvalues with energy $+\infty$, as in [the cut argument](WILSON_SIGNAL_THRESHOLD.md#41-an-explicit-result-for-a-single-cut). For an insertion on a slab this follows by expanding its two reflected row operators against each other with the identity in the middle. The total mass is $c(0,0)\le U_0$.

The negative part of this weighted measure tends to zero in total variation. Indeed $0\le W_b\le1$ for $E\ge0$. On $E<-\epsilon$ compare each exponential to its value at the available clock $P/2$, where the positive integral is at most $U_0$ by ordinary Cauchy–Schwarz. On $[-\epsilon,0]$ use continuity, then send $\epsilon$ to zero. Thus $\limsup |K|\le U_0$ uniformly over spatial translations, using the limiting second moment here and below.

Now take a fixed spatial displacement with $r=\|\mathbf x\|_\infty>a$ and read the largest component as the transfer direction, orienting it positively. Across the free gap $r-a$ the unreflected product in $R$ is a cross correlation. Use the spatially reflected first mark and the original second mark in the reflected transfer pairing, with both marks in rows of width $a$ placed against the gap. Equivalently, reflect the first mark in the row's facing boundary to prepare its vector. Transverse translations multiply the cross measure by phases. If $E_x$ is the new energy difference and $\omega$ the momentum in the original time coordinate, the three terms have the same cross measure, multiplied by $e^{-(r-a)E_x}$, transverse phases, and, after averaging the two signs of time translation, the factor
$$
 \sigma\big[\cos(\ell\omega)-(1+b)\cos((\ell+\tau)\omega)
                                  +b\cos((\ell+2\tau)\omega)\big].
$$
With $z=\tau\omega$ and $u=\cos z$ the bracket is respectively
$$
       \tfrac23(1-u)^2,\qquad
       (1-u)^2(12u+8)/5.
$$
In absolute value these are at most $k z^4$. The zeroth and second powers cancel. Evenness is important here.

At zero spatial gap the cross measure is a sum of products of two row matrix entries with the common outer thermal weight. Its total variation on each set is at most the geometric mean of the two positive self measures there, by Cauchy–Schwarz. Both have total mass at most $U_0$. Apply the [momentum bound, §§1–4](WILSON_MOMENTUM_UPPER.md) to each of these marks with the axes interchanged. At fixed $r>a$ the positive high-energy tail vanishes as its cutoff tends to infinity by the free heat factor, and the negative tail vanishes by comparison at half period. Bounded energies have tight transverse momenta, and every limit is carried by $E_x\ge|\omega|$. These arguments also work along any tick sequence approaching the specified displacement. Thus
$$
 \limsup |K(\mathbf x)|\le U_0 k\tau^4
          \sup_{\lambda\ge0}\lambda^4 e^{-(r-a)\lambda}
          = U_0 k\left(\frac{4\tau}{e(r-a)}\right)^4.              \tag{3}
$$
The bound uses the spatial transfer only for **separated** marks. In particular it needs no regularity of $K$ at the origin.

## 3. Fourier inversion and the energy band

Here is one way to handle escape of momentum at zero gap. For a nonnegative smooth compactly supported test $\psi$ of momentum write $\widehat\psi(\mathbf x)=\int e^{-i\mathbf p\cdot\mathbf x}\psi(\mathbf p)\,d^3p$. Periodize $\psi$ with period $2\pi D$ on each axis for a mesh with $D$ ticks per unit. For sufficiently large $D$ its Fourier series pairs with the actual weighted measure as
$$
 \frac1{(2\pi)^3 D^3}\sum_{\mathbf j\in\mathbb Z^3}
       \widehat\psi(\mathbf j/D) K(\mathbf j/D).
$$
Use the periodic extension of $K$. The unweighted expectation bound gives $|K|\le(2+2b)U_0$ before taking limits. Rapid decay of $\widehat\psi$ gives a uniform integrable majorant for the piecewise constant sums. Take the upper limit along the mesh and volume extraction. For ordered limits one can first take the upper limit in the mesh for each point of the piecewise constant functions, then in volume. The bounds above hold for these upper limits as well. On $r\le(1+d)a$ use $U_0$ and elsewhere (3). Since $|\widehat\psi|\le\int\psi$, integration with cube volume $8r^3$ gives at most $C U_0 a^3\int\psi$. The outer radial integral uses
$$
 \int_d^\infty\frac{(1+y)^2}{y^4}\,dy=d^{-1}+d^{-2}+(3d^3)^{-1}.
$$
The negative part tends to zero, so one may restrict first to compact positive energy intervals by continuous tests and then exhaust all finite positive energies. This proves the projection estimate for one piece. For the slab, apply $|v_++v_-|^2\le2(|v_+|^2+|v_-|^2)$ to the two amplitudes at each spectral entry. The two ordinary second moments sum to $U$ by reflection symmetry. This proves (2) with the displayed $M$.

For $0<E\le v$ the original momentum bound gives $\|\mathbf p\|_\infty\le E$. Also $W_b(\tau E)\ge(1-b)\tau E/(1+\tau v)$ by $e^y\ge1+y$. Therefore
$$
 \nu_F\{0<E\le v,\mathbf p\in A\}
 \le \frac{MC U a^2(1+tav)}{(1-b)t}
      \int_{A\cap[-v,v]^3}\frac{d^3p}{\|\mathbf p\|_\infty}.
$$
At the origin first use (2) to exclude positive-energy weight. The full cube integral equals $12v^2$. The coefficients $12MC/((1-b)t)$ are below $26/5$ and $64$ respectively, even using only $e>2.718$ and $\pi>3.14$. This proves (1). For a closed positive band the momentum upper bound prevents escape to infinity, so upper limits of band masses are bounded by the corresponding limiting closed-band masses. No equality of masses at a spectral endpoint is assumed.

## 4. Which signals does this rule out?

For a fixed reading size, a band $[u/q,v/q]$ with $0<u<v$ can carry at most $O(Ua^2v^2/q^2)$ as $q$ tends to infinity. More generally (1) applies with $a=a(q)$ when the two limits are taken at each fixed $q$. It forces this fraction to zero for $a(q)=o(q)$. A reading of side proportional to $q$ can still carry a fixed fraction in that moving band. This is exactly where the scale-dependent [three-cut test](WILSON_REFLECTED_INCREMENT.md#1-statement) needs a separate upper bound.

There are two useful integrated forms. Write $A=26/5$ or $64$ according to the row of the table and $N(v)=\nu_F(0<E\le v)$. For $s>0$,
$$
 \int_{E>0}e^{-sE}\,d\nu_F
    =s\int_0^\infty e^{-sv} N(v)\,dv
    \le AU\left[2(a/s)^2+6t(a/s)^3\right].
$$
This is the decaying part after removing any static atom. Also for $0<\alpha<2$,
$$
 \int_{E>0}E^{-\alpha}\,d\nu_F
 \le U a^\alpha\left[1+
       \alpha A\left(\frac1{2-\alpha}+\frac{t}{3-\alpha}\right)\right].
$$
Integrate $\alpha N(v)v^{-1-\alpha}$ and split at $1/a$. Thus divergent inverse moments of order below two are excluded for these readings.

The power two is a real obstruction. Take $a=U=1$ and the [gapless control](WILSON_MOMENTUM_UPPER.md#6-returning-to-the-reflected-score) on $0<|\mathbf p|_2\le1$ with $E=|\mathbf p|_2$ and density $1/(2\pi|\mathbf p|_2)$ in momentum. It has $N(v)=v^2$ through one. It obeys even (2) in both rows, since $W_b(tE)\le tE$ gives a weighted density at most $t/(2\pi)<MC$. It has a divergent inverse second moment. This checks the strength of the inequalities alone. It makes no identification of that example with the Wilson measure. To prove an energy gap one would need zero weight on a common open interval above zero for a generating family, or an implication such as the [strict rate test](WILSON_SIGNAL_THRESHOLD.md#2-what-improvement-would-rule-out-the-remaining-signals).

The numerical and Lean checks cover the finite filters, polynomial identities and rational bounds. The transfer and analytic limit arguments above remain research proofs for review.
