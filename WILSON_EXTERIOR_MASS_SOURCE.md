# The quadratic low-energy term comes entirely from invariant mass zero

30 December 2026 (New York) · Conditional analytic proof for review · [Earlier open step](WILSON_BAND_RIGIDITY.md#6-an-extra-condition-that-detects-an-actual-pole) · [Two-axis argument](WILSON_AXIAL_MELLIN.md) · [Loop tests](WILSON_LOOP_DENSITY.md) · [Progress](WILSON_MASS_GAP_PROGRESS.md)

## 1. A distinction between a scaling limit and a pole

Consider a bounded local reading $F$ on the original periodic isotropic $SU(2)$ Wilson four-cubes with support in one fixed positive-time box, permitted to change at each mesh and period. Use a common ordered limit, mesh before period. Assume the [axial transfer representations and component cones](WILSON_AXIAL_MELLIN.md#2-using-two-axes-at-a-separated-pair) including all signed choices of axis. These follow in the project under its stated one-reference pressure and diagonal transfer hypotheses. Apply the [full cone argument](WILSON_AXIAL_MELLIN.md#4-the-full-cone-and-quantitative-line-densities) to diagonal readings on each axis, or use [the earlier full cone result](WILSON_SPECTRAL_ROUNDNESS.md#1-claim). The calculation below does not assume a mass gap, continuous rotation symmetry, a unique phase, or either extra condition in §§6–7 of the earlier band argument.

Write $\nu$ for the positive forward measure at finite energy. Discard the stationary atom at $(E,p)=(0,0)$ throughout. The invariant mass is $m=\sqrt{E^2-|p|^2}$. Put $N(v)=\nu\{0<E\le v\}$. For **one fixed limiting measure** we obtain
$$
 \boxed{\begin{aligned}
    \lim_{v\downarrow0}v^{-2}\nu\{0<E\le v,\ m>0\}&=0,\\
    \rho_F(E)&=\frac{\mathcal A_F}{4\pi^2}E+o(E),\\
    N(v)&=\frac{\mathcal A_F}{8\pi^2}v^2+o(v^2),\\
    \lim_{t\to\infty} t^2\int_{E>0}e^{-tE}d\nu
         &=\frac{\mathcal A_F}{4\pi^2}.
 \end{aligned}}                                                     \tag{1}
$$
Here $\mathcal A_F\ge0$ depends only on the **original mass-zero restriction**. If it is strictly positive, the original measure charges $E=|p|>0$ and has a nonzero monopole there. The massless scalar scaling coefficient $C$ in [band rigidity (1)](WILSON_BAND_RIGIDITY.md#1-statement-and-common-extraction) is exactly $\mathcal A_F$. In particular a continuous accumulation of strictly positive masses cannot supply a positive quadratic coefficient. This resolves the extra pole-detection step in that argument under the above directional inputs.

Zero coefficient does not exclude a massless contribution whose coupling vanishes at zero momentum. It also allows positive masses arbitrarily close to zero. No claim that $\mathcal A_F$ vanishes for the Wilson law is made here. A massless term in a general limiting lattice measurement need not survive projection or phase selection.

The [angular calculation](WILSON_MASSLESS_MULTIPOLES.md) recovers even those massless terms whose leading coefficient is zero. It also gives an exact threshold test using real angular averages of the original local correlation.

## 2. Separating the invariant masses before solving the exterior equation

Use the eight signed coordinate unit vectors $n$ in $\mathbb R^4$. Let $X=(t,x)$ with $x\in\mathbb R^3$ denote the relative displacement of the original pair in $\mathbb E[(\Theta F)\tau_X F]$. In $X\cdot n>b$ it has the representation
$$
      G(X)=\int e^{-(X\cdot n-b)H+i k\cdot X}\,d\lambda_n(H,k),
          \qquad k\cdot n=0,\qquad H\ge |k| .                       \tag{2}
$$
Here $b>0$ is a fixed clearance larger than needed in all the readings. With $|F|\le L$ one can use $\|\lambda_n\|_{\rm TV}\le L^2$ by transferring between the two appropriate cuts. On $n=+e_0$, $\lambda_n=e^{-bE}\nu$ before removal of the stationary term. In a spatial direction the measure can be complex. Its variation is dominated by the two corresponding diagonal measures as in [the overlap construction](WILSON_SPECTRAL_ROUNDNESS.md#2-four-readings-of-the-same-pair). On the negative time side one can reverse the order of the pair and use the reflected conjugate mark shifted into positive time with clearance $b$. In particular this measure too is positive.

All eight origin weights agree. In an overlap of two different nonopposite half-spaces send both normal coordinates to infinity. The integrals converge to their respective origin weights by the cone and dominated convergence. The overlap graph is connected. Subtract that common constant from $G$ and the corresponding atoms from (2).

**Localizing on an overlap.** Fix a point of a real open overlap. Both integrals remain equal after applying $\Delta_X^j$ for any $j\ge0$. Their integrands pick up $(H^2-|k|^2)^j=m^{2j}$. A strict positive gap inside either half-space permits differentiation and gives an exponential moment in $m$. The difference of the weighted measures pushed to $m$ therefore has an even extension to the whole line with an analytic Fourier transform near the real axis and all moments zero. Uniqueness implies that the two integrals agree after restriction to **every Borel mass set**. The use of the Euclidean Laplacian avoids a sign or phase choice for a null momentum. The dispersion inequality is essential for $m$ to be real.

Disintegrate the eight measures over the finite measure
$$
                       \tau=\sum_n m_*|\lambda_n| .
$$
Each conditional measure has variation at most one, is supported on $H^2-|k|^2=m^2$ and has no origin atom for almost every $m$. Equality of the conditional transforms on a countable dense subset of each overlap gives equality everywhere there by continuity. Take the intersection of these full-measure sets. For each remaining $m$ we now have **one** smooth function $G_m$ on the exterior $\|X\|_\infty>b$, given by the respective conditional integrals, satisfying
$$
      (-\Delta_X+m^2)G_m=0,\qquad
      |G_m|\le1,\qquad
      G_m(X)\to0\quad (|X|\to\infty).                               \tag{3}
$$
Indeed choose a largest signed coordinate in (2). The free gap grows to infinity and the integrand is bounded by one and tends to zero outside $H=0$. This proves decay also at $m=0$ after the stationary subtraction. No rate uniform in $m$ is needed.

## 3. A short proof for the strictly positive masses

Choose $R>2b$ so the region $|X|\ge R$ is in the exterior. The barrier $R^2/|X|^2$ is harmonic in four dimensions off the origin and is a supersolution for $-\Delta_X+m^2$. Compare with the real part of any fixed unit complex multiple of $G_m$ on the annulus $R<|X|<S$. Add $\sup_{|Y|=S}|G_m(Y)|$ to the barrier, apply the maximum principle and send $S$ to infinity using (3). Varying the phase gives
$$
                   |G_m(X)|\le R^2/|X|^2\qquad(|X|\ge R).            \tag{4}
$$
For each $m>0$, the positive-time representation separately gives $|G_m(t,0)|\le e^{-(t-b)m}$. Apply dominated convergence in $m>0$ using (4) after multiplying by $t^2$. Hence
$$
        t^2\int_{m>0}e^{-tE}\,d\nu\longrightarrow0 .
$$
Taking $t=1/v$ and using positivity with $e^{-E/v}\ge e^{-1}$ on the band proves the first line of (1). This part requires neither a formula for the kernel at fixed mass nor absolute continuity of the energy measure. The bound (4) allows domination even when the positive masses accumulate at zero arbitrarily quickly.

## 4. A source on a fixed annulus and the exact measure

Choose a smooth real radial cutoff $\chi$ equal to zero through radius $R$ and one beyond $2R$. Extend $\chi G_m$ by zero on the interior. Then
$$
    S_m=(-\Delta+m^2)(\chi G_m)
         =-(\Delta\chi)G_m-2\nabla\chi\cdot\nabla G_m
$$
is smooth and supported in the fixed annulus. Its $L^1$ norm is bounded independently of $m$. On the annulus a largest coordinate supplies a gap at least $R/2-b>0$, so first derivatives cost at most a fixed constant by $|k|\le H$ and the bound on $H e^{-(R/2-b)H}$. All higher derivatives similarly have uniform bounds of fixed order.

The decaying solution is $\chi G_m=K_m*S_m$, with
$$
     K_m(X)=\int_0^\infty(4\pi s)^{-2}
                          e^{-|X|^2/(4s)-m^2 s}\,ds .
$$
For details, integration of the heat equation in $s$ gives $(-\Delta+m^2)K_m=\delta_0$ distributionally. The kernel is bounded by $K_0(X)=1/(4\pi^2|X|^2)$, locally integrable, and the convolution decays at infinity. The difference of the two solutions is smooth, homogeneous on all of $\mathbb R^4$ and decays. The maximum principle on expanding balls gives zero.

For $E=E_m(p)=\sqrt{m^2+|p|^2}$ put
$$
 H_m(z,p)=\int e^{zY_0-i p\cdot Y_{\rm sp}} S_m(Y)\,d^4Y .
$$
This is entire in its four complex arguments with uniform bounds for every fixed compact set and each fixed derivative. Fourier transformation in the three spatial variables gives the kernel $e^{-E|t|}/(2E)$, by the decaying one-dimensional fundamental solution or the heat integral. At $m=0$ the singularity $1/|p|$ is locally integrable in three dimensions. Thus for $t>2R$,
$$
    G_m(t,x)=\int_{\mathbb R^3}
        e^{-tE+i p\cdot x}\frac{H_m(E,p)}{2E(2\pi)^3}\,d^3p .
$$
The exponential gap to the compact source justifies the integrals. On comparing spatial Fourier measures at one such $t$ with the conditional positive-time representation, and undoing its tilt, one obtains on $E>0$
$$
 \boxed{\displaystyle
             d\nu = \frac{H_m(E_m(p),p)}{2E_m(p)(2\pi)^3}
                              \,d^3p\,d\tau(m).}                  \tag{5}
$$
The conditional measure in (2) for $+e_0$ uses the extra factor $e^{-bE}$, which cancels on undoing the tilt. In particular $H_m(E_m(p),p)$ is real nonnegative everywhere by continuity, for almost every $m$. Reading at $t<-2R$ gives the same conclusion for $H_m(-E_m(p),p)$ by the negative-time positivity, with a spatial sign reversal immaterial. The conditional transforms and sources can be taken jointly measurable by their integral construction. Changes of the cutoff inside the annulus do not change (5), also directly because the exponential in $H_m$ solves the homogeneous equation on the mass shell.

## 5. Low energies and what vanishing at zero can miss

Write $\langle\cdot\rangle_\omega$ for normalized area average on $S^2$ and $r=\sqrt{E^2-m^2}$ inside $0\le m<E$. Equation (5) gives
$$
 \rho_F(E)=\frac{1}{4\pi^2}\int_{[0,E)}
          r\,\langle H_m(E,r\omega)\rangle_\omega\,d\tau(m).        \tag{6}
$$
The continuous version is understood, since $r$ vanishes at the moving endpoint and the transform is uniformly bounded on compact sets. At zero mass set
$$
        \mathcal A_F = \tau(\{0\}) H_0(0,0)
                     = \tau(\{0\})\int S_0(Y)\,d^4Y ,
$$
taken to be zero when $\tau(\{0\})=0$. In (6) the positive masses contribute at most $C_B E\,\tau((0,E])$ for $E\le1$. The zero mass contributes $E\mathcal A_F/(4\pi^2)+O_B(E^2\tau(\{0\}))$. This proves (1) by integration and by the substitution $u=tE$ in the Laplace integral, using the finite total mass for the high tail. More precisely, for $0<E\le M$,
$$
 \begin{aligned}
     &\rho_F(E)\le C_{B,M} E\,\|\tau\|,\qquad
       \|\tau\|\le 8L^2,\\
     &\left|\frac{4\pi^2\rho_F(E)}{E}-\mathcal A_F\right|
           \le C_{B,M}\left(\tau((0,E])+E\tau(\{0\})\right).       \tag{7}
 \end{aligned}
$$
Only the forward shell weight is intrinsic. The reference $\tau$ counts all eight transfer directions and its use on the right is an upper estimate.

For $m=0$, let $h(z)=\langle H_0(z,z\omega)\rangle_\omega$. This entire function is nonnegative on the whole real axis, using both time directions. If the original null shell is charged, $h$ cannot vanish identically. Its first nonzero Taylor term is then $c z^{2j}$ for some integer $j\ge0$ and $c>0$. The actual mass-zero part has band weight of order $v^{2j+2}$. In particular it can be $O(v^4)$ when the monopole vanishes. For example multiplying a massless scalar mark by a time difference multiplies its spectral weight by $|1-e^{-aE}|^2$. It retains the massless shell while removing its quadratic term.

There is a second, independent obstruction. Take a continuous measure on strictly positive masses, for instance $d\nu=e^{-E}d^3p\,dm/((2\pi)^3 2E)$ on $0<m<1$. This has no massless component and no gap. For $0<E<1$, (6) gives $\rho(E)= e^{-E}E^2/(16\pi)$ and $N(v)\sim v^3/(48\pi)$. This example also shows how positive masses can contribute at every small energy without producing the coefficient in (1).

## 6. Uniformity over all bounded observations of the same box

With the extra assumptions of [local compactness](WILSON_ALIGNED_PRIMARY.md#2-compactness-of-the-local-reflected-unit-ball-of-bounded-readings), fix **one common ordered ultralimit of laws and pairings**. The little-oh statements in (1) are uniform over the entire ball of fine readings $|F|\le1$ supported in $B$, including families varying with both cutoffs. No interchange between different ordered limits is claimed.

For each signed axis, place the two marks defining (2) at the edges of their padded half-spaces with the fixed clearance chosen large enough to leave a strictly positive margin. The mixed measure is bounded in variation by the two diagonal measures of those placements. At a spatial cut these may be different functions. Each of the finitely many diagonal families is totally bounded in the corresponding limiting reflected norm by (4) of the compactness argument. Indeed any finite separated set in the common limit would give a separated set at a single sufficiently large finite cutoff by intersecting finitely many ultrafilter sets. The cardinality bound applies after each signed permutation, reflection and fixed translation.

In that same choice of limit, for any two such diagonal vectors $A,D$ the square roots of their measures on a Borel set differ by at most $\|A-D\|_\theta$. This follows from the positive matrix of limiting measures by testing finite linear combinations, with total mass bounded by the squared reflected norm. Apply this on $\{0<m\le v\}$. For each member of a finite net the mass tends to zero by continuity of a finite measure from above. Let the net spacing go to zero. Hence $\sup_{|F|\le1}\tau_F((0,v])\to0$. This proves the uniform claims by (7) and the bound on the positive-mass term in (6). The compactness argument provides no rate of this last convergence for the finite net.

## 7. A quantitative use for the loop measurements

In (7) it is enough to bound the reflected squared norms of each of the finitely many displaced diagonal readings by $\delta$. Then $\|\tau\|\le8\delta$. As a result, for two observations $F,G$ in a common box whose **difference** has that bound in the eight readings and their two slots,
$$
  \sup_{0<E\le M}
      \frac{|\sqrt{\rho_F(E)}-\sqrt{\rho_G(E)}|}{\sqrt E}
       +|\sqrt{\mathcal A_F}-\sqrt{\mathcal A_G}|
                             \le C_{B,M}\sqrt\delta .              \tag{8}
$$
Use the density seminorm for the forward time measure and take $E\downarrow0$ for the second term. Conjugate reflected marks are included in the norm comparison. It suffices that the difference be bounded at each fixed retained level, with no common sup bound across levels.

For the [bounded measurement approximation](WILSON_LOOP_DENSITY.md#3-uniform-approximation-of-bounded-readings-at-a-specified-energy), assume alignment of the history under all the signed coordinate symmetries. Use integer clearances large enough for all the cuts to be placed on the grids. The **same** conditional prescription $f=\mathbb E[F\mid U_h|_{B_0}]$ works in each rotated test, because transforming the joint law gives the corresponding true local conditional. Apply the two-channel comparison to each of the finitely many displaced diagonal pairs. The gauge averages are again null changes there by disjoint supports and the polynomial replacement has the same uniform sup error. Therefore (8) applies with $\delta=C_B e^{-c_B D_h/b_h^{80}}$. If a bounded reading has $\mathcal A_F>0$ in this common choice, some individual walk on a fixed finite list has $\mathcal A>0$ there, by the seminorm property and finite coefficients at fixed $h$. There is no uniform bound on the required list in the absence of a lower bound on $\mathcal A_F$.

For the [primary combinations](WILSON_LOOP_DENSITY.md#4-choosing-coefficients-that-recover-the-primary-measure), choose an embedded word with distinct projections on **all** axes. Require the mixed replacement estimates also for its transformed versions, with the actual prescription pulled through each signed symmetry. This uses the estimates for the individual factors on separated placements, not a preferred coordinate ordering of their auxiliary choices. The word now has fixed positive within-word time margins in each of the rotated readings, after ordering its insertions. In each slot (7) of that argument applies, so the difference $W_{h+1}-W_h$ has $\delta\le16e^{-b_h^{19}/2}$. The two products use identical true insertions between them. This yields the sharper version of (5) there,
$$
    \sup_{0<E\le M}
       \frac{|\sqrt{\rho_{W_h}(E)}-\sqrt{\rho_A(E)}|}{\sqrt E}
                       \le C_{A,M} e^{-b_h^{19}/4}.                 \tag{9}
$$
Indeed sum (8) over adjacent levels and identify the limit on every compact interior interval by the moment argument there. Each function $\sqrt{\rho_{W_h}(E)/E}$ extends continuously to zero, so the same holds for the limit. These bounds measure approximation at arbitrarily small energies. Their right sides do not bound the size of the limiting density itself.

## 8. Verification and remaining estimates

The [model replay](scripts/wilson_loop_density.py) and [record](data/wilson_loop_density.json) check the compact source normalization at eight masses. For a radial fundamental solution the convolution source on $1<r<2$ is $-(\chi''+3\chi'/r)K_m-2\chi' K_m'$. Angular integration against $e^{mY_0}$ multiplies it by $2I_1(mr)/(mr)$ with value one at zero. Integrating over the shell must give $H_m(m,0)=1$. Here $K_m(r)=mK_1(mr)/(4\pi^2r)$ for $m>0$ with the second $K$ a modified Bessel function, as follows from the [Bessel integral](https://dlmf.nist.gov/10.32.E10).

A separate control uses $m_j=\exp(-2^j)$ with weights $2^{-j}$, $j\ge1$. For each shell set $z=m_j t$. Its normalized return $4\pi^2 t^2 K_{m_j}(t)$ is $z K_1(z)$. Its normalized energy band $8\pi^2 t^2 N_j(1/t)$ is $\sqrt{1-z^2}-z^2\operatorname{arcosh}(1/z)$ below $z=1$, and zero above. This example uses free Green functions at positive time, so the unsmeared total measure can be infinite. One may damp them by a fixed positive time to get finite measures with the same large-time limits. The numerical sums truncate after 60 terms with omitted normalized tail bounded by $2^{-60}$. For $\log z<-32$ the replay uses the small-argument limit one and for $\log z>6$ it uses zero. The outputs are floating-point checks.

| $\log t$ | Normalized band from the positive masses | With a mass-zero atom of weight $1/8$ |
|---:|---:|---:|
| 6 | 0.24269470 | 0.36769470 |
| 24 | 0.06249997 | 0.18749997 |
| 96 | 0.01562500 | 0.14062500 |
| 768 | 0.00195313 | 0.12695313 |
| 6144 | 0.00024414 | 0.12524414 |

The replay also checks 240 complex quarter-turn comparisons, 48 circle bounds, 352 lattice alignment examples, 225 finite conditional sampling examples, the filter rates in four model spectra and a [hidden massless term](WILSON_MASSLESS_MULTIPOLES.md#4-control-example-and-scope). At radius 64 the last test gives the scaled angular orders zero, two and four to within $10^{-7}$ of $0,2,50$ respectively.

The [Lean file](UnifiedTheory/Audit/WilsonLoopDensityBounds.lean) contains 20 deductions. In particular its last two results prove the dominated convergence and band comparison in §3 for finite mass mixing measures given the indicated measurability, barrier and individual decay bounds. The transfer construction, existence of the common exterior functions, maximum principle application and exact spectral identities are mathematical arguments for review. They have not been formalized here.

From the project root the following commands replay the saved numerical record and the Lean checks with the installed dependencies.

~~~sh
python3 -B -W error scripts/wilson_loop_density.py
python3 -B - <<'PY'
import os, sys
sys.path.insert(0, "scripts")
import check_wilson_invariant_return as replay
replay.AUDITS = ("LoopDensityBounds",)
replay.verify_lean(os.environ.copy())
PY
~~~

The outstanding Wilson dynamics question is to exclude **all** invariant masses in a fixed interval $[0,M)$ in the positive-energy part of a generating family, or to prove the sufficient [one-energy zero](WILSON_LOOP_DENSITY.md#4-choosing-coefficients-that-recover-the-primary-measure). Knowing the leading coefficient or even the entire null-shell measure alone does not settle that question.
