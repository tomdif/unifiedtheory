# Energy density from two ordinary directions of a Wilson cube

30 December 2026 (New York) · Conditional analytic proof for review · [Test on loop correlations](WILSON_LOOP_DENSITY.md) · [Earlier infinite-lattice argument](WILSON_READING_SHELL_DENSITY.md) · [Progress](WILSON_MASS_GAP_PROGRESS.md)

## 1. Result and inputs

Use the ordinary periodic isotropic $SU(2)$ Wilson four-cubes with the mesh limit before the period limit. Assume the [one-reference pressure and diagonal transfer inputs](WILSON_MOMENTUM_UPPER.md#1-what-the-bound-excludes) and the resulting component cone and tightness in all four directions. The proof uses the two ordinary axial readings in §2 below. One may instead assume these representations directly. No diagonal reflection positivity of a blocked law, rotational covariance of a continuum field, vacuum clustering, or spectral gap is assumed.

Fix a bounded physical box $B$ compactly in positive time. A complex fine observable $F$ in $B$ may vary with the cutoff and the period, with $\|F\|_\infty\le L$ eventually. Take any common ordered limiting choice. Put $d=\lim\mathbb E[(\Theta F)F]$, where reflection includes conjugation. Write $\nu$ for its time spectral measure in energy and three-momentum. It is positive and $\|\nu\|\le d\le L^2$. The energy marginal on $E>0$ has a continuous density $\rho_F$ with the following bounds on every compact interval $I\Subset(0,\infty)$,
$$
 \begin{aligned}
 \Lambda&=1+\log(L^2/d),\\
 \sup_I\rho_F&\le C_{B,I}d\,\Lambda^2,\\
 |\rho_F(E)-\rho_F(E')|&\le C_{B,I}d\,\Lambda^4 |E-E'|^{1/2},
                              \qquad E,E'\in I .                    \tag{1}
 \end{aligned}
$$
For $d=0$ take both bounds to be zero. We can use any upper estimate $d_0\le L^2$ for $d$ throughout the proof in place of $d$. For $L=1$, taking $d_0=1$ gives constants common to **all** these observables and limiting choices, including the unprojected part of any sampled loop. The dependence on $d$ is useful when the sup norm allowance is enormous but the reflected norm is tiny.

The earlier [Mellin estimate](WILSON_NULL_MOMENTUM_MELLIN.md) uses positive diagonal clocks for whole-lattice measures at each mesh. Here the relevant input on the original periodic cubes is weaker in one respect. After passing to the ordered limit we have two axial transfer representations on an overlap, with an oscillatory spatial phase in the positive measure. We remove the phase using a circle in the complex displacement plane. This supplies a direct proof of the full momentum cone from the component cones along the way.

## 2. Using two axes at a separated pair

Use the [axial transfer construction](WILSON_SPECTRAL_ROUNDNESS.md#2-four-readings-of-the-same-pair) for the expectation of $(\Theta F)\tau_{(t,x,y)}F$. Here $x$ is the displacement along spatial axis $i$ and $y\in\mathbb R^2$ contains the remaining two. For $t>0$ and $x>b$ it gives
$$
 \int e^{-tE+ixp+iy\cdot s}\,d\nu
    =\int e^{-(x-b)H+itq+iy\cdot s}\,d\sigma_i .                    \tag{2}
$$
Here $b>0$ is a common separation allowance larger than the spatial widths with padding, depending only on $B$. The spatial cut locations can be shifted to make the free gap $x-b$. The opposite reading uses a complex measure $\sigma_i$ of variation at most $L^2$. This is a mixed pairing of two marks. The conjugate product of their matrix entries is dominated in variation by half the sum of their two positive diagonal measures, each of mass at most $L^2$. The same control for restriction to Borel subsets gives the component cone for $\sigma_i$. Complex marks are covered by splitting into real and imaginary parts for the tightness and using the original complex squares for the mass. Further extraction for the three other axes keeps $\nu$ fixed.

In (2) the only cones used so far are $E\ge\max(|p|,\|s\|_\infty)$ and $H\ge\max(|q|,\|s\|_\infty)$. The pressure input is used here. Before these limits the signed thermal differences need not satisfy either inequality. High positive energies are suppressed in the free gaps and negative tails disappear by the bounded moments at arbitrarily large fixed delays. A positive initial time margin also permits moving the time cut back by a fixed distance within the empty gap, so the representation at zero extra translation loses no finite mass to infinite energy. For the bounds it suffices that $\|\nu\|\le d$.

Choose $\ell=3b$. Set $t=\ell$ and allow complex $x=z$ with $|\Im z|<\ell$ and $\Re z>b$. The overlap is open. We may differentiate first in both $t,x$ near real points and then continue in $z$, by exponential integrability. Acting with $-\partial_t,-i\partial_x$ substitutes
$$
                     (E,p)\quad\longleftrightarrow\quad(-iq,iH).
$$
In particular $R=E^2-p^2$ corresponds to $R'=H^2-q^2$. Both are nonnegative. For $\epsilon=\pm1$ let $L_\epsilon=E+\epsilon p$ and $U_\epsilon=H-\epsilon q$. Those are nonnegative too. Use the same $z$ in the two measures
$$
 d\mu_z=e^{-\ell E+izp}d\nu,\qquad
 d\eta_z=e^{-(z-b)H+i\ell q}d\sigma_i.
$$
For every Borel set $D$ of $(R,s)$ on the left and $(R',s)$ on the right we have
$$
    \int_D L_\epsilon^j\,d\mu_z
          =(\epsilon i)^j\int_D U_\epsilon^j\,d\eta_z,
                 \qquad j=0,1,\ldots .                             \tag{3}
$$
Indeed Fourier uniqueness in $y$ gives the identity on all spectator sets with an arbitrary power of $R$ inserted by the derivatives. For each such set take the difference of the two resulting measures on $R$. Its lift distributing weight equally at $\pm\sqrt R$ has every moment zero and an exponential moment in variation since $\sqrt R\le E$ and $\sqrt{R'}\le H$. Its Fourier transform is analytic in a strip and vanishes to all orders at zero. This proves the identity on rectangles and then on all Borel sets, as in the [mass-window argument](WILSON_CLOCK_MASS_WINDOWS.md#2-equality-on-every-borel-window).

## 3. A quarter-turn and a circle remove the phase

The phase in (3) is exactly a quarter-turn. The Laplace transforms at $w L_\epsilon$ and $w\epsilon i U_\epsilon$ agree near $w=0$ by (3), and so throughout $\Re w>0,\ \Re(\epsilon i w)>0$. Put $w=r e^{-\epsilon i\pi/4}$, differentiate in $r$, multiply by $-r^{-i\xi}$ and integrate over $0<r<\infty$. The absolute integral for each nonzero argument is at most $\sqrt2$ before the measure factor. Zero arguments drop out. Using $\int_0^\infty r^{-i\xi}v e^{-rv}dr=\Gamma(1-i\xi)v^{i\xi}$ on the two rays of angles $\mp\epsilon\pi/4$ and canceling the common nonzero gamma factor gives
$$
 f_D(z)=\int_{D,L_\epsilon>0}L_\epsilon^{i\xi}d\mu_z
       =e^{-\epsilon\pi\xi/2}\int_{D,U_\epsilon>0}
                           U_\epsilon^{i\xi}d\eta_z .              \tag{4}
$$
The left side alone defines $f_D$ on the entire strip $|\Im z|<\ell$. Assume $\epsilon\xi\ge0$. On the circle $|z|=2b$ the first representation bounds $|f_D|$ by $\nu(D)$. On the arc $\Re z>b$, one third of the circle, the second bounds it by $e^{-\pi|\xi|/2}|\sigma_i|(D)$. The submean inequality for $\log|f_D|$ at zero gives
$$
 \left|\int_{D,L_\epsilon>0} L_\epsilon^{i\xi}e^{-\ell E}\,d\nu\right|
    \le e^{-\pi|\xi|/6}\nu(D)^{2/3}|\sigma_i|(D)^{1/3}.             \tag{5}
$$
If either mass vanishes use uniqueness or take a decreasing positive regularization of the bounds. At the center the phase $e^{izp}$ has disappeared. The measure there is real so the estimate holds also for the other sign of $\xi$. It holds separately for each sign of $p$ in $L_\epsilon$. This last use of reality would be invalid on the arc.

## 4. The full cone and quantitative line densities

Temporarily let $m^2=R-|s|^2$ be a signed real variable. Use the same definition on the other side with $R'$. Suppose $0<d\le L^2$, and put $\alpha=d/L^2$. Dominate the measures on $(m^2,s)$ by the pushforward of $\nu$ plus $\alpha$ times the pushforward of $|\sigma_i|$. The conditional transform of the first damped measure on $\log L_\epsilon$ away from zero obeys
$$
       |\widehat h(\xi)|\le
           \min(1,\alpha^{-1/3}e^{-\pi|\xi|/6})
                       \le C e^{-c|\xi|/\Lambda} .                 \tag{6}
$$
Indeed apply (5) to every Borel subset, bounding each of the masses by the dominating measure times $1$ or $1/\alpha$. This bounds variation by summing over partitions. Take a countable dense set of frequencies and extend by continuity of each conditional transform. The last inequality follows by raising the second bound to power $1/\Lambda$ and using the first bound. Fourier inversion gives an analytic density in $r=\log L_\epsilon$ on the real line, with derivatives bounded by $C^{j+1}j!\Lambda^{j+1}$. Relative to any larger dominating measure the same conclusion holds by multiplying the conditional measures by their Radon–Nikodym factors.

Here is the cone argument. For $R>0$ the map $p\mapsto\log(E+p)$ ranges over all reals at fixed $R$, with $dr=dp/E$. A nonzero conditional density must therefore charge every open interval of $p$. The component cone forces $\sqrt R\ge\|s\|_\infty$ by considering $p$ near zero. For $R=0$ either nonzero ray $p=\pm E$ would likewise extend to arbitrarily small $E$ by using the appropriate sign, forcing $s=0$. Thus for every pair of different components $E^2\ge p_i^2+p_j^2$ almost everywhere. Now apply the same reasoning to a line in the remaining direction with $E^2\ge |s|^2$ already known. At $p$ near zero it gives $R\ge |s|^2$. Consequently $E^2\ge|\mathbf p|^2$ and $m^2\ge0$ almost everywhere on the first measure. The exceptional rays $R=0$ with $E>0$ have no weight, by conditioning in a transverse direction where $R>0$ and that new component cannot have an atom at zero.

The measure on the second side need not be assigned a mass on its hypothetical negative part. From now on restrict the dominating measures to $m^2\ge0$ and use $m=\sqrt{m^2}$. Define
$$
     \tau=m_*\nu+\alpha\sum_{i=1}^3 m_*|\sigma_i|,\qquad
                               \|\tau\|\le4d,                     \tag{7}
$$
where the restriction is implicit. Omit the first measure's origin in what follows. The estimates hold simultaneously for almost every $m$ under $\tau$. More precisely disintegrate the dominating measures for the three lines over $\tau$. Each resulting spectator measure has mass at most one and the line density bounds are relative to that spectator measure.

## 5. Passing to the energy density

Write $E_m(p)=\sqrt{m^2+|p|^2}$, now using $p$ for all three coordinates. Conditional on $m$, the positive part of $e^{-\ell E}\nu$ has an analytic density $f_m(p)$ in $d^3p$ at $E_m(p)>0$, with
$$
       |\partial^\beta f_m(p)|
       \le C^{|\beta|+1}|\beta|!\left(\frac{\Lambda}{E_m(p)}\right)^{3+|\beta|}.
                                                                       \tag{8}
$$
Here are details of the dependence on $\Lambda$ in the [pure derivative proof](WILSON_ANALYTIC_SHELL_DENSITY.md#2-bounds-in-the-pure-coordinate-directions). Fix $E_m(p_0)=R_0>0$. On a ball of radius $r_0=c_0 R_0/\Lambda$ the line density in one coordinate $t$ is $h(\log(E+t))/E$ against the conditional spectator measure. For a complex increment $z$ of size at most $2r_0$ use
$$
 E(z)=E\sqrt{1+(2tz+z^2)/E^2},\qquad
 \log(E(z)+t+z)=\log(E+t)+\int_0^z E(w)^{-1}dw .
$$
The formula gives the local branch also near $E+t=0$ on nonexceptional lines. For sufficiently small absolute $c_0$, the imaginary increment in the log is less than $c/(2\Lambda)$ in (6) and the complex density is bounded by $C\Lambda/R_0$. Thus each pure derivative of order $j$ is bounded in variation on the ball by $C^{j+1}j! r_0^{-j}$, integrating over a segment of length at most $2r_0$ and using the spectator mass bound. The original conditional measure has mass at most one.

Cut off to the concentric half-ball using a smooth function supported in the ball with pure derivatives of orders $j\le N$ bounded by $(CN/r_0)^j$, obtained by $N$ mollifications on scale $r_0/(8N)$ of the indicator of the three-quarter ball. For $N\ge4$ the Fourier transform of the cut measure is bounded by $\min(1,(CN/(r_0|\xi|))^N)$ by differentiating along the largest component. Fourier inversion with $N=|\beta|+4$ gives (8), by integrating inside and outside radius $CN/r_0$. The continuous representatives agree on overlaps, as in [the joint argument](WILSON_ANALYTIC_SHELL_DENSITY.md#3-from-three-pure-derivatives-to-all-mixed-derivatives). One can obtain measurable versions by approximate identities. This gives ordinary analyticity locally and excludes any atom at rest at a positive energy.

Set $r_m(E)=\sqrt{(E^2-m^2)_+}$. In spherical coordinates
$$
   \rho_F(E)=e^{\ell E}\int_{[0,E)}
        E r_m(E)\int_{S^2}f_m(r_m(E)\omega)\,d\omega\,d\tau(m).      \tag{9}
$$
For $E,E'\in I$, $|r_m(E)-r_m(E')|\le C_I |E-E'|^{1/2}$. When both radii are positive use (8) on the intervening radial segment, which has energy in $I$. When only one is positive use the bound at that nonzero radius and its small size. This gives the second line of estimates in (1) by (7).

There is a saving of one factor of $\Lambda$ for the supremum. Where $|p|\le E/\Lambda$, (8) gives a contribution in (9) of at most $C_{B,I}\Lambda^2$ per unit $\tau$. Elsewhere some component has $|p_i|\ge E/(\sqrt3\Lambda)$. Integrate first on its conditional line. On each sign of $p_i$ the absolute Jacobian from $\log(E+p_i)$ to energy is $|dr/dE|=1/|p_i|$, while $|h|\le C\Lambda$. Summing over the three choices, both signs and their spectator measures gives another $C_{B,I}\Lambda^2$ per unit $\tau$. These bounds initially hold almost everywhere and then everywhere by continuity, proving (1).

## 6. Zeros and limitations

In a single limiting reading with positive-energy threshold $g_F$, any compact interval above $g_F$ has at most finitely many zeros of $\rho_F$. Indeed, on almost every mass with nonzero conditional density, (8) gives positivity almost everywhere in momentum by real analyticity on the connected open shell. Thus $g_F$ is the lower edge of those masses. Retain in (9) only masses $m\le a$ with $g_F<a<\inf I$. The resulting function is real analytic for $E>a$ by (8) on compact subsets, nonnegative and nonzero as a function. Its isolated zeros contain all zeros of the full density in $I$. This is the reasoning of [the individual threshold result](WILSON_ONE_READING_THRESHOLD.md#3-which-zeros-would-force-a-gap), here for the original ordered cube limits.

A particular reading can have an isolated zero inside its band, for example after a time difference tuned to the energy. An open gap does not follow from a single such zero. The [application to the walks](WILSON_LOOP_DENSITY.md) uses either the common-zero input for the entire primary family or a separate test on an interval. All statements in this note start with the ordered-limit axial representations. There is no claim of a continuous spectral density at finite cutoff.
