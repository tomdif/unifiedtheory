# What happens at the quadratic Wilson band bound?

[Band estimate](WILSON_BAND_UPPER.md) · [Momentum estimate](WILSON_MOMENTUM_UPPER.md) · [Exact checks](scripts/wilson_band_rigidity.py) · [Record](data/wilson_band_rigidity.json) · [Lean moment inequalities](UnifiedTheory/Audit/WilsonBandRigidity.lean) · [Progress](WILSON_MASS_GAP_PROGRESS.md)

For a fixed limiting reading, the quadratic bound has a rigid leading term. Any nonzero leading term has the **massless scalar two-point function** as its scaling limit. This follows from transferring the same reading in all four directions. We first prove this for a reading even under the four coordinate reflections. Section 5 extends the conclusion to arbitrary real bounded local readings using the [odd reflection estimate](WILSON_ODD_UPPER.md). Neither continuous rotation symmetry nor a particle interpretation is assumed for this part.

Sections 6 and 7 give separate sufficient conditions for a pole in the **original** spectral measure. The weaker test needs only a one-sided inequality on an angular average. Neither a vanishing leading term nor a mass gap is established for the interacting Wilson theory.

**Update of 30 December.** Under the [eight directional representations and the momentum cone](WILSON_EXTERIOR_MASS_SOURCE.md#1-a-distinction-between-a-scaling-limit-and-a-pole), the exterior equation removes the additional conditions in §§6–7 for detecting a pole from $C>0$. Strictly positive masses together contribute $o(v^2)$, even with accumulation at zero. [Higher angular averages](WILSON_MASSLESS_MULTIPOLES.md) also detect massless components with $C=0$.

## 1. Statement and common extraction

Use the ordinary isotropic Wilson law and the transfer and one-reference assumptions of the [band estimate](WILSON_BAND_UPPER.md). Take a real uniformly bounded reading in a four-cube of fixed physical side $a>0$, invariant under reflection in each of the four midplanes, with the usual link reversals. It need not be invariant under permutations of the axes. Take the ordered mesh and volume limits, with simultaneous subsequence extraction for the four choices of transfer direction. The reading may vary through these limits. **Fix that extraction** before taking energy to zero.

For each choice $i$ of time, place the cube against the reflection plane and denote by $\nu_i$ the finite-energy limiting reflected measure **restricted to $E>0$**. Write $N_i(v)=\nu_i(0<E\le v)$. There is a single $C\ge0$ such that in every direction
$$
 \boxed{\displaystyle
 \lim_{v\downarrow0}\frac{N_i(v)}{v^2}=\frac{C}{8\pi^2},\qquad
 \frac1{v^2}(E/v,\mathbf p/v)_*\nu_i
 \ \longrightarrow\
 \frac{C}{(2\pi)^3}\frac{d^3p}{2|\mathbf p|_2}\,
          \delta_{|\mathbf p|_2}(dE).}                              \tag{1}
$$
Convergence is vague on finite energy and momentum, including the origin. Thus even a positive **upper limit** of the quadratic ratio enforces this particular nonzero limit. When $C=0$ the conclusion is $o(v^2)$ for the fixed reading. There is no asserted rate uniform over different limiting readings.

Here are the common inputs. The cone and band estimates in each direction give, with constants allowed to depend on the reading bound and $a$,
$$
 E\ge\|\mathbf p\|_\infty,\qquad N_i(v)\lesssim v^2,\qquad
 \int_{\mathbf p\in B}\min(E,1)\,d\nu_i\lesssim |B|.                \tag{2}
$$
For the last bound use the positive filter in (2) of the band estimate. The second bound uses finite total mass at high energy. Earlier cut readings can be centered in a cube by translation. A pad of $d$ on the facing side multiplies the measure by $e^{-2dE}$ and leaves (1) unchanged.

Let $R(x)$ denote the limiting ordinary autocorrelation of the reading and its translate. On $|x_i|>a$ it equals
$$
 R(x)=m_i+\int e^{-(|x_i|-a)E+i\mathbf p\cdot x_{\perp i}}\,d\nu_i.
                                                                    \tag{3}
$$
Indeed reflection turns the first mark into the same mark, with displacement $a$ between the two centers at zero free gap. The static term $m_i$ is supported at zero momentum by the cone. At a strictly positive free gap the positive high energies are suppressed exponentially. The negative tail at cutoff disappears by comparison to the half-period clock, and bounded energies have tight momenta in the ordered limits by the momentum estimate. These arguments give (3) along tick sequences approaching each fixed separated displacement. Equivalently one may extract first on a countable dense set of displacements and use continuity of the limiting integrals. The formulas agree on overlaps since they come from the same ordinary correlation. Letting two of the coordinates tend to infinity gives $m_i=m_j=m$. The correlation is even in each coordinate separately.

## 2. A Fourier function with four integral representations

Use $\widehat f(k)=\int e^{-ik\cdot x}f(x)\,d^4x$. Choose a smooth cutoff even in each coordinate, zero on $\|x\|_\infty\le 2a$ and one on $\|x\|_\infty\ge 3a$, and multiply $R-m$ by it, setting the result $f$ to zero on the interior. Its precise choice will disappear. For every multi-index $\beta$,
$$
 |\partial^\beta f(x)|\lesssim_\beta (1+|x|_2)^{-2-|\beta|}.
$$
Choose a largest coordinate as time in (3). Each derivative costs at most $E$ by the cone, and integrating $E^n e^{-rE}$ costs $O(r^{-2-n})$ by (2).

Consequently $G=\widehat f$ is a locally integrable function smooth away from zero, with
$$
 |\partial^\beta G(k)|\lesssim_\beta |k|_2^{-2-|\beta|}.             \tag{4}
$$
For details, cut $f$ into smooth dyadic annuli of radii $L\ge1$ and a smooth core. Scaling and integration by parts bound the transformed annular derivatives by $C_{\beta,M}L^{2+|\beta|}(1+L|k|_2)^{-M}$. Summing gives (4). The partial sums for $\beta=0$ have a locally integrable majorant in four dimensions, so no distribution supported at zero has been lost.

Write $k=(s,y)$ in any selected direction $i$. We claim that for $|s|\le 1/a$,
$$
 G(s,y)=\int\frac{d\lambda_{i,y}(E)}{E^2+s^2}+O(1),\qquad
 \operatorname{supp}\lambda_{i,y}\subset[\|y\|_\infty,\infty),
 \qquad \|\lambda_{i,y}\|\lesssim1.                              \tag{5}
$$
The measures are positive. The bound holds for almost every $y$ simultaneously for every such $s$ away from the origin. No regularity of the disintegration in $y$ is required.

First replace $f$ by the function
$$
 H_i(x)=\int e^{-(|x_i|-a)_+ E+i\mathbf p\cdot x_{\perp i}}d\nu_i .
$$
The difference is integrable. Outside a bounded region it is supported on $|x_i|\le a$. Put $r=\|x_{\perp i}\|_\infty>3a$. On that interval $H_i$ equals the value at $x_i=a$ by continuity from above in (3). Transfer in a coordinate realizing $r$ and use evenness in $x_i$. Replacing $\cos(p_i x_i)$ by $\cos(p_i a)$ costs at most $a^2 E^2$ under this other transfer. The error is $O(r^{-4})$ by (2), integrable in the three remaining coordinates. All functions on the bounded region are bounded.

The one-dimensional transform of the flat middle and its two exponential tails is
$$
 \int_{\mathbb R} e^{-ist-E(|t|-a)_+}\,dt
       =\frac{2E}{E^2+s^2}
                \left(\cos(as)+E\frac{\sin(as)}s\right).          \tag{6}
$$
Use the continuous value at zero. These transforms can be taken under the measure in distributions since $\int(2a+2/E)\,d\nu_i<\infty$ by (2). For $E>1/a$ the right side is bounded by $2/E+2a$. For $E\le1/a$ replacing the parenthesis by $1+aE$ costs $O(E)$ in the full expression, since the change inside is $O_a(s^2)$. Both errors have bounded momentum density by (2). The transform of the integrable difference is also bounded. Disintegrating
$$
 (2\pi)^3\,2E(1+aE)\,\mathbf1_{E\le 1/a}\,d\nu_i(E,y)
           =d^3y\,d\lambda_{i,y}(E)
$$
proves (5) almost everywhere. For almost every fixed $y\ne0$ continuity in $s$ extends the uniform error bound to all the indicated $s$.

## 3. A common residue on the coordinate planes

Because of evenness write $u_i=k_i^2$ and use $\mathcal G(u)=G(\sqrt{u_1},\ldots,\sqrt{u_4})$. Fix the three other squared coordinates, with maximum $h$. Vary $u_i$ from $u$ to $w$ with $0\le u\le w\le a^{-2}$, avoiding the origin. Then
$$
 \mathcal G(w)\le\mathcal G(u)+O(1),\qquad
 (u+h)\mathcal G(u)\le(w+h)\mathcal G(w)+O(w+h).                   \tag{7}
$$
Indeed $(u+h)/(E^2+u)$ is nondecreasing in $u$ since $E^2\ge h$. The bounds follow from (5) on almost every line and extend to every line by continuity of $G$ off zero. Likewise $G$ is bounded below by a fixed negative constant near zero.

On axis $i$, $u\mathcal G(u e_i)$ has a finite nonnegative limit $C_i$ as $u\downarrow0$. It is bounded by (4), and (7) with $h=0$ puts its upper limit at most $w\mathcal G(w e_i)+O(w)$ for every small $w>0$. On the $i,j$ plane put
$$
 F_{ij}(u,v)=(u+v)\mathcal G(u e_i+v e_j).
$$
Increasing either argument raises $F_{ij}$ up to an error bounded by a constant times the final sum. In particular $F_{ij}(u,0)\le F_{ij}(u,v)+O(u+v)$. Let $u$ tend to zero and then $v$ to zero to get $C_i\le C_j$, hence equality by reversal. Write their common value as $C$. The same inequality gives a joint lower limit of at least $C$ at the origin. For the upper limit compare $F_{ij}(u,v)$ to $F_{ij}(\delta,v)+O(\delta+v)$ for fixed $\delta>u$, then send $\delta$ to zero. This proves the joint limit $C$ on every such plane.

## 4. Why the Euclidean norm is forced

The rescalings $v^2 G(vk)$ are precompact locally uniformly off zero by (4). Let $Q(k)$ be any subsequential limit. Write $\mathcal Q$ in squared coordinates as above. It is nonnegative, and (7) now holds without errors. On points with at most two nonzero coordinates, §3 gives
$$
                   \mathcal Q(u)=C/\textstyle\sum_j u_j .
$$
We extend this formula by induction on the number of nonzero coordinates.

Take a variable squared coordinate $w$, with the other coordinates $u_j$ fixed, sum $S>0$ and maximum $h$. Along this line there is a finite positive measure $\rho$ supported on $[h,\infty)$ such that
$$
          g(w):=\mathcal Q(w,(u_j))=\int\frac{d\rho(z)}{w+z},
                    \qquad w\ge0.                               \tag{8}
$$
To see this, choose good transverse arguments in (5) divided by $v$ tending to $(\sqrt{u_j})$. Push the corresponding bounded measures forward by $E\mapsto E^2/v^2$ and take a further weak limit on the compactified half-line. The integrand vanishes at infinity, and the lower endpoints stay above $h/2$ for small $v$. The $O(1)$ error in (5) disappears after multiplication by $v^2$. Local uniform convergence proves (8), even for lines through exceptional transverse arguments of (5).

The induction hypothesis gives $g(0)=C/S$. For $w\ge h$, successively raise each remaining coordinate from zero to $u_j$. The maximum of the other coordinates stays $w$ at each step, so (7) in the limit gives
$$
           \frac{C}{w}\prod_j\frac{w}{w+u_j}
                   \le g(w)\le \frac{C}{w}.                     \tag{9}
$$
Thus $\int d\rho=C$ by sending $w$ to infinity in $wg(w)$. Also
$$
 \int z\,d\rho(z)
 =\lim_{w\to\infty}w[C-wg(w)]\le CS,
 \qquad \int z^{-1}\,d\rho(z)=C/S .
$$
The first equality uses monotone convergence and the bound uses (9). Consequently $\int (z-S)^2/z\,d\rho\le0$. The only possibility is $\rho=C\delta_S$, including the zero measure for $C=0$. This closes the induction. Every subsequence has the same limit,
$$
                    v^2 G(vk)\ \longrightarrow\ C/|k|_2^2 .       \tag{10}
$$
The coordinate cone in (2) suffices. A Euclidean momentum cone was not inserted as an assumption.

For an exact check of the role of (9), take $C=1$ and two nonzero $u_j$ both equal to one. The measure $\frac14\delta_1+\frac34\delta_3$ matches the total and inverse moment, but its first moment is $5/2$. At $w=4$ it gives $11/70$, below the required $4/25$ by $1/350$. The single atom at two gives $1/6$ and passes.

## 5. Returning to positive energy

By (4) the convergence (10) holds in tempered distributions. Fourier inversion gives
$$
            v^{-2} f(x/v)\ \longrightarrow\
                         \frac{C}{4\pi^2|x|_2^2}.
$$
For example invert $\int_0^\infty e^{-s|k|_2^2}ds$ by Gaussian integration. The derivative bounds on $f$ make the convergence locally uniform off zero.

For a positive time $t$ in any chosen direction, (3) identifies the left side at $(t,\mathbf x)$ for small $v$ with the Laplace and Fourier transform of the rescaled measure in (1), using clock $t-av$. The rescaled measures have mass at most a constant times $L^2$ on $E\le L$ by (2), uniformly in $v$. They have no concentration at zero, their bounded-energy momenta stay bounded, and the exponential kills the high tail uniformly for $t-av\ge t/2$. Thus every vague limit has transform $C/(4\pi^2(t^2+|\mathbf x|_2^2))$. Direct radial integration gives this transform for the measure on the right of (1). Uniqueness follows from Fourier and Laplace uniqueness, first damping by any positive clock to obtain finite measures. The limit gives no mass to $E=1$. Integrating through that level gives $C/(8\pi^2)$ and proves (1).

In particular, if $C>0$, the fraction of the band weight on
$\big|E-|\mathbf p|_2\big|\ge\epsilon E$ tends to zero for every $\epsilon>0$. One can discard $E\le\eta v$ at cost $O(\eta^2 v^2)$ and then use (1) on a closed set away from the limiting shell. Concentration under rescaling does not by itself give an atom on the original shell.

**Extension to general readings.** Decompose $F=A+B$, where $A$ is the average over the sixteen coordinate reflections about the cube center. Take a common extraction including all parity pieces. The [fourth-power bound](WILSON_ODD_UPPER.md#1-result) gives $N_{B,i}(v)=O(v^4)$ in each direction, while $N_{A,i}(v)=O(v^2)$. On $0<E\le v$ the total variation of the difference of the $F$ and $A$ measures is at most
$$
       N_{B,i}(v)+2\sqrt{N_{A,i}(v)N_{B,i}(v)}=O(v^3).
$$
Indeed the matrix of spectral measures for $A,B$ is positive on each Borel set by the common transfer expansion, a property preserved under vague limits. Apply Cauchy–Schwarz on each member of any finite partition, then once more to sum. Applying this with $Lv$ for any fixed $L$ proves (1) for $F$ with exactly the coefficient of $A$. An extraction of only the original pairing can first be refined without changing that limiting measure.

## 6. An extra condition that detects an actual pole

Here is one sufficient hypothesis that permits massive contributions to break rotation symmetry. Return to an all-even reading, use the original time direction $t$ and put
$$
 D_j(t,\mathbf x)=(x_j\partial_t-t\partial_{x_j})(R-m)(t,\mathbf x)
                      \quad (t>a,\ j=1,2,3).
$$
Assume for some $b>0$ and all $\beta\in C_c^\infty(\mathbb R^3)$ that
$$
 \left|\int D_j(t,\mathbf x)\,\widehat\beta(\mathbf x)\,d^3x\right|
            \le C_{\beta,j} e^{-bt}\quad(t\ge a+1),              \tag{11}
$$
where $\widehat\beta(\mathbf x)=\int e^{-i\mathbf p\cdot\mathbf x}\beta(\mathbf p)d^3p$. Exact radiality at large distances suffices. With (11), the original measure on $0<E<b$ has the form
$$
 d\nu(E,\mathbf p)=e^{-aE}\frac{d^3p}{2E}\,d\eta(q),
 \qquad q=E^2-|\mathbf p|_2^2\ge0,\qquad
                   \eta(\{0\})=C/(2\pi)^3.                      \tag{12}
$$
This is an identity in coordinates $(q,\mathbf p)$, with $E=\sqrt{q+|\mathbf p|_2^2}$. In particular, under (11), absence of a massless pole is equivalent to $N(v)=o(v^2)$.

To prove it let $\mu=e^{aE}\nu$ on positive energies and extend by zero to the rest of the line. Fourier transforming (3) in space shows that (11), up to the fixed factor $-i(2\pi)^3$, bounds the Laplace transform against $\beta$ of the distribution
$$
             T_j=\partial_{p_j}(E\mu)+\partial_E(p_j\mu).
$$
Indeed the two terms after transformation are the momentum derivative of the energy-weighted measure and $t$ times its $p_j$-weighted measure. For $t_0>a+1$ the Cauchy transform
$$
            \left\langle T_j,\frac{\beta(\mathbf p)e^{-t_0 E}}{E-z}
                   \right\rangle
$$
is analytic off $[0,\infty)$. In $\Re z<0$ it equals the integral over $s\ge0$ of $e^{sz}$ times the tested Laplace transform at $s+t_0$. This extends it across $(0,b)$ by (11). The jump across that interval, divided by $2\pi i$, is the tested distribution weighted by $e^{-t_0 E}$. This follows by taking the two kernels at $z=u\pm i\epsilon$, whose difference gives the Poisson approximate identity in $u$, valid also after one derivative. The jump vanishes for every $\beta$, so $T_j=0$ throughout $0<E<b$.

In coordinates $(q,\mathbf p)$ the vector field $E\partial_{p_j}+p_j\partial_E$ is $E\partial_{p_j}$ at fixed $q$. Hence the pushforward of $2E\mu$ has all three distributional momentum derivatives zero. It is locally the product of Lebesgue measure in $\mathbf p$ and a positive measure in $q$, by testing on rectangles or mollifying in the momentum variables. These local descriptions agree along each connected fiber $0<q+|\mathbf p|_2^2<b^2$. For $q<0$ the fiber is a three-dimensional shell containing open sets violating the coordinate cone, for instance near a momentum axis. Thus all negative $q$ are excluded. The measure $\eta$ is finite near zero by taking a small momentum ball away from zero inside these fibers for all small $q\ge0$. The contribution of $0<q\le v^2$ to $N(v)$ is at most $\pi v^2\eta((0,v^2])=o(v^2)$, by $E\ge|\mathbf p|_2$. The atom contributes $\pi v^2\eta(\{0\})+o(v^2)$. Comparing with (1) proves (12).

## 7. A weaker test on the angular average

For this part drop (11) and retain (1). Use only a neighborhood of the candidate shell
$$
     u=\log E,\qquad q=E^2-|\mathbf p|_2^2,\qquad
     \mathcal W=\{E=e^u<b,\ |q|<E^2/2\}
$$
for some fixed $b>0$. On this region let $\gamma$ be the pushforward to $(u,q)$ of $(E/|\mathbf p|_2)e^{aE}\nu$. The extra assumption is
$$
 \boxed{\displaystyle
       \partial_u\gamma\ \ge\ (2-\omega(e^u))\gamma,\qquad
       A(s):=\int_0^s\omega(t)\frac{dt}{t}<\infty\quad(0<s<b),}   \tag{13}
$$
where $\omega$ is continuous and nonnegative on $(0,b)$. The derivative is taken at fixed $q$. In particular (13) means $-\int\partial_u\phi\,d\gamma\ge\int(2-\omega(e^u))\phi\,d\gamma$ for nonnegative smooth tests compactly supported in $\mathcal W$. It allows either sign of $q$ and requires no angular information. Formula (12) implies equality for $\omega=0$, since at fixed $q$, $r=|\mathbf p|_2$ obeys $r\,dr=E\,dE$ and then $d\gamma=2\pi E^2du\,d\eta(q)$. The inequality still holds, for example, if this last expression is multiplied by a positive factor $L(u,q)$ with $\partial_u\log L\ge-\omega(e^u)$.

Define $\lambda_\pm=E^{-2}e^{\pm A(E)}\gamma$. Then (13) implies
$$
 \boxed{\displaystyle
        \frac{C\log 2}{4\pi^2}
          \le\lambda_+\{s/2<E<s,\ q=0\}
                     \qquad (0<s<b).}                           \tag{14}
$$
Thus absence of actual shell weight on even one such interval forces $N(v)=o(v^2)$ under (13). A nonzero quadratic limit forces actual shell weight in every such interval.

Indeed $\partial_u\lambda_+\ge0$ in distributions by the integrating factor. Translating a nonnegative test to the right in $u$ can only increase its integral, by differentiating the translated test. The same holds for open rectangles whose closures stay in $\mathcal W$ throughout the translation, by approximation from inside. For $0<v<s<b$ this gives
$$
 \lambda_+\{v/2<E<v,\ |q|<v^2/16\}
       \le\lambda_+\{s/2<E<s,\ |q|<v^2/16\}.
$$
The rectangles stay inside the region because $E\ge v/2$. The right side decreases to the right side of (14) as $v$ decreases to zero. On the left, (1) applies with bounded weights in rescaled coordinates and the limiting measure gives zero mass to the boundaries. The limit is $C(4\pi^2)^{-1}\int_{1/2}^1 dr/r$ since $A(v)\to0$. This proves (14).

If also $\partial_u\gamma\le(2+\omega(e^u))\gamma$, then $\partial_u\lambda_-\le0$. The same proof gives $\lambda_-\{s/2<E<s,\ q=0\}\le C\log 2/(4\pi^2)$ and hence the converse pole criterion.

The decay and differential inequalities in these last two sections are additional physical inputs. Even with (12), a continuous mass distribution reaching zero can have $C=0$. A gap would require an interval free of all such spectral weight for a generating family.

As a diagnostic for (13), put positive spectral weight $E\,dE$ on $0<E<1/2$ with uniform angular probability and $|\mathbf p|_2=E\sqrt{1-E^2}$. It has the scaling form (1) with $C=4\pi^2$ and no massless pole. Its $q=E^4$ curve lies inside the first rectangle above at $v=1/64$ and misses the translated one at $s=1/4$. This tests the distinction between (1) and (13) alone. There is no claim that this measure admits the four Wilson transfer readings.

The [replay](scripts/wilson_band_rigidity.py) checks the scalar identities in the Fourier and moment arguments, the shell normalizations and the two controls. The Wilson transfer, distributional and limiting arguments remain analytic research proofs.
