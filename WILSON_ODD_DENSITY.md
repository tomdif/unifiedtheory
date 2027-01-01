# Fourier densities and angular suppression for Wilson readings with a reflection sign

[Fourth-power bound](WILSON_ODD_UPPER.md) · [Momentum cone](WILSON_MOMENTUM_UPPER.md) · [General band estimate](WILSON_BAND_UPPER.md)

## 1. What is excluded

Use the same Wilson assumptions, ordered limits and four-axis extraction as [the fourth-power bound, §§1–3](WILSON_ODD_UPPER.md). In particular take the ordinary isotropic four-dimensional $SU(2)$ action, a centered uniformly bounded real reading $F$ in a cube of physical side $a$, and definite reflection signs $\sigma_j=\pm1$ at its center, **at least one negative**. Write $U$ for the limiting ordinary second moment and $\nu_i$ for the limiting reflected measure with axis $i$ used as time. Its physical energy is $E$, and $\mathbf p$ denotes its three physical momentum coordinates. All constants below are absolute unless indicated. Put $b=2a$, a physical length.

There are two distinct density bounds.

* Let $\mu_{\rm ord}$ be any local weak limit on $\mathbb R^4$ of the **ordinary** translation spectral measures, normalized to mass $\mathbb E F^2$ before taking limits and using angular frequencies. Then
  $$
                      d\mu_{\rm ord}(k)\le C U a^4\,d^4k .          \tag{1}
  $$
* In **every** choice of time, for Borel $A\subset\mathbb R^3$,
  $$
    \boxed{\displaystyle
      \int_{E>0,\ \mathbf p\in A}
                     \left(1+\frac1{aE}\right)d\nu_i
                     \le C U a^3 |A| .}                           \tag{2}
  $$
  In particular, the mass through energy $v$ above $A$ is at most $C U a^4 v |A|$. This strengthens the energy-weighted estimate for general readings to an inverse energy weight. It permits atoms in energy at fixed momentum.

There is a further bound near certain momentum planes. For a chosen time $i$, let $O$ be the spatial axes having sign **opposite to the time sign**, $r=|O|$, and $\mathbf p_O$ the corresponding coordinates. If $r\ge1$, then, for $0<\eta\le1$,
$$
 \boxed{\displaystyle
  \limsup_{v\downarrow0}(bv)^{-4}
       \nu_i\{0<E\le v,\ \|\mathbf p_O\|_\infty\le\eta E\}
                       \le C U\,\eta^{r+2}.}                      \tag{3}
$$
Using just (2) and the cone would give $\eta^r$. The reading and limiting measure stay fixed in (3). A uniform statement controlling exceptional scales is given in §4. In particular for **any** $\delta>0$,
$$
 \boxed{\displaystyle
 \int_{\substack{0<bE\le1\\
                  \|\mathbf p_O\|_\infty\le E(bE)^\delta}}
                   (bE)^{-4-r\delta}\, d\nu_i
                  \le \frac{C\,2^{r\delta} U}{1-2^{-2\delta}} .}               \tag{4}
$$

For example a compact off-diagonal spatial shear with odd signs in directions 1 and 2 and even signs in 0 and 3 has $r=2$ at time 0. This includes a bounded odd function of a symmetrically smeared contraction of two clover curvature components sharing one index, with the remaining indices 1 and 2. The low-energy fraction in $|p_1|,|p_2|\le\eta E$ has angular cost $\eta^4$ in (3). For time odd and all spatial directions even the cost for the entire small spatial momentum cube is $\eta^5$. When $r=0$ all signs are negative under our hypothesis and the [inverse fourth moment](WILSON_ODD_UPPER.md#4-when-all-signs-are-negative) already applies on the full cone.

These results still allow a gapless distribution at angles bounded away from the indicated planes. The argument uses the ordinary axial transfers only after the momentum cone has been obtained. It requires no reflection positivity at a diagonal wall of the shifted torus.

## 2. Ordinary Fourier spectrum on the grid

Take the grid covariance $R(z)$, $z\in\mathbb Z^4$, of [the fourth-power bound, (3)](WILSON_ODD_UPPER.md#2-an-ordinary-variance-with-four-transfer-expansions), with step $b$. Use normalized Haar measure $d\bar q=dq/(2\pi)$ per angle on $\mathbb T=[-\pi,\pi)$. Let $\gamma_i$ be the image of $\nu_i$ under
$$
                y=bE,\qquad q_{\hat i}=b\mathbf p\bmod 2\pi ,
$$
with $\hat i$ denoting the other axes. We need three conclusions of that calculation,
$$
 \begin{split}
 |R(z)|&\le C U(1+\|z\|_\infty)^{-4},\\
 R(z)&=\sigma_i\int e^{-(|z_i|-1/2)y}
           e^{i q_{\hat i}\cdot z_{\hat i}}\,d\gamma_i
                                      \qquad(|z_i|\ge1),\\
             &\qquad y>0,\qquad \|q_{\hat i}\|_\infty\le y
                                             \quad\gamma_i\text{-a.e.}
 \end{split}                                                       \tag{5}
$$
The last bound uses principal angular representatives. The first bound makes the covariance absolutely summable on every three-dimensional coordinate slice, uniformly in its offset. At height zero its transverse Fourier density $H_i(q_{\hat i})$ is continuous and lies between zero and $C U$. At height $n\ge1$ the corresponding Fourier density is $\sigma_i h_{i,n}$, where $h_{i,n}\ge0$ is the continuous density of the projection of $e^{-(n-1/2)y}\gamma_i$ to transverse angles, by (5). The coefficient at $-n$ is the same.

Take an odd axis. At axial frequency zero the Fejér sum
$$
       H_i-2\sum_{n=1}^N (1-n/(N+1))h_{i,n}
$$
is nonnegative. Indeed it is the transverse density of the positive ordinary spectral measure tested against the nonnegative axial Fejér kernel. Thus $2\sum_{n\ge1}h_{i,n}\le H_i$. The full ordinary spectral measure on this grid has a density $S$ with respect to $d^4\bar q$ bounded by $2\|H_i\|_\infty$. This follows either by summing its Fourier series along the odd coordinate or by uniform bounds on all the axial Fejér sums. For an even axis the sum at zero has **plus** signs and is now bounded by $\|S\|_\infty$. Consequently for every axis
$$
      d\lambda_i(y,q_{\hat i})=\frac{d\gamma_i(y,q_{\hat i})}{\sinh(y/2)},
       \qquad \int_{y>0}d\lambda_i(y,q_{\hat i})
                                  \le C U\,d^3\bar q_{\hat i},      \tag{6}
$$
since $2\sum_{n\ge1} e^{-(n-1/2)y}=1/\sinh(y/2)$. No absolute summability in four dimensions is required.

To pass to (1), at each cutoff fold the ordinary four-momenta by multiplication by the actual rounded grid spacing $b_D$ modulo $2\pi$. Their Fourier coefficients are exactly the grid covariances, so the folded measures converge weakly on the compact torus to $S\,d^4\bar q$. For a nonnegative continuous test supported in a cube of side strictly less than $2\pi/b$, its periodization in the variable $q=b_D k$ dominates the original test. The periodized functions converge uniformly to the analogous periodization at $b$. Their integrals against normalized Haar equal $(b_D/(2\pi))^4$ times the original test integral. This proves (1) locally and hence globally by a partition of unity, allowing arbitrary mass escaping to high momentum. Similarly, the folded bound (6) yields the unfurled inequality for $1/\sinh(aE)$ on any momentum cube of side less than $2\pi/b$ and then on all of $\mathbb R^3$. For $aE\le1$ this controls both terms in (2). For $aE>1$ the multiplier $W_{3/5}(aE)$ of [the general band bound, (2)](WILSON_BAND_UPPER.md#1-upper-bounds) is bounded below by a positive constant, proving the rest of (2).

## 3. Signs and transverse regularity

Write $\lambda_i(dy,q_{\hat i})$ for the positive kernels in a disintegration of (6) against $d^3\bar q_{\hat i}$. Their masses are at most $C U$ almost everywhere. Along each line of coordinate $i$ we have the representation
$$
 \begin{split}
 S(x,q_{\hat i})&=H_i(q_{\hat i})+
       \sigma_i\int [1-D_y(x)]\,\lambda_i(dy,q_{\hat i}),\\
 D_y(x)&=\frac{(1+\rho)(1-\cos x)}{(1-\rho)^2+2\rho(1-\cos x)},
                   \qquad \rho=e^{-y}.                           \tag{7}
 \end{split}
$$
Indeed $1-D_y$ is the cosine sum with weights $(1-\rho)\rho^{n-1}$ for $n\ge1$, so (7) has all the prescribed Fourier coefficients. The continuous version on the right applies for almost every transverse point. For $0\le x\le\pi$, $D_y(x)$ increases from zero and is at most two. In particular $S$ is decreasing with $|x|$ along even axes and increasing along odd axes, with weak inequalities throughout.

The cone in (5) ensures
$$
    |S(x,q_{\hat i})-S(0,q_{\hat i})|
      \le C U\min\{1,x^2/\|q_{\hat i}\|_\infty^2\}
                       \qquad (\|q_{\hat i}\|_\infty>0).          \tag{8}
$$
In fact $1-\rho\ge c\min(1,y)$ and $y\ge\|q_{\hat i}\|_\infty$. These properties can be used simultaneously in all coordinates away from the origin. To see this, the derivative of $D_y$ is
$$
       \frac{(1+\rho)(1-\rho)^2\sin x}
                  {[(1-\rho)^2+2\rho(1-\cos x)]^2}.
$$
Its absolute value is bounded by $C/\max(|x|,\|q_{\hat i}\|_\infty)$ on the support in (5). For $\rho\le1/2$ the bound follows from a constant denominator, and otherwise from comparison of the denominator before squaring to $y^2+x^2$. Thus (7) supplies bounded weak partial derivatives of $S$ on every box away from zero. Equivalently one can mollify inside such a box and use the same Lipschitz constants. A single continuous representative there inherits the coordinate monotonicities, evenness and (8) by approximation. No value at the common origin is needed.

## 4. Angular annuli and the summable remainder

Fix time axis $i$, opposite-sign axes $O$ and the remaining set $J$ of **same** signs including $i$. Put $T=\sigma_i S$. This function is decreasing in absolute coordinates in $J$ and increasing in those in $O$. Define
$$
                          T_0(q_J)=T(q_J,0_O),\qquad q_J\ne0 .
$$
For $0<t\le1$ and $z\in[-1,1]^3$ in the transverse directions set
$$
     A_t(z)=T_0(t,t z_{J\setminus\{i\}})
                       -T_0(2t,2t z_{J\setminus\{i\}}),
$$
writing the time coordinate first. Then $A_t\ge0$, and
$$
                \sum_{l\ge0} A_{2^{-l}t}(z)\le C U                \tag{9}
$$
by telescoping. This function does not depend on $z_O$.

On $t/2\le y\le t\le1$ one has $D_y(2t)-D_y(t)\ge c>0$ uniformly. One may use $c=3/1280$. The numerator over the common denominator is $(1+\rho)(1-\rho)^2(\cos t-\cos 2t)$. Use $(1-\rho)^2\ge t^2/16$ and $2\sin(3t/2)\sin(t/2)\ge3t^2/8$, while the two denominators are at most $2t^2$ and $5t^2$. Since all differences have the same sign, (7) gives for almost every $z$
$$
 \begin{aligned}
 c\,\lambda_i([t/2,t],tz)
   &\le T(t,tz)-T(2t,tz)\\
   &\le A_t(z)+ C U\|z_O\|_\infty^2.                              \tag{10}
 \end{aligned}
$$
For the second inequality turn off the opposite-sign coordinates in the first term one at a time. Equation (8) costs at most $C U\|z_O\|_\infty^2$ because the time frequency is $t$. In the subtracted term their removal only enlarges the difference. Increasing the remaining transverse coordinates in absolute value from $t|z_j|$ to $2t|z_j|$ enlarges it further. This proves (10) with **no logarithmic loss** from integration over a neighborhood of zero frequency.

Let $D_i(t)$ be the average of $A_t$ over the same-sign spatial coordinates in $[-1,1]^{3-r}$, with its value used if there are none. It is nonnegative, satisfies (9), and $D_i(t)\to0$ as $t\downarrow0$ by bounded convergence along each ray and monotonicity. Integrate (10) over $\|z_O\|_\infty\le\eta$ and the other coordinates in $[-1,1]$. The inequality $\sinh(y/2)\le C t$ on the band converts $\lambda_i$ back to $\gamma_i$. The cone precludes any folding on this band. Thus
$$
 \boxed{\displaystyle
 \nu_i\{t/2<bE\le t,\ \|\mathbf p_O\|_\infty\le\eta E\}
           \le C t^4\eta^r\,[D_i(t)+U\eta^2],
 \qquad
           \sum_{l\ge0}D_i(2^{-l}t)\le C U .}                      \tag{11}
$$
This is uniform over readings. At most $C/\varepsilon$ dyadic scales can have $D_i>\varepsilon U$ for $U>0$. Which scales these are may depend on the reading. Summing from $t=bv$ down by halves and taking $v\downarrow0$ gives (3). Starting at $t=1$, taking $\eta=t^\delta$ on each dyadic annulus and multiplying by $(t/2)^{-4-r\delta}$ gives (4).

### A bound before integration over momentum

One can also keep the physical momentum set arbitrary. For $0<bv\le1$ put
$$
 L_i=\lim_{s\downarrow0}T_0(s\mathbf1_J),\qquad
 \varepsilon_i(v)=L_i-T_0(2bv\mathbf1_J).
$$
Monotonicity gives $0\le\varepsilon_i(v)\to0$ for each extraction. For any Borel $A$,
$$
 \boxed{\displaystyle
 \int_{\substack{0<E\le v,\ \mathbf p\in A\\
          \|\mathbf p_O\|_\infty\le\eta E}}
             \frac{d\nu_i}{E}
        \le C a^4 |A|\,[\varepsilon_i(v)+U\eta^2].}               \tag{12}
$$
When all signs are negative, the angular condition and the $U\eta^2$ term can both be omitted. In this case the entire low-energy inverse-weighted projection has an essential density bound tending to zero, including on arbitrarily small momentum sets.

Indeed fix almost any transverse $q_{\hat i}$ and use $t_l=2^{-l}bv$. In (10) take $z=q_{\hat i}/t_l$ and keep the same-sign transverse frequencies fixed in the subtracted term. For the dyadic bands that can contribute the cone requires $\|q_{\hat i}\|_\infty\le t_l$, and the angular restriction requires $\|q_O\|_\infty\le\eta t_l$. Their contributions to the disintegrated mass are bounded by a constant times
$$
 T_0(t_l,q_{J\setminus\{i\}})-T_0(2t_l,q_{J\setminus\{i\}})
                  + C U\|q_O\|_\infty^2/t_l^2.
$$
The first differences are nonnegative and telescope to at most $\varepsilon_i(v)$, since $T_0(q_J)\le L_i$ for $q_J\ne0$ by monotonicity and continuity away from zero. The last terms sum to at most $C U\eta^2$ by geometric growth up to the last admissible index, or vanish when $q_O=0$. Throughout the band $1/E\le C b/\sinh(bE/2)$ and no momentum is folded. Integrating over the spatial angles gives (12).

The estimates concern bounded local signals in ordinary Wilson limits under the stated analytic inputs. They use no additional gauge sectors or auxiliary fields. The angular restriction in (3) and (4) is essential to the gain proved here. There is no assertion that the full angular spectrum has a gap.


## 5. Spatial sums of unbounded physical extent

Fix time $i$ and choose any $1\le d\le3$ spatial axes. On their grid of spacing $Lb$, with $L$ a sufficiently large **absolute integer**, take an arbitrary finite sum
$$
                      G=\sum_z c_z\,\tau_{Lb z} F_z ,
                  \qquad z\in\mathbb Z^d .
$$
The bounded readings $F_z$ are initially in the **same** centered cube of side $a$. They may be different nonlinear functions at every site. Each must have zero fully even part under the four center reflections. In particular each may be odd under just one reflection, varying from site to site. The coefficients may be complex. Take all limiting pairings on a common extraction. Each finite sum is tested after the specified limits. The constants below are uniform in the number, signs and positions of the summands.

For every $v>0$ the ordinary second moment controls both quantities
$$
 \boxed{\displaystyle
     \nu_{i,G}\{0<E\le v\}\le C(av)^{4-d}\,\mathbb E|G|^2,
      \qquad
      \int_{E>0}\frac{d\nu_{i,G}}{aE}\le C\,\mathbb E|G|^2 .}     \tag{13}
$$
In three spatial dimensions this gives an inverse first moment at the endpoint of the power bound. It also bounds the sum over integer clocks $j\ge1$ of the positive-energy heat signals $\int_{E>0}e^{-jaE}d\nu_{i,G}$ by the same constant times the ordinary second moment. A slab's reflected norm can be smaller than that second moment.

**Ordinary variance.** Write $U_z=\mathbb E|F_z|^2$. For distinct sites $z,z'$ the absolute ordinary covariance of their two translates is at most
$$
            C\sqrt{U_z U_{z'}}(1+L\|z-z'\|_\infty)^{-4}.
$$
Indeed choose a largest separating axis as time. For definite parities use Cauchy–Schwarz in the transfer expansion with the common free gap, one of the two marks reflected through its facing boundary. The two positive factors before taking square roots are the axial heat pairings from (5) at $n=L\|z-z'\|_\infty$. Each costs at most $C U_z(1+n)^{-4}$ with its own second moment. The transverse phases have modulus one. Decomposing into at most fifteen parity pieces and using ordinary orthogonality costs an absolute factor. Apply the same argument to real and imaginary parts. Choose $L$ so $C\sum_{z\in\mathbb Z^3\setminus\{0\}}(1+L\|z\|_\infty)^{-4}\le1/2$. Then
$$
     \tfrac12\sum_z |c_z|^2 U_z
              \le\mathbb E|G|^2\le\tfrac32\sum_z |c_z|^2 U_z
$$
by summing the off-diagonal terms.

**Matrix density.** Let $\Gamma$ be the ordinary Gram matrix of the $F_z$ at their common center. Use the reflected pairings at that center to form the positive matrix of measures $\boldsymbol\nu$, using polarization. Equations (2) and (6) hold in matrix order with $U$ replaced by $\Gamma$ and an enlarged absolute constant. Indeed apply them to each linear combination of the centered templates. For a sum of parity pieces bound its reflected squared amplitude by fifteen times the sum of the individual squares and use orthogonality in the ordinary variance. Complexification costs at most another factor two. The individual quadratic inequalities give the matrix bounds by a countable dense set of coefficient vectors, with no factor for the number of sites.

Translation multiplies amplitudes by the phases in $w_z(\mathbf p)=c_z e^{iLb z\cdot\mathbf p}$, so the observed measure is $w^*d\boldsymbol\nu\,w$. In (13) take $v\le\pi/(Lb)$. Apply (2) on the momentum cube $[-v,v]^3$ given by the cone. Integrate the nonnegative trigonometric polynomial $w(\mathbf p)^*\Gamma w(\mathbf p)$ over a full period in the $d$ selected coordinates and the remaining $3-d$ coordinates over their actual ranges. Parseval gives the upper bound
$$
           C a^4 v\,(2\pi/(Lb))^d(2v)^{3-d}\sum_z|c_z|^2 U_z .
$$
For larger cutoffs enlarge the constant using the ordinary norm bound. For the inverse moment on $0<bE\le1$, use $1/(aE)\le C/\sinh(bE/2)$ and apply (6) on the whole angular torus. The phases $e^{iLz\cdot q}$ are distinct torus characters. Parseval again gives the claimed bound. Above this energy use $1/(aE)\le2$ and the ordinary norm bound. This proves (13).

For a single **fixed** template odd in all four directions, used at every site with arbitrary coefficients, (12) improves the power estimate to $o((av)^{4-d})$ times the ordinary variance as $v\downarrow0$, uniformly over finite sums. This uses one remainder $\varepsilon_i(v)$ for that template. No uniform little-oh over arbitrary lists of different readings is claimed.

**Zero spatial momentum.** For a single fixed template with any of the reflection signs of §1, take $d=3$ and constant coefficients on $\{0,\ldots,N-1\}^3$, zero elsewhere, with $U>0$. Write $G_N$ for this sum. At each fixed extraction,
$$
             \lim_{v\downarrow0}\limsup_{N\to\infty}
         \frac{\nu_{i,G_N}\{0<E\le v\}}{av\,\mathbb E|G_N|^2}=0.   \tag{14}
$$
In fact fix $v<\pi/(Lb)$ and $0<\eta,\xi<1$. First (13) pays $C\xi$ in these units for $E\le\xi v$. On the remaining band, momenta with $\|\mathbf p\|_\infty\le\eta\xi v$ satisfy (12), so their cost is at most $C(\varepsilon_i(v)/U+\eta^2)$. On the complement inside $[-v,v]^3$, (2) bounds the cost by a constant times the integral of the normalized polynomial square away from zero. This goes to zero as $N\to\infty$ by concentration of the product of three Fejér kernels on a single period. Send $v$ to zero and then $\xi,\eta$ to zero. The order of limits is important. No comparison to an average filling the entire regulator torus before the mesh limit is asserted.

## 6. Finite checks

Run `python3 -B scripts/wilson_odd_density.py` to reproduce the [record](data/wilson_odd_density.json). The [script](scripts/wilson_odd_density.py) checks the rational cosine kernel and the annular coefficient, then the signs and telescoping in 540 cases on a separate positive grid density. It makes no numerical measurement of the Wilson spectrum.
