# A periodic short slab and a further increase of the box size

Research draft · [Two-clock comparison](WILSON_GROWING_BOX_GAP.md) · [Vacuum estimate](WILSON_PERIODIC_PRESSURE.md) · [Tests](scripts/wilson_growing_box_gap.py)

[The next comparison](WILSON_SHELL_GAP.md) improves this range by retaining cancellation in the nonlinear terms. The argument below is a separate route that needs only an absolute error estimate in the short slab.

**Claim for review.** Keep the conventions and analytic inputs of the growing-box calculation. On even cubes in the additional range
$$
 b^{2/5}\le N\le b^{5/12}
 \quad\text{we obtain}\quad
 -\log(1-q)\le\widetilde O(N b^{7/12}).                            \tag{S1}
$$
Here $q$ is the second eigenvalue of the ordinary gauge-projected isotropic SU(2) transfer normalized by its vacuum. No center sector is removed. This argument replaces the open short-slab estimate and improves a long-slab cross term. Its conclusions depend on the new estimates below in addition to the stated companion inputs. The earlier $2/5$ calculation can be read independently.

Take
$$
 m=\lfloor b^{1/4}\rfloor,\quad k=4\lceil b^{5/12}/4\rceil,\quad
 \sigma=b^{-1/4}\ell^{50},\qquad \ell=\log(2+b).
$$
The log allowance is now $\widetilde O(E')$ with $E'=N b^{7/12}$. A surface cost $mV/N$ from the earlier proof would exceed it. Instead keep the spatial torus throughout and use only spatial Fourier modes above $\sigma$ in the short Gaussian integral.

## 1. The longer comparison

The proof of [the pressure estimate](WILSON_PERIODIC_PRESSURE.md) works unchanged up to $N=b^{5/12}$. Its only relevant upper-size requirements are the rectangle cutoff, $N\ell^C/\sqrt b=o(1)$ for each fixed $C$, and polynomial dimension. The contraction in its §3 also needs $Nb^{-1/6}$ to grow polynomially. The accumulated pressure error $kV(N^{-2}+b^{-2/3})$ is $O(E')$.

In [§§4–6 of the longer comparison](WILSON_GROWING_BOX_GAP.md#4-one-long-path-between-arbitrary-winding-signs) the endpoint rotation and the change from $L_m$ to $L_k$ cost $\widetilde O(V[\sqrt m/N+m/N^2+1/m])$. The background kinetic cost $bV/(N^2 k)$ is $O(E')$, and the pinned chart requires $k^2/V=O(1)$ and $k\ge N$ up to rounding. All these conditions hold. The two estimates that used $V\sqrt k/N$ in (8) need refinement.

For the Gaussian mean $\bar z$ of that proof,
$$
 \sum_t\|(\mathcal D\bar z)_t\|_2\le \widetilde O(\sqrt V).           \tag{S2}
$$
The sum includes all magnetic layers and electric intervals. In each transverse spatial mode of frequency $s>0$, the mean from the first endpoint is multiplied at time $t$ by $\sinh((k-t)\omega)/\sinh(k\omega)$. Both this coefficient times $s$ and its first time difference have magnitude at most $C/(1+t)$, uniformly in $s$. For $k\omega\le1$ use $s\le C/k$ and the mean value theorem. Otherwise use the two exponentials and $\omega\asymp s$ on the bounded spectral interval. Reverse time for the other endpoint. Spatial zero interpolates linearly. In each longitudinal mode the electric difference is constant in time by stationarity in the interior spatial field. Its squared price is bounded by the competitor that interpolates linearly with zero time links, including the regulator. Summing the layer norms now proves (S2) by Parseval and the harmonic sum. These are properties of the unrestricted minimizing mean, which lies in the chosen slice since the gradient penalty selects it.

The spatial reference chord on one layer has norm $\widetilde O(\sqrt V/N)$, and so does $B_A\bar z$ there, also on the electric layers. Thus (S2) changes both costs to $\widetilde O(V/N)$. The electric background still uses summation by parts. All other losses in (8)–(10) fit $\widetilde O(E')$. This supplies the longer lower bound in (2) of the two-clock comparison.

## 2. A periodic tube for the upper bound

Use the rectangle event throughout a periodic spatial slab of length $m$. Mark seam-crossing rectangles too, splitting full sides. The same disjoint-slab power argument gives norm at most $b^{-10}$ for the omitted operator. On the retained slab there is a gauge with residuals bounded by $\ell^4$ for sufficiently large $b$ relative to **one constant spatial reference** with closing signs, and identity reference time links.

Here are details to account for the open time direction. Fold the time path back and forth by reflection to cover $[0,N]$. An extended time rectangle reduces by retracing its two time segments to one in the original slab of no greater time length. Use the spatial reference from the initial corner on every layer. At the two lifts of this corner in time transport the seed along its time path and repeat that seed at all the spatial lifts on the same time face. The vertical corner slopes vanish. The top spatial slopes are $O(\ell/\sqrt b)$ by the marked full spatial length versus folded time rectangle. All other steps of the relative interpolation in [the pressure proof, §2](WILSON_PERIODIC_PRESSURE.md#2-a-gauge-near-a-constant-background) now apply. Opposite spatial faces agree. Restrict back to the original slab.

Sum over the eight seam choices and polynomially many rounded backgrounds as in the pressure proof. For each choice center signs can be removed on the entire slab, **including both fixed endpoints**, by the same change of variables on every layer. Their effect on the endpoint prices is handled in §4. Write $A$ for the resulting constant background logs, and use scaled deviations $z$.

Let $Q$ now retain the spatial frequencies with $\max_i|p_i|>\sigma$ on **every** layer, also on time links. Write $r=V-\operatorname{rank}Q$ on one site layer, $v'=V-r$. Thus $r=O(V\sigma^3)$. Let $D_c$ be the gradient on all slab sites, including both ends. Let $P_c$ project onto its high gradients and $\Delta_c=D_c^*D_c$. The full orbit average of the enlarged tube indicator times $e^{-\|P_c z^g\|^2/2}$ is at least
$$
 H^{-(m+1)V}(2\pi)^{3(m+1)v'/2}
    (\det_Q\Delta_c)^{-3/2}\exp[-\widetilde O(mV/N^2+mr)].          \tag{S3}
$$
This follows by the proof of (2) of the pressure note, with the following scale checks. The time heat kernel now has Neumann endpoints, so the first and second difference row sums follow by even reflection of site functions, with the corresponding odd extension on edges. The high gap is at least $c\sigma^2$. The inverse times divergence has sup norm $O(\ell^4/\sigma)$ by the three spatial Fourier projections and heat splitting. The contraction may be taken on a site ball of radius $\ell^{12}/\sigma$, since $\ell^{24}/(\sigma^2\sqrt b)=o(1)$ and $\ell^{12}/(\sigma N)=o(1)$. The gradient of the solution is polylogarithmic by the gradient projection estimate. High Gaussian variances are bounded by the spatial inverse sum $V^{-1}\sum_{p\ne0}1/\Lambda(p)$, with time eigenvectors summed by completeness. The skew-color cancellation is unchanged. Low coordinates cost $\widetilde O(mr)$ by restricting each to size $b^{-10}$.

Insert the orbit weight divided by (S3). After changing the free links by the gauges only the two endpoint gauge integrals remain. Enlarge the integral within the tube. The high quadratic action retained is
$$
 \frac12\|(\mathcal D+B_A)Qz\|'^2+\frac12\|P_c z\|^2.              \tag{S4}
$$
Indeed $B_A$ and the curl commute with the spatial projection. The background face is constant in space. Drop the low quadratic norm and bound the cubic and higher errors absolutely by $\widetilde O(mV/\sqrt b)$ using the expansion in §4 of the pressure proof. Integrating all free low coefficients in the tube costs at most $\widetilde O(mr)$ in log. No constraint is needed on the low endpoint variables other than the tube.

## 3. The high quadratic integral at fixed endpoints

Compare (S4) with its value at $B_A=0$ **after integrating the interior spatial links and all temporal links**, with high spatial endpoint values fixed. These are finite-dimensional Gaussian integrals. We claim their ratio is at most
$$
 \exp\!\left[\widetilde O\left(
     \frac{mV}{N^2}+\frac{V\sqrt m}{N}+\frac{V}{N^2\sigma^2}
                  \right)\right].                                 \tag{S5}
$$
Here the denominator is the ordinary quadratic integral. This comparison allows the endpoint values to depend on the endpoint gauges.

First, on all high fields with endpoints free, the ordinary form is coercive in each spatial mode of frequency $s=\sqrt{\Lambda(p)}$ with lower bound $c s^2$ in squared norm. The transverse direction has magnetic energy at least $s^2/2$ times its squared norm before the common action factor. In the longitudinal coordinates $a_t,B_t$ the electric map is $La=\partial a-sB$ (writing $L$ on the pair). Its kernel is the exact gradient space. On its orthogonal complement $LL^*=\partial\partial^*+s^2 I$ has lower bound $s^2$, and the projection penalty handles its kernel in the domain. This proves coercivity, including for a variation with endpoints fixed to zero. For the precision $M_0$ of the free variables, $\operatorname{tr} M_0^{-1}\le C mV$ by summing $1/s^2$.

Let $z_0$ minimize the ordinary form at the given high endpoints. Its ordinary squared energy is $\widetilde O(V)$ by the zero-interior trial. In addition
$$
                   \|z_0\|^2\le \widetilde O(mV).                  \tag{S6}
$$
To prove this for a single mode use a trial near each endpoint of energy at most $Cs$ times the squared boundary amplitude. Take $j=\max(2,\lceil 1/s\rceil)$, which is below $m/2$ for large $b$ because $m\sigma\to\infty$. For $s\ge 1/2$, simply set the interior and time links to zero. The total squared price of one unit endpoint is at most $1+s^2+1$, hence $O(s)$ on this bounded interval. At smaller $s$ a transverse endpoint tapers linearly to zero in $j$ ticks. For a unit longitudinal endpoint use
$$
 a_t=(1-t/j)(1-3t/(j-1))\quad(0\le t\le j),\qquad
 B_t=s\sum_{i=0}^t a_i .
$$
Set $a_t=0$ thereafter. The sum of the $a_i$ is zero, hence this field is supported at the end and is orthogonal to every spacetime gradient by summation by parts. Its electric squared norm is at most $C(j^{-1}+s^4j^3)\le Cs$ since $s$ is bounded. Reflect with the time link sign reversed at the other end. Apply coercivity to the minimizing path to bound its squared norm by $C/s$ times the two endpoint squares. Summing yields (S6).

On variations with zero endpoint values the normalized quadratic perturbation has operator norm $O(1/(N\sigma))$, squared Hilbert–Schmidt norm $O(mV/N^2)$ and trace $O(mV/N^2)$ by the same skew-color argument as in the pressure proof. Thus the determinant cost fits (S5). The change evaluated at $z_0$ is bounded by $\widetilde O(V\sqrt m/N+mV/N^2)$. On an interior variation $X$ of unit ordinary energy the new linear term is bounded by
$\widetilde O(\sqrt{mV}/N+\sqrt V/(N\sigma))$
using $\|\mathcal D X\|'\le C$ and $\|X\|\le C/\sigma$. Completing its square with the perturbed precision costs at most a constant times the square of this bound. This proves (S5).

## 4. Endpoint gauges and the diagonal prices

On a fixed endpoint orbit let $a(g)$ denote the scaled log residual in the chosen background, after the common seam change. Put $P_s=d\Delta^{-1}Qd^*$, the spatial high gradient projection. On the tube, the pushforward of endpoint gauge Haar by $g\mapsto P_s a(g)$ is bounded in density on the high gradient space by
$$
 H^{-v'}(\det_Q\Delta)^{-3/2}
       \exp[\widetilde O(V/m+V/N+r+m^3)].                          \tag{S7}
$$

To prove this pick one gauge in the tube. Relative to it each other admissible gauge has adjacent values differing by $C/N$ since the actual links, including the background, are that close to identity. Cover these relative maps by sup balls of radius $C/m$, with $\widetilde O(m^3)$ log count. Sample on a grid of spacing comparable to $N/m$ and record a $1/m$ net value in the three-sphere at each grid vertex. Maps with the same record are close by their edge bound. Center each nonempty chart on an admissible representative. In that chart write the remaining gauge as $\exp(h)$ at each site. Then $\|h\|_\infty\le C/m$ and $\|dh\|_\infty\le C/N$. Both constraints hold on straight segments between log parameters with these bounds.

Use orthonormal coordinates on high and low site functions and fix the low ones. Relative to $\sqrt b\,d$ on high variations $\eta$, the derivative before the common scaling has per-link error bounded by
$$
 C m^{-1}|d\eta|+C N^{-1}(|\eta_i|+|\eta_j|).
$$
Indeed the derivative in the shared site variable vanishes when both the link log and the site difference vanish. The derivative in the difference variable has error $O(\|h\|_\infty+1/N)$ by smoothness. Projection and normalization by the high gradient give error norm $O(1/m+1/(N\sigma))=o(1)$. Integration on the straight segment proves injectivity at fixed low coordinates. For the determinant use the trace norm estimate $\widetilde O(V/m+V/N)$. The first type of error is bounded directly by rank times norm. The second has squared Hilbert–Schmidt norm $O(V/N^2)$ by the spatial inverse sum, then use Cauchy–Schwarz in dimension $O(V)$. Haar density in these log coordinates is bounded above by $(2\pi^2)^{-V}$. The low coordinates have at most polynomial radius and dimension $3r$. The high derivative volume is $b^{3v'/2}(\det_Q\Delta)^{3/2}$ before errors. This proves (S7).

**Comparing two prices without charging a large constant field.** For the scaled high endpoint $Qa$ we must replace its ordinary price by that of the canonical residual $u$ used in the growing-box proof. The full price of $a$ exceeds the high price by at most $\widetilde O(\sigma V)$ because $L_m(s)\le Cs$. Take its ordinary equal-end minimizer $z_t$ with time links zero. Its sup norm is polylogarithmic on each layer. The gradient part is constant with polylog norm by the torus gradient projector estimate. The transverse part interpolates by the scalar lattice harmonic equation in each component, with the spatial mean interpolated linearly.

Apply the actual time-independent endpoint gauge transformation to the whole path $\exp(A+z_t/\sqrt b)$, together with the common flat seam signs needed to restore the canonical convention. Take log residuals in the canonical constant background. The endpoint residual is $u$. The residual stays polylogarithmic in scaled units since on other layers the links differ by $\widetilde O(1/\sqrt b)$ from the endpoint by bi-invariance. All Wilson face chords on the path are unchanged. For **either** frame the difference between the scaled imaginary magnetic face and the ordinary residual curl is $\widetilde O(1/N)$, since the constant reference curvature is $\widetilde O(1/N)$ in scaled units, and (3) of the pressure note bounds the other terms. The same comparison applies to the scaled chord length by taking norms, as the real part correction is $\widetilde O(1/\sqrt b)$. The time faces have the identical estimate. Thus the vectors of ordinary action-coordinate lengths before and after the change differ by $\widetilde O(\sqrt{mV}/N)$ in norm. The first has norm $\widetilde O(\sqrt V)$ by the zero-interior trial. Minimality in the second frame proves
$$
 (u,L_m u)\le (Qa,L_m Qa)
       +\widetilde O\big(V[\sigma+\sqrt m/N+m/N^2]\big).           \tag{S8}
$$
Using the group action on the whole path avoids a term proportional to $\sqrt b/N^2$ per face. Individual winding signs influence only the choice of frame. The seam multiplication is a common change of coordinates on a test path in this price comparison.

## 5. Normalizations and final range

In the ordinary high Gaussian integral obtained after (S5), separate each spatial field into transverse and gradient parts. The projection penalty is independent of the transverse components. Integrate the transverse interiors as in (3) of the companion periodic note, dropping the nonnegative endpoint difference price. Apply (S8) at both ends. All remaining dependence on endpoint gauges is through the high spatial gradients, so (S7) applies twice. Extend their integrals to full Euclidean gradient space.

For clarity, write the high gradients as $dh_t$ on $m+1$ layers. The volume factor is $(\det_Q\Delta)^{3(m+1)/2}$. Set $B_t=h_{t+1}-h_t+\eta_t$ on the high time links. There is no spatial constant mode. At fixed $\eta$, the projected penalty integrates over $h$ to $(2\pi)^{3(m+1)v'/2}(\det_Q\Delta_c)^{-3/2}$, since $D_c h$ runs over the entire high gradient space. This cancels the corresponding factors of (S3). The electric action in $\eta$ gives $(2\pi)^{3mv'/2}(\det_Q\Delta)^{-3m/2}$. Combining with (S7) leaves $(\det_Q\Delta)^{-3/2}$. Of the powers of $H$, the kinetic normalization contributes $me$, free Haar contributes $-[(m-1)e+mV]$, inverse orbit contributes $(m+1)V$ and the endpoints contribute $-2v'$. The sum is $e-V+2r$. The remaining $2\pi$ powers match the transverse kernel with an $O(mr)$ log discrepancy from the omitted spatial frequencies.

Restore the deleted factors in the linear product $\mathcal B_m$. Each of the $O(r)$ missing scalar frequencies costs at most $O(m+\ell)$ in log by the bounded spectrum. On the retained high spatial modes adding the scalar mass costs $O(V/m^2)$ using the inverse sum. The high spatial gradient zero-curl factors cancel the corresponding powers of $2\pi m$. The resulting good upper kernel is bounded by
$$
 \lambda^{-m}\mathcal B_m f(x)f(y)
 \exp\!\left[\widetilde O\!\left(
 \frac{mV}{\sqrt b}+mr+\frac{mV}{N^2}+
 \frac{V\sqrt m}{N}+\frac{V}{N^2\sigma^2}
 +\frac Vm +m^3+V\sigma\right)\right].
$$
Every term is $\widetilde O(E')$ for the stated range. In particular $mV/\sqrt b=O(N^3 b^{-1/4})$, $V\sigma=\widetilde O(N^3b^{-1/4})$, and $V/(N^2\sigma^2)=O(N b^{1/2})$. This proves the needed short upper estimate. Together with §1 it gives both comparisons (2) in the growing-box proof. Its §8 then yields (S1).

**Scope.** This remains a shrinking-physical-box result. The two losses $V/m$ and $mV/\sqrt b$ balance at $m\asymp b^{1/4}$. At $N=b^{5/12}$ they are both of order $b$ even before logarithms. The bound implies divergence in physical units for fixed exponents strictly below $5/12$ in the covered range, with the same clock assumption as the earlier proof. It cannot reach the exponential-in-$b$ spatial sizes required by the neutral continuum criterion. The finite tests check the exponent arithmetic, the longitudinal trial, and Gaussian determinant identities. The analytic comparisons are unformalized.
