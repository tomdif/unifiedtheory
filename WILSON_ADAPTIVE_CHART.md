# A lower comparison with a nonuniform gauge chart

Research draft · [Large-volume comparison](WILSON_LARGE_VOLUME_GAP.md) · [Earlier pinned chart](WILSON_GROWING_BOX_GAP.md#5-a-gauge-chart-for-the-long-bridge) · [Checks](scripts/wilson_large_volume.py)

The aim is to pay for large boundary fields only near the links on which they occur. This permits a bridge of almost $\sqrt b$ ticks even when the spatial volume is exponential in $b$. This argument uses the linear integral and Gaussian estimates in [the companion periodic proof, §§2–3](../yang_mills_mass_gap/circle/plaquette_gap_20261211/periodic.md). It does not assume the desired lower comparison.

## 1. Setting and claim

Use the ordinary isotropic SU(2) Wilson transfer $T$ with plaquette action $b(1-\operatorname{Tr}U_p/2)$, probability Haar, and electric kernels divided by $z_b$. Write $H=2\pi^2 b^{3/2}$, so $z_b=H^{-1}(2\pi)^{3/2}(1+O(b^{-1}))$. Put
$$
 \ell=\log(2+b),\quad R=\lfloor\sqrt b/\ell^{40}\rfloor,\quad
 N\ge 2R,\quad V=N^3,\quad m=R .
$$
The spatial graph is a periodic $N^3$ cube. Tildes allow fixed powers of $\ell$, with constants independent of $N$. Let $u,v$ be scaled principal link logs in some gauges of the endpoints $x,y$. Suppose
$$
             \|u\|_4^4+\|v\|_4^4\le C V\ell^{C_0}.                 \tag{1}
$$
Here $C_0$ is any fixed constant. With $L_m,\mathcal B_m$ as in [the two-time comparison](WILSON_GROWING_BOX_GAP.md#2-the-two-time-scales), we obtain
$$
 T^m(x,y)\ge \mathcal B_m
 \exp[-(u,L_m u)/2-(v,L_m v)/2-\widetilde O(V/\sqrt b)].         \tag{2}
$$
There is no hypothesis of small individual physical endpoint links. All changes to endpoints in the proof are undone in the estimate of the integrand.

## 2. Gaussian and envelope

Clip $u,v$ radially at $R$ to $u_*,v_*$. Each resulting difference has squared norm $\widetilde O(V/R^2)$ by (1). Let $D_0$ be the spacetime gradient from interior sites with zero boundary values, $\Delta_0=D_0^*D_0$ and $\mathcal L=\ker D_0^*$ on free links. Denote spacetime curl by $\mathcal D$ with the endpoints included. Use the Gaussian on $\mathcal L$ with action
$$
 S_+(z)=\tfrac12\|\mathcal D z\|'^2+
           \tfrac{1}{2m^3}\|\textstyle\sum_t B_t\|^2 ,
$$
where $B_t$ are time links and primes halve magnetic endpoint weights. At linear volume $\det(\Delta_0)^{3/2}$ on the slice, the normalized integral is bounded below by
$$
 \mathcal B_m\exp[-(u_*,L_m u_*)/2-(v_*,L_m v_*)/2
                   -\|u_*-v_*\|^2/(2m)-O(mV/b)] .
$$
This is precisely the companion identity (6) and its lower bound. The log cost of the difference price and replacing both diagonal prices by the original ones is $\widetilde O(V/R)$ by $\|L_m\|\le C$ and (1).

Write $\bar z$ for the mean and $Y$ for the centered Gaussian. The estimates needed below are
$$
 \|\bar z\|_\infty\le C R\ell,\qquad
 \sup_t \|\bar z_t\|_4^4\le\widetilde O(V),\qquad
 \sum_t\|(\mathcal D\bar z)_t\|_2\le\widetilde O(\sqrt V).          \tag{3}
$$
Both kinds of links are included. For the first two estimates add the interior divergence penalty as in the companion proof. Spatial components interpolate harmonically with contraction in each spatial norm. On time links the sum of absolute convolution coefficients against either endpoint is $O(\log(2m))$ by integrating one spatial heat difference against the time Neumann kernel with lifted constant mode. For the last estimate use [the layer sum (S2)](WILSON_PERIODIC_SLAB.md#1-the-longer-comparison). It only needs the two endpoint Euclidean norms to be $\widetilde O(\sqrt V)$. In transverse frequency $s$ the curl and time-difference multipliers of the first endpoint are bounded by $C/(1+t)$, and in the reversed order for the other endpoint. The longitudinal electric difference is constant by stationarity of the interior spatial links in the unrestricted minimum of $S_+$. The minimum lies on the slice after a gradient shift. Linear interpolation with zero time links bounds that longitudinal squared energy by $C(\|u_*\|^2+\|v_*\|^2)/m$. This proves the sum estimate without any factor growing as a power of $m$.

The centered variances are uniformly bounded by the inverse frequency sum and the zero-spatial-mode bound $O(m^2/V)$. Restrict $Y$ to the symmetric coordinate box of radius $\ell$. Its probability is at least $\exp[-CmV e^{-c\ell^2}]$ by the Gaussian rectangle argument of the companion proof. A union bound over the spatial torus would be insufficient. Sign changes and permutations of the three colors preserve the restricted law.

## 3. Choosing the sites fixed in the chart

At each free link set
$$
       r_e=C_2(|\bar z_e|+\ell+1)/\sqrt b .
$$
Choose $C_2$ to cover the centered cutoff and the bounded extra gradients below. Then $\max r_e=o(1)$ and $\sum_e(r_e^2+r_e^4)\le\widetilde O(mV/b)$ by (3). More precisely $\sum_e r_e^4\le\widetilde O(mV/b^2)$. These radii are fixed by the endpoints before drawing the Gaussian.

At each interior site $i$ put $w_i=\sum_{e\ni i}r_e^2$. Tile the interior site domain initially by four-dimensional cells of side comparable to $m$ (one interval of $m-1$ interior time sites). Divide each spatial period into intervals between $m$ and $2m$ sites. Recursively split each cell whose total weight exceeds a small fixed $\epsilon$ by halving every nonsingleton interval as evenly as possible. Bounded aspect ratios persist and singletons have weight below $\epsilon$ for large $b$. Pin one site in each final cell. The pin count obeys
$$
 p\le C\big(mV/m^4+\epsilon^{-1}\ell\sum_i w_i\big)
                       \le\widetilde O(mV/b).                    \tag{4}
$$
Indeed each depth has at most $\sum w_i/\epsilon$ split cells, at most 16 children per split and there are $O(\ell)$ depths. A pin fixes a gauge parameter only. Its corresponding integration coordinate is retained.

On any such cell $Q$, with a function vanishing at its pin,
$$
 \max_{i\in Q}|h_i|^2\le C\sum_{e\subset Q}|dh_e|^2 .              \tag{5}
$$
This is the uniform resistance bound from the open cosine basis. At comparable side $L$ each squared basis element is at most $C/L^4$ and the nonconstant inverse eigenvalues sum to $O(L^4)$. Apply Cauchy–Schwarz to the difference from the pin, also for vector fields. Hence for the gradient $D_F$ with only unpinned columns,
$$
 \sum_i w_i |h_i|^2\le C\epsilon\|D_F h\|^2,\qquad
                 ((D_F^*D_F)^{-1})_{ii}\le C .                   \tag{6}
$$
This replaces a global estimate using the largest link radius.

## 4. Injectivity and volume

For each pin coordinate $\xi$ in a unit cube centered at zero per color, let $h_\xi$ be its harmonic extension with zero end values, harmonic at all unpinned sites. Its sup norm is bounded. Use the representatives
$$
      \exp((z+D_0 h_\xi)/\sqrt b),\qquad z=\bar z+Y\in\mathcal L ,
$$
on free links followed by arbitrary unpinned site gauges. The slice and harmonic columns are perpendicular to $D_F$. At zero log the combined unscaled volume of these columns and the site gradients is $\det(\Delta_0)^{3/2}$. This follows by the unit triangular replacement of site variables by the harmonic extension plus the arbitrary unpinned variables. Endpoint spatial links do not enter these chart coordinates.

If a gauge $g$ relates two such representatives with pins and ends fixed, its neighboring values differ by at most $2r_e$ in chord. Apply (5) to the quaternion $g-1$ inside each cell to get $\|g-1\|_\infty\le C\sqrt\epsilon$. Its logarithm $h$ therefore exists and vanishes on pins and ends. The change of free link logs equals $\pm D_Fh$ plus a remainder bounded on edge $ij$ by
$$
 C\big(\sqrt\epsilon\, |h_i-h_j|+r_e(|h_i|+|h_j|)\big).
$$
Use the smooth product logarithm, expanding first in the difference of the gauge logs, then in the shared gauge value, whose effect at zero difference is conjugation. By (6) the error norm is at most $C\sqrt\epsilon\|D_Fh\|$. Fix $\epsilon$ so this factor is below $1/2$. Orthogonality of the representative difference to $D_F$ forces $h=0$. The remaining linear coordinates are unique too.

For the volume, normalize the site columns by $M^{-1/2}$ with $M=D_F^*D_F$. Their unscaled derivative in log coordinates is $D_F+J$ at identity gauges. Haar invariance gives the same volume calculation elsewhere. The blocks of $J$ at the two sites of edge $e$ are $O(r_e)$, with first-order blocks skew in color and remainder $O(r_e^2)$ by the commutator formula. After orthogonal projection the relative matrix is $I+K$ with
$$
 K=M^{-1/2}D_F^* J M^{-1/2},\quad
 \|K\|\le C\sqrt\epsilon,\quad \|K\|_{\rm HS}^2\le C\sum_e r_e^2.
$$
Use respectively the weighted and diagonal bounds in (6). The first-order trace is zero. For the remainder, the same diagonal bound gives squared Hilbert–Schmidt norm at most $C\sum_e r_e^4$. Its trace is at most $C(mV\sum_e r_e^4)^{1/2}=\widetilde O(mV/b)$. The log determinant series now costs $\widetilde O(mV/b)$. Link Haar corrections cost $O(\sum_e r_e^2)$. The missing $p$ gauge columns cost $p\log H$ in log relative to unrestricted site normalization. Their pin variables have unit volume in scaled coordinates. All costs are $\widetilde O(mV/b)$ by (4).

## 5. The action on the chart

First use the clipped endpoints. Write $Z=z+D_0 h_\xi$ including these fixed endpoints. The ordinary curl is unchanged. The scaled imaginary plaquette expansion at zero has linear term $\mathcal D Z$ and quadratic term $b^{-1/2} C(Z,Z)$, with $C$ a sum of ordered cross products. Taylor expansion of the price through degree three on the small chart gives
$$
 S_{\rm Wilson}-S_+(z)\le b^{-1/2}\langle\mathcal D Z,C(Z,Z)\rangle'
                      +C b^{-1}\sum_e |Z_e|^4 .
$$
The omitted regulator has favorable sign. Take expectation under the restricted Gaussian and independent uniform pin coordinates. Only the pure mean remains in the cubic because sign changes of each color preserve the centered variables and the triple products involve distinct colors. By (3) its magnitude after scaling is at most
$$
 C b^{-1/2}\left(\sum_t\|(\mathcal D\bar z)_t\|_2\right)
                       \sup_t\|\bar z_t\|_4^2
                  \le\widetilde O(V/\sqrt b),
$$
with neighboring layers included for electric faces. The fourth-power term costs $\widetilde O(mV/b)$ pointwise.

Restore the original endpoints. The squared change in scaled face chords is $\widetilde O(V/R^2)$ by the endpoint clipping bound and telescoping products. The old sum of squared scaled chords on those end layers is $\widetilde O(V)$ by (3), the centered cutoff and the bounded pin gradient. Cauchy–Schwarz therefore costs $\widetilde O(V/R)$ in the action, uniformly on the chart. Jensen applied to the normalized chart integral, together with §§2–4, proves (2).

This argument is analytic. The finite checks of the adaptive partition and its weighted inequality illustrate the mechanism. They do not prove the change of variables for the Wilson operator.
