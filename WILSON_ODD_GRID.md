# From a local Wilson estimate to a whole spatial grid

[Progress](WILSON_MASS_GAP_PROGRESS.md) · [Local input](WILSON_SPECTRAL_UPPER.md) · [Four-trace reduction](WILSON_STRAIGHT_SEGMENTS.md#7-a-norm-bound-when-only-very-short-and-very-long-components-occur) · [Continuum density estimates](WILSON_ODD_DENSITY.md) · [Checks](scripts/wilson_odd_grid.py)

A low-energy bound for one sparse reading need not survive a sum over a large volume. Here is a finite-regulator case in which it does. The essential hypothesis is a negative reflection sign along every spatial direction used to repeat the readings. The number of terms may grow like the number of sites. No continuum reconstruction or pressure assumption is used in the passage from local to collective.

## 1. A finite transfer inequality

Use the ordinary stationary isotropic $SU(2)$ Wilson cylinder with periodic space. Write $P$ for the physical Perron Markov operator, $\pi$ for the cut law and $\Pi_\theta$ for the projection to $P\ge e^{-\theta}$ in lattice units. Choose $r\in\{1,2,3\}$ spatial axes and an even integer $d\ge2$ with each corresponding period at least $4d$. Along each chosen axis take any set of integer centers with pairwise cyclic distance at least $4d$. The sets need not be uniformly spaced or divide the periods.

Take a Cartesian product of these center sets, allowing zero readings to omit any combination. For each center $z$, take a square-integrable physical cut reading $F_z$ supported strictly within $(-d/2,d/2)$ in each chosen direction **before** translation, with
$$
                 \theta_i F_z=-F_z
$$
for reflection about zero in each chosen direction, including link reversals. The readings may differ. Define $F=\sum_z\tau_z F_z$. The signs give zero ordinary means. Suppose at a local cutoff $\eta>0$ each satisfies
$$
                \|\Pi_\eta F_z\|_\pi^2\le\epsilon\|F_z\|_\pi^2 .
$$
Then for any $\theta\ge0$ and positive integer $J$,
$$
 \boxed{\displaystyle
 \|\Pi_\theta F\|_\pi^2\le
   3^r e^{J\theta}\left[\epsilon+
            \frac1J\left(1+\frac{2}{e^\eta-1}\right)\right]\|F\|_\pi^2 .}  \tag{1}
$$
The same local $\epsilon$ suffices independently of the number of readings. In particular the signs are imposed on each centered template, with no sign required of the final superposition.

## 2. An ordinary variance comparison

We first prove that
$$
        2^{-r}\sum_z\|B_z\|_2^2
          \le\left\|\sum_z \tau_z B_z\right\|_2^2
          \le (3/2)^r\sum_z\|B_z\|_2^2                            \tag{2}
$$
for bounded marks satisfying the same spatial support and sign assumptions. These may also depend on finitely many successive times. Norms are ordinary stationary ones.

Use one chosen spatial direction as the clock, with period $n$ and translation $\tau_m$ by $m$ along that direction. On the space of marks at the common origin put
$$
            C_m(B,B')=\mathbb E[\overline B\,\tau_m B'] .
$$
Reflection and the common negative sign give $C_{-m}=C_m$, so the forms are Hermitian. For $d\le m\le n-d$,
$$
                 H_m=-C_m\succeq0,\qquad
                 H_m(B,B)\ \text{is convex in }m.                \tag{3}
$$
To see this, first close ordinary time on a sufficiently long periodic torus. In the spatial clock the reflected mark has row operator equal to the adjoint for the conjugated mark, by reversing the clock inside the Wilson integral. The negative sign thus gives minus a sum of squared matrix entries of the row operator with positive factors
$$
          \lambda_i^{m-d}\lambda_j^{n-m-d}
$$
and a common positive normalization. Here the $\lambda_i$ are eigenvalues of the positive spatial transfer and the row extends from $-d/2$ to $d/2$. Each factor is discretely convex in $m$ by the arithmetic-geometric mean inequality, including the limiting case of zero eigenvalues with zero gap interpreted as the identity. This proves (3). Send the ordinary time period to infinity at fixed regulator using the positive Perron limit. No diagonal clock is needed.

For every common mark $B$, summing the full periodic correlation over $m$ gives a nonnegative number by the variance of the sum of all translates. Each of the $2d-1$ omitted terms has modulus at most $C_0(B,B)$. Hence
$$
                    \sum_{m=d}^{n-d}H_m\preceq(2d-1)C_0.
$$
Fix any center $z_i$. The displacements $m$ to the other centers represented in $[0,n)$ lie in $[4d,n-4d]$ and are mutually separated by at least $4d$. Around each use the $4d-1$ integers of radius $2d-1$. These intervals are disjoint and stay in $[d,n-d]$. Convexity bounds the middle value by the average. Consequently
$$
    \sum_{z'_i\ne z_i} H_{z'_i-z_i}
             \preceq \frac{2d-1}{4d-1}C_0 \preceq\tfrac12 C_0 .   \tag{4}
$$
For different marks use $2|H_m(B,B')|\le H_m(B,B)+H_m(B',B')$. The absolute cost of all ordered off-diagonal terms is at most half the sum of diagonal norms by (4). This proves (2) in one direction. Group all marks with the same first coordinate and apply the argument to these rows. The other translations preserve oddness in that first direction. Repeat on each remaining row for the other directions. This proves (2). Truncation preserving the signs and passage in ordinary $L^2$ remove the boundedness assumption.

## 3. A positive time average

For a cut reading $U$ put $B(U)=J^{-1}\sum_{j=0}^{J-1} U(X_j)$ on the stationary path. Its signs are unchanged and
$$
   \|B(U)\|_2^2=\langle U,L_J(P)U\rangle_\pi,\qquad
   L_J(p)=J^{-2}\sum_{i,j=0}^{J-1}p^{|i-j|}.
$$
On $[0,1]$ this function lies between zero and one. Above $e^{-\theta}$ it is at least $e^{-J\theta}$. Below $e^{-\eta}$ it is at most $J^{-1}(1+2/(e^\eta-1))$ by summing the geometric series. Apply the upper bound in (2) to $B(F_z)$ and the lower bound to $F_z$. The spectral theorem yields (1).

## 4. A volume-filling family and the four-rectangle application

On the even spatial cubes of side $n\ge b$ of the [sparse estimate](WILSON_SPECTRAL_UPPER.md#1-statement), put $m=\lfloor b^{1/48}\rfloor$. Suppose each $F_z$ uses at most $s\le m^{4/5-\delta}$ prescribed links, with any fixed $\delta>0$ in the nonempty range. Take the local result at $H=128m$, $\eta=1/(128m^9)$, giving $\epsilon=\widetilde O(s^{5/2}/m^2)$. The tilde allows fixed powers of $\log(2+b)$. Take $J=m^{11}$. If $\log(1/a)/b\to\gamma>0$ and $\theta=aE_*$ for any fixed physical energy bound, $J\theta\to0$. Thus
$$
           \|\Pi_{aE_*} F\|_\pi^2
                 \le\widetilde O((1+s^{5/2})/m^2)\|F\|_\pi^2 .    \tag{5}
$$
In contrast to the local hypothesis on the number of links, the union may contain a positive fraction of the cut. This consequence uses the analytic local estimate as input.

For a concrete example in three spatial directions start with the $12$ plaquette at the origin of the plane $x_3=1$. Use its half trace and apply $\prod_{i=1}^3(I-\theta_i)$ in the three axes. This gives eight plaquettes, supported on at most 32 links inside $(-2,2)^3$. Take $d=4$ and any Cartesian grid with spacings at least 16 ticks. Translate these signed sums with arbitrary coefficients. The resulting $B$ satisfies (5) with $s=32$ for sufficiently large $b$.

Now replace each elementary plaquette in this sum by the four large rectangle product of [the recovery formula](WILSON_RECTANGLE_ALGEBRA.md), including its factor 64, and center the result $G$. The anchors need not respect any reflection symmetry. More generally allow any superposition of these products whose **target** sum equals this $B$. Equation (11) of [the straight-segment argument](WILSON_STRAIGHT_SEGMENTS.md#sums-of-the-four-trace-plaquette-constructions) gives
$$
 \|\Pi_{aE_*}G\|_\pi\le
 \left[\widetilde O(m^{-1})(1+\sqrt{\mathcal B(44,L)})
                 + e^{aE_*}\sqrt{\mathcal B(32,L)}\right]\|G\|_\pi .
$$
For fixed positive minimum physical side and fixed positive physical volume this fraction goes to zero. The conclusion concerns bounded **physical** energy. The one-tick lower bound for the four-trace product allows transfer energies of order $1/a$.

The argument has no such conclusion for an arbitrary spatial sum of scalar plaquettes. It uses the sign to make every off-diagonal form in (3) negative before estimating different marks. A scalar reading even in the separating direction lacks that sign. The [checks](scripts/wilson_odd_grid.py) test periodic packing, operator-valued covariance examples and the time filter.
