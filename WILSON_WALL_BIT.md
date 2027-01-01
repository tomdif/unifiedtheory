# A test using one fair bit on periodic Wilson lattices

22 December 2026 · [Progress](WILSON_MASS_GAP_PROGRESS.md) · [Spatial walls](WILSON_WALL_STRIP.md) · [Pressure](WILSON_PRESSURE_DYNAMICS.md) · [Finite models](scripts/wilson_wall_bit.py) · [Record](data/wilson_wall_bit.json) · [Lean comparisons](UnifiedTheory/Audit/WilsonWallBit.lean) · [Gemini data review](WILSON_WAVE11_REVIEW.md)

## 1. The estimate to prove

If arbitrarily low positive physical energies survive, two separated observations must be able to **agree almost perfectly on a fair binary question**. They can do this even after removing the spatial box interiors from the observation. The measure is the ordinary Wilson integral on a periodic rectangle. The proof below is conditional on the field and pressure assumptions in §2. The required error floor on the Wilson integrals is open.

Let $P$ be physical spatial side, $D$ ticks per physical unit, $n/D\to P$, and $t>0$ one fixed physical separation. Use all sectors of the isotropic four-dimensional $SU(2)$ Wilson action with the actual common coefficient $b$. Choose an even gap $s$ with $s/D\to t$. Use either of these records.

* For the **full cut** version take $h=0$.
* For the **wall** version take $b\asymp\log n$ in the mesh limit, and use $h\sim6\lfloor b^{1/100}\rfloor^2\log n$ and the specified spatial boxes of the [wall estimate](WILSON_WALL_STRIP.md#1-the-statement).

Set $\Delta=2s+4h$. Take the time period $T$ uniformly from multiples of $\Delta$ in $[n,2n]$, using large enough $P$ for this set to be nonempty. Write $d=(T-2s)/2$. In cyclic order there are two arcs of length $d$ with two gaps of length $s$ between them.

| First arc $[0,d]$ | Reflected arc $[d+s,2d+s]$ |
|---|---|
| Full spatial cuts at $0,d$ | Full spatial cuts at $2d+s,d+s$ in that order |
| Or wall links in $[0,h]$ and $[d-h,d]$ | Their reflections through the middle of the first gap, reversing temporal transports |

Use gauge orbits. Write $R,R'$ for the two observations with these orientations. Their common marginal is $\mu_T$. For each $T$ let
$$
  e_T=\inf_{\mu_T(A)=1/2}
        \Pr\{\mathbf1_A(R)\ne\mathbf1_A(R')\}.
$$
The same question must be asked on both sides. The event can depend on the box, coefficient, clock and cutoff. A fair bit can be encoded by a threshold on a continuously distributed observed loop. Given the complete cuts $C$ at the midpoints of the two gaps, the arcs are independent and identically distributed by reflection. Thus
$$
                e_T=2\inf_{\mu_T(A)=1/2}\mathbb E[p_A(C)(1-p_A(C))],
         \qquad p_A(C)=\Pr(R\in A\mid C).                         \tag{1}
$$

If $m_+$ is the lower edge of the **strictly positive** reconstructed spectrum, then
$$
 \boxed{\displaystyle
     \limsup_{P\to\infty}\limsup_{\rm mesh}\operatorname{avg}_{T} e_T
                      \le\frac{\arccos(e^{-t m_+})}{\pi}.}          \tag{2}
$$
An upper limit of the averaged minimum disagreement at least $\delta$, with $0<\delta<1/2$, therefore implies $m_+\ge-t^{-1}\log\cos(\pi\delta)>0$. A fixed lower bound on a fixed positive fraction of periods along a subsequence suffices. If $m_+=0$, almost every clock in this average must admit almost perfect agreement in the limit.

There is a convex upper test. Put
$$
 \Theta_T=\sup_{|v|\le1}
  \left[\mathbb E\,v(R)\cdot v(R')-|\mathbb E v(R)|^2\right],
$$
where $v$ is any measurable finite-dimensional real vector, of pointwise Euclidean norm at most one. Then
$$
 \boxed{\displaystyle
     e^{-t m_+}\le
         \liminf_{P\to\infty}\liminf_{\rm mesh}\operatorname{avg}_{T}\Theta_T
               \le 1.}                                         \tag{3}
$$
[Section 6](#6-a-diagonal-upper-bound) gives a dual criterion allowing exceptional observations in every volume. A verified average strictly below one would suffice. Both tests concern the positive spectrum of the reconstructed fields. They do not construct the fields, prove uniqueness of the vacuum or exclude unobserved lattice sectors that disappear in reconstruction.

## 2. Inputs and order of limits

Use one common extraction at the same coefficient on all time periods, refining at fixed $P$ before sending $P$ to infinity. Changing a bounded number of grid endpoints does not affect either outer average. The argument needs the following.

* **Pressure.** On the spatial cube, for a clock of physical length between $P/3$ and $2P/3$, the log trace in Perron units has upper mesh limit $O(P^2)$. This is the area estimate from [the pressure comparison, §§2–3](WILSON_PRESSURE_DYNAMICS.md#2-a-triangular-pressure-comparison) under its rectangular assumptions. In fact $p_1(x)=O(x^{-2})$ gives $c(P)=O(P^2)$ by (6), and (7) bounds the log partition on the cube by $O(P^2)$ above bulk. Shortening the other three sides to the clock length can only raise the pressure per volume. Subtracting the infinite-time cylinder pressure in place of bulk can only lower the value. Alternatively assume the log trace bound itself.
* **Fields.** Use a spatially clustering Euclidean field limit of bounded real gauge-invariant local readings and their translates on the rectangles with clock in $[P/2,3P]$. We require convergence for each fixed finite configuration of these readings through products of four, including reflections, for the varying aspect sequences used here. Require the same convergence for two independent copies, which follows by factoring moments. It suffices that products of two local readings, also on independent copies, have spatial averages converging in mean square to their means as below. This is an extra field input if only two-point convergence is available. No quantitative clustering rate is assumed.
* **Reconstruction.** Require time reflection and a nonnegative Hamiltonian $H$ with the usual reflected-pair formula. The reconstructed vectors from the readings and their real linear combinations should be dense in the real sector generating the physical Hilbert space by complexification. One may smear a fixed positive distance from the reflection plane. To remove static components use the difference of a reading and a further positive-time translate by $a>0$. The multiplier $1-e^{-aH}$ has dense range in the positive spectral subspace. We use $m_+$ only when this subspace is nonzero.
* **For the wall version** use the finite box and covariance estimates in [the wall argument, §§2–5](WILSON_WALL_STRIP.md#2-a-test-on-the-observed-walls). The full-cut proof is independent of them.

These are conditions on the intended field limit. A proof of existence and identification of a nontrivial continuum field is a separate task.

## 3. Controlling the change in the two-cut law

Let $\ell=d-2h=(T-\Delta)/2$ be the length inside the two observed strips. Use the positive symmetric transfer $K$ in Haar space and $Z_v=\operatorname{Tr}K^v$. Write $K_v(x,y)$ for the kernel of $K^v$. The law of the two inner cuts at the ends of this interval is
$$
 \pi(dx\,dy)=\frac{K_\ell(x,y)K_{T-\ell}(x,y)}{Z_T}\,dx\,dy .
$$
Under the auxiliary ring of time $2\ell=T-\Delta$, the cuts are opposite and their density is $K_\ell^2/Z_{2\ell}$. Denote this second law by $\pi_0$. There is an exact identity
$$
   \mathbb E_{\pi_0}\left(\frac{d\pi}{d\pi_0}\right)^2
       =\frac{Z_{T-\Delta} Z_{T+\Delta}}{Z_T^2}
       =:e^{D_T}.                                                \tag{4}
$$
Indeed $K_\ell^2$ cancels, leaving the Hilbert–Schmidt square of $K_{T-\ell}$. This avoids any pointwise requirement on the density ratio.

Only a bounded **average of its log** is needed. Set $F_j=\log Z_{j\Delta}-j\Delta\log\|K\|$. The sequence is decreasing, convex and nonnegative by the nonnegative spectrum. For $T=j\Delta$, $D_T=F_{j-1}-2F_j+F_{j+1}$. With $J=\lceil n/\Delta\rceil$, $J_0=\lfloor J/2\rfloor$ and $K_0=\lfloor2n/\Delta\rfloor$,
$$
 0\le\sum_{j=J}^{K_0}D_{j\Delta}
 \le F_{J-1}-F_J\le \frac{F_{J_0}}{J-1-J_0}.
$$
The pressure input and $J\asymp P/t$ after refinement give
$\limsup_P\limsup_{\rm mesh}\operatorname{avg}_T D_T<\infty$ for fixed $t$. At most $O_t(1/B)$ of the clocks have $D_T>B$ in upper limit. On the others,
$$
             \mathbb E_\pi|Y|\le e^{B/2}
                         \big(\mathbb E_{\pi_0}|Y|^2\big)^{1/2}.   \tag{5}
$$
We keep $B$ fixed until after the ordered limits. The same coefficient must be used in the three factors in (4).

## 4. A common question constructed from a physical state

Take a fixed bounded local reading $F$ in the first arc, facing back from $d$, a fixed positive physical distance inside that end. Write $F'$ for its reflection into the second arc. For the corresponding positive-sector vector $u$ let
$$
                   a=\|u\|^2>0,\qquad
                   r=\langle u,e^{-tH}u\rangle/a .
$$
Here $F$ includes the time difference of §2, so its mean is zero even at finite cutoff. In the auxiliary ring of §3 the first reading and its reflection through the inner endpoint $d-h$ have limiting pairing $a$ since $h/D\to0$. For literal convergence with no moving reads one can instead anchor $F$ at $d-h$ in both experiments. The true reflected separation then gains $2h/D\to0$. We assume stability under these vanishing shifts in the field input.

Index all $M=n^3$ spatial translates by $i$. Put
$$
       G_i(R)=\mathbb E_T[F_i\mid R],\qquad
       V(R)=(G_i(R))_i/\sqrt{Ma}.
$$
The same map on the reflected record uses the reflected translates. These predictions are computed with the actual lattice law. They are not assumed to converge to continuum conditional expectations.

### Spatial averages

For a fixed product of local readings, its average over all lattice translations converges in mean square to its limiting expectation under §2. Indeed first choose a fixed finite average of well separated physical translates with arbitrarily small limiting variance by spatial clustering. Approximate the translations by lattice shifts. Full averaging is an $L^2$ contraction and is unchanged after taking the finite average. This proves the assertion by taking the two limits and then the chosen variance to zero. It also proves the independent-copy version. This is the [same averaging principle used for increments](WILSON_REFLECTED_INCREMENT.md#5-in-an-ergodic-field-limit-a-single-quantile-suffices). No condition on the spatial locality of $G_i$ is needed.

### An upper bound on the pointwise norm after clipping

Let $Y$ denote the pair of full inner cuts of the first arc, and $g_i(Y)$ the bridge mean of $F_i$ on its inside. This is the same function of the cuts in both rings. On the auxiliary ring the two half arcs are conditionally independent mirror copies. Thus
$$
 \frac1M\sum_i g_i(Y)^2
    =\mathbb E_{T-\Delta}\left[\frac1M\sum_i F_i F_i^{\rm mirror}\mid Y\right]
                            \longrightarrow a\quad\text{in }L^2(\pi_0).
$$
By (5) this convergence holds in $L^1(\pi)$ on clocks with $D_T\le B$. Conditional on the two full inner cuts the inside is independent of $R$, so $G_i=\mathbb E_T[g_i(Y)\mid R]$. Conditional Jensen gives
$$
        \mathbb E_T (|V(R)|^2-1)_+\longrightarrow0 .              \tag{6}
$$
Let $v=V/\max(1,|V|)$. The mean square clipping loss is bounded by (6). The unscaled readings are uniformly bounded for this fixed $F$.

### Correlations of the predictions

For full cuts, the interiors of the two arcs given both records are independent bridges with their respective endpoint laws. For walls we need this assertion only up to $o(1)$ on bounded observables. Here are the details.

* For a specified strip on this periodic ring the probability of a bad record is at most $\eta_n$ of [the wall estimate, (4)](WILSON_WALL_STRIP.md#2-a-test-on-the-observed-walls). Apply its marked-face bound directly to the $k$ witnesses on one strip. There is no stationary limit in this step.
* For fixed retained links in a good strip, let $K(x,y)$ be its kernel on the still free endpoints. Its log cross ratio is at most $\omega_n=n^{-3+o(1)}$ by [the wall estimate, §5](WILSON_WALL_STRIP.md#5-from-the-chart-back-to-the-original-operator). For any reference endpoints $x_0,y_0$,
$$
  e^{-\omega_n}\le
    \frac{K(x,y)}{K(x,y_0)K(x_0,y)/K(x_0,y_0)}
                                                  \le e^{\omega_n}.
$$
  Replacing the two kernels of the first arc by these products separates the inner bridge from the exterior. Its resulting law depends only on that arc's record. The replacement changes the normalized density by factors between $e^{-4\omega_n}$ and $e^{4\omega_n}$, also when only that first record is fixed. With both good records fixed the four replacements separate both inner bridges and cost at most $e^{8\omega_n}$ in either direction. This argument first fixes raw links. Separate gauge changes on disjoint observed strips extend to the whole lattice. The original conditional expectations of invariant readings therefore descend to the orbits, with the same error estimates.

Consequently $\mathbb E_T[F_i F_i'\mid R,R']-G_i(R)G_i(R')$ tends to zero in $L^1$, uniformly in $i$. On independent copies this factorization is exact. Spatial averaging of the original products, conditional expectation, and (6) now yield
$$
       v(R)\cdot v(R')\longrightarrow r,\qquad
       v(R)\cdot v(R^*)\longrightarrow 0                          \tag{7}
$$
in $L^1$ on clocks with $D_T\le B$, where $R^*$ has law $\mu_T$ independently of $R$. The second assertion uses the zero mean. In particular $\Theta_T\ge r-o(1)$ there.

## 5. Rounding to one exactly fair question

Choose a shared standard Gaussian vector $Z$, independent of the observations. For an observation $R$ output the sign of
$$
       Z\cdot v(R)+\sqrt{1-|v(R)|^2}\,\xi
$$
with an independent standard normal $\xi$ freshly drawn on each side. Averaging also over $Z$, the disagreement probability conditional on two records is $\arccos(v(R)\cdot v(R'))/\pi$. Indeed the two unit vectors obtained by padding in separate perpendicular directions make this angle, and the Gaussian direction in their plane is uniform. The endpoint cases follow directly.

For fixed $Z=z$ let $p_z$ be the probability of a positive answer. By (7) and bounded continuity, the expected disagreement for the reflected pair tends to $\arccos(r)/\pi$. For independent records it is
$$
     \mathbb E_Z[2p_Z(1-p_Z)]=1/2-2\mathbb E_Z(p_Z-1/2)^2
                              \longrightarrow 1/2 .
$$
Thus $\mathbb E_Z|p_Z-1/2|\to0$. At each $z$ restore exact balance by independently thinning the more frequent answer on each side, with total flip probability $|p_z-1/2|$ per side. This increases expected disagreement by at most $2\mathbb E_Z|p_Z-1/2|$. Some fixed direction achieves the resulting bound up to arbitrary slack.

Finally a randomized rule $q(R)\in[0,1]$ with mean $1/2$ can be replaced by a measurable set of mass exactly $1/2$ with arbitrarily small extra disagreement. At fixed cutoff the joint law has a bounded continuous density $k$ relative to $\mu_T\otimes\mu_T$, by integrating the strictly positive continuous Wilson weight over the omitted links. The invariant density descends to the compact orbit spaces. Approximate $k$ in $L^1$ by a function constant on products of cells of one finite partition. In each cell $C$ take any subset of mass $\int_C q\,d\mu_T$. The law is atomless because an observed plaquette trace has a continuous distribution under product Haar and the Wilson law is absolutely continuous. For the approximating density the two rules give identical disagreement by factorization on cell pairs. The errors for the original density are at most twice the $L^1$ approximation error.

This proves $e_T\le \arccos(r)/\pi+o(1)$ on the good clocks. The estimates are uniform there by applying the field hypotheses to arbitrary sequences of such clocks. Use $0\le e_T\le 1/2$ and $\Theta_T\ge0$ elsewhere, take the ordered limits and then let $B\to\infty$. Finally take the supremum of $r$ over the fixed time differences in §2. Density and the spectral theorem give $e^{-tm_+}$, proving (2) and (3). This order avoids any uniformity assumption for readings approaching the spectral edge.

## 6. A diagonal upper bound

Write $\mu=\mu_T$ and let $M$ be the integral operator on $L^2(\mu)$ with kernel $k-1$. It is symmetric and nonnegative as a quadratic form by conditioning on the two middle cuts. There is an exact dual
$$
  \boxed{\displaystyle
    \Theta_T=\inf\left\{\int w\,d\mu:\ 0\le w\in L^\infty(\mu),\
         \langle f,Mf\rangle\le\int w f^2\,d\mu
                       \text{ for all real }f\in L^2(\mu)\right\}.}   \tag{8}
$$
One can spend more than one on exceptional records. Only the average cost enters. The choice $w=1$ gives the trivial bound. To see why the distinction matters, take a binary variable of probability $p$ copied with probability $\lambda$ and independently refreshed otherwise. The maximal correlation is $\lambda$, while $\Theta=4\lambda p(1-p)$. Opposite unit signs attain this value, and $w(0)=2\lambda p,\ w(1)=2\lambda(1-p)$ certify it. Thus a rare signal can have correlation approaching one while contributing arbitrarily little to (8).

For the easy direction, apply the inequality separately to each component of $v$ and sum. For the converse, partition the space into cells of positive masses $p_i$. Define
$$
  D_{ij}=\Pr(R\in C_i,R'\in C_j)-p_i p_j .
$$
On cell-constant vectors the optimum and its dual are
$$
  \max_{X\succeq0,\ X_{ii}\le1}\operatorname{Tr}(DX)
    =\min_{y_i\ge0,\ \operatorname{diag}(y)-D\succeq0}\sum_i y_i.  \tag{9}
$$
Here $X$ is a Gram matrix. The equality follows by finite semidefinite duality with strictly feasible $X=I/2$. Lift $w_i=y_i/p_i$ to the cells. By Jensen this bounds the quadratic form for the cell-averaged kernel on arbitrary functions. If the difference between $k$ and this average has absolute row integral at most $\epsilon$, adding $\epsilon$ everywhere pays for the error by symmetry and $2|uv|\le u^2+v^2$. Uniform continuity gives such partitions for arbitrarily small $\epsilon$ at each fixed lattice. Their optima are at most $\Theta_T$, proving (8).

One can partition **raw** links. The unrestricted supremum agrees with the orbit supremum since averaging a vector over its gauge orbit preserves the norm bound and leaves both terms unchanged by separate gauge invariance. With $N$ retained links per record and chord diameter $\tau$ per link, a sufficient surcharge is
$$
                         \epsilon=e^{24bN\tau}-1.                   \tag{10}
$$
Indeed changing the two records in a cell pair changes the log joint density by at most $12bN\tau$, since each link occurs in at most six faces and changing one factor changes the price by at most the chord distance. Integration preserves the bounds on ratios. Each marginal costs at most $6bN\tau$ more. Thus the cell average of $k$ differs pointwise by at most $\epsilon k$, and every row of $k$ integrates to one. This controls the discretization given exact cell probabilities. Computing those probabilities with useful accuracy and proving a bound uniform in the two limits are separate problems.
