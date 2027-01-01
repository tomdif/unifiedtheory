# Spatial isolation in the actual stationary vacuum

26 December 2026 · Conditional proof for review · [Repeated single mark](WILSON_VOLUME_PRODUCT_COUNTS.md#2-the-size-of-a-repeated-singleton) · [Original seminorm argument](WILSON_LOCAL_PRESSURE.md#2-a-complex-translation-bound-in-the-chessboard-seminorm) · [Row inequality D35](../yang_mills_mass_gap/circle/plaquette_gap_20261211/physical/thermo/chess.md#2-reflect-entire-occupied-rows-before-shortening-periods)

## 1. A bound for one distant insertion

Use the original Wilson transfer $Q$ in Perron units on a periodic spatial cube of side $P$ physical units, with $D$ ticks per unit, $P,D$ integral and $4\mid PD$. Use the one-reference bound and analytic hypotheses of the first two links. The normalized stationary state at **each finite lattice spacing and spatial size** is defined with the positive normalized Perron vector $\Omega$ at both ends. The ordinary Perron state is invariant under all spatial translations, electric center flips and the cubic group. Denote by $E_j$ the logarithmic energy in physical units, so $Q v_j=e^{-E_j/D}v_j$. In the proof below both exterior vectors may also be any two unit eigenvectors with energies at most $P^{-1/6}$.

All the insertions are of modulus at most one, with a fixed bound on their number, a fixed physical support radius and all their times in a common bounded interval. Let one of them be
$$
           G=2^{-q}(1-U_0^2)^q F,\qquad |F|\le1,                    \tag{1}
$$
with $U_0$ translation by one physical time unit and $q$ any fixed positive integer. It may be time reflected, translated, spatially rotated or conjugated. Let $d$ be the distance of its spatial center to the nearest other center, using the periodic maximum norm, and take $d=\infty$ if alone. For the joint insertion $J$ over its fixed time slab, including free padding at the ends, we have in mesh upper limit
$$
 \boxed{\displaystyle
 |\langle v,Jv'\rangle|\le C_q (1+\min\{d,P^{1/6}\})^{-q}.}        \tag{2}
$$
More precisely the upper limit of the supremum of the left side times the inverse decay factor is bounded by $C_q$ independent of large $P$. Constants can depend on the fixed support, number of insertions, time span, and pressure data. All spatial centers may vary on the fine grid. For $\Omega$ the matrix element is the stationary expectation. This estimate makes no assumption on how rapidly a finite time circle approaches that expectation.

## 2. How to use a periodic bound on an open time row

Put $s=PD$ and $d_*=\min(d,P^{1/6})$. The kernel domination by the ordinary row, which has operator norm one in Perron units, handles bounded $d_*$. For large $d_*$ choose an even integer $m$ with
$$
              d_*/8\le P/m\le d_*/4,\qquad
              l= 2\lfloor s/(2m)\rfloor,\quad P'=ml/D .
$$
The physical cell side $l/D$ tends to $P/m$ for fixed $m,P$. The choice of $m$ can be made from a finite set at each $P$. Extend the time row by free ticks on both sides to thickness $l$ ticks, with the selected mark at the prescribed time fraction for the first link. For $d_*$ sufficiently large all the other times fit strictly inside. Passing to this extended row $J_l$ costs at most $\exp((l/D)P^{-1/6})$ in recovering the original matrix element, by the eigenvalues at the two ends. For $\Omega$ there is no cost.

Let $M$ be a sufficiently large **integer**, for example $\lceil P^4\rceil$. Then
$$
 |\langle v,J_l v'\rangle|
 \le \|J_l\|\le \big(\operatorname{Tr}(J_l J_l^*)^{Mm/2}\big)^{1/(Mm)}.
                                                                    \tag{3}
$$
The last trace has an array of $Mm$ alternately reflected time rows in a periodic box of lengths $(MP',P,P,P)$. Normalizing that expectation costs $z_P(MP')^{1/(Mm)}$ where $z$ is in Perron units. This is bounded by $\exp(CP^3/(Mm))$ by the one-reference estimate at a fixed clock and monotonicity. In particular one can use (3) without an error of size $\exp(CP^3/m)$. We use the extra time copies for the norm estimate only.

In each spatial coordinate take $m$ consecutive cells of length $l$ with the remaining $s-ml$ ticks in a seam. The selected mark can be placed within $.001$ of its prescribed coordinate fraction in a cell and every other support can avoid all cell walls. Indeed, within the allowed origin interval of length comparable to $.001 l$, each of the bounded number of centers excludes length $O_w(D)+O(m)$, including possible seam effects. Take the lower threshold on $d_*$ sufficiently large for the given number of marks, then $D$ large at fixed $P$. This works independently on all three axes. The choices can also put the seam in a free gap. Its placement need only satisfy the same wall avoidance bound. No other mark belongs to the same three spatial cells as the selected one, by the separation and cell side.

Apply D35 to this normalized periodic expectation with exponent $m$ successively on the spatial axes. Every copy of the selected mark is on the same spatial row along each successive axis. Other occupied rows cost at most the ordinary row norm. There are fewer than $m$ occupied rows, for large $P$. The log costs from replacing lengths $s$ by $ml$ or by the free gap clock of D35 go to zero at fixed $M,m,P$ by the bounded difference in ticks, convexity and the rectangular reference bounds, exactly as in that row inequality. After taking the power in (3), the result is bounded by the $(Mm^4)$-th root of the normalized expectation on $(MP',P',P',P')$ of just the repeated selected mark, times the bounded cost in (3) and an error factor tending to one.

## 3. Shortening the repeated time pattern

Drop the last denominator in **bulk units**, where it is at least one. Write $B$ for the repeated spatial array on one time row in those units. Then
$$
 \big(\operatorname{Tr}(B B^*)^{Mm/2}\big)^{1/(Mm^4)}
                 \le \big(\operatorname{Tr}(B B^*)^{m/2}\big)^{1/m^4}.
$$
This is the scalar power sum inequality. The right side is on the $P'$ cube. Restoring probability normalization costs at most $\exp(CP^3/m^4)$ by the wall bound of the first link. In the cube seminorm use (4) of that link, with $q$ in place of 8. The derivation only changes the fixed derivative order, yielding a factor $q!(2/(\rho P/m))^q$ on enlarging the minimum cell size. This gives the bound
$$
       C_q (P/m)^{-q}\exp(C(1+P^3)/m^4).
$$
Since $m\gtrsim P^{5/6}$, the exponential is uniformly bounded. This proves (2).

For uniformity, any sequence violating the estimate at fixed $P$ can be restricted to fixed $m$ and a fixed ordering of the spatial rows. Translations of the mark may vary arbitrarily within its prescribed margins. The seminorm estimate permits that dependence and arbitrary mesh-dependent readings in their support boxes. Alternatively absorb displacements within the support and use a slightly smaller placement tolerance. All seam and row errors are taken before $P$ grows. There is no use of a joint quantitative rate for the vacuum vector as $D$ varies.

## 4. A spatial resolution independent of the eventual delay

We need a version that loses no power of energy at large time. For a padded bounded real local slab $A$ of physical width $b$, use $\tau_h A=U(h) A U(h)^{-1}$ for the spatial shift by $h$. Fix a sufficiently large physical padding $t_0/2$ at the output. For a suitable fixed input padding $b'$ and even ticks $h$ in any one direction, the same row argument gives
$$
  \limsup_D \| Q^{t_0D/2}(\tau_h A-A)Q^{b'D}\|
          \le C |h|_{\rm phys}                                    \tag{4}
$$
when the displacement in physical units tends to the indicated sufficiently small real value. Round the padding as needed. Indeed take a cell of sufficiently large **fixed** physical size relative to the support, placing the translation coordinate as in the vector estimate of the second link. Choose the two fixed paddings large enough to contain this cell in time, with the extra powers of $Q$ contractive. Use (3) with that one difference inside the row. The repeated normalization in §2 is harmless. In the argument of §3 use a first spatial derivative of the analytic vector in the repeated seminorm, or its real integral along the displacement. The bound is $C|h|_{\rm phys}$, including for shifts tending to zero by the compact uniform interpolation in that vector construction. For varying shifts this can also be seen by including both real displacements on the finite lists, which use the same scalar analytic slot bounds at each mesh limit. No assertion about a single odd tick is needed.

Here are details of the resulting averaged lower bound. Use a translation eigenvector $v$ with $E_v\le P^{-1/6}$ and $w=Av$. Set
$$
     C_t(h)=\langle w,Q^{tD}U(h) w\rangle\,\overline{\chi_v(h)}
           =\sum_k c_k(t)e^{ik\cdot h},\qquad c_k(t)\ge0,
$$
where $\chi_v$ is its translation character and $k$ is the momentum **difference**. Convex combinations of these expressions are allowed. At $t_0$, twice the loss of real part relative to zero displacement is bounded by $e^{2b'E_v}$ times the squared norm in (4), hence by $C|h|_{\rm phys}^2$ in mesh upper limit.

Suppose the zero-delay spectral list of $A$ has weight at least $\gamma>0$ at final energies $0\le E_i\le m$, in the sense of an ordered lower bound with slack. Then for a fixed physical $L>0$ and every fixed $t\ge0$ in the limit one has, for every even $n\ge2$,
$$
 \boxed{\displaystyle
    \liminf_D\frac1{(PD)^3}\sum_{\|h\|_\infty\le L}|C_t(h)|^n
                      \ge c_n P^{-3} e^{-tnm}.}                   \tag{5}
$$
Here $h$ runs over the spatial mesh in physical units and $P$ is sufficiently large. The constants are independent of $t$. Use $Q^0$ on the supported positive spectral subspace.

To prove it, average over displacements $h$ obtained as the difference of two independent uniform points on a small cube of **even ticks** of fixed physical side $L$ with one corner at the origin. Its characteristic function is nonnegative and at most one. At time $t_0$, by (4), the total loss in replacing 1 by this characteristic function is at most $CL^2$, using three coordinate increments and the triangle inequality. Choose $L$ so that this is less than $\gamma e^{-t_0 m}/2$. The filtered mass restricted to $E_i\le m$ at zero delay is then at least $\gamma/2$, by nonnegativity of the loss at each frequency. Thus the averaged $C_t$ is at least $(\gamma/2)e^{-tm}$ for **all** later choices of delay. Jensen gives the same lower bound to the power $n$ for the average of $|C_t|^n$. Each displacement has probability at most $C_L D^{-3}$, proving (5). All the averages in this step are positive-measure tests, so there is no cancellation argument concerning the other parities.

The same conclusion holds without (4) if the spectral signal is already restricted to a bounded physical momentum window. Simply choose $L$ with the characteristic function at least $1/2$ throughout that window.

