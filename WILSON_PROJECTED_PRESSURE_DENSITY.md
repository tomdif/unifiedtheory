# A local spectral threshold from the density of a fully invariant trace

26 December 2026 · Proof for review · [Volume estimate](WILSON_VOLUME_PRODUCT_COUNTS.md) · [Exact momentum return](WILSON_SPATIAL_RETURN_PRODUCTS.md) · [Earlier side bound](WILSON_SYMMETRIC_ENTROPY.md) · [Ordinary pressure](WILSON_LOCAL_PRESSURE.md)

## 1. Thresholds

Use the assumptions of the volume estimate on the original periodic four-dimensional $SU(2)$ Wilson law. They include the one-reference bound and the analytic estimates for the chessboard seminorm. Use $\mathcal V$ for the simultaneous invariants of **all** spatial translations, electric center flips and the full cubic point group. Define
$$
 B_{\mathcal V}(u)=\log\frac{Z_{\mathcal V}(u;P^3)^2}{Z_{\mathcal V}(2u;P^3)},
 \qquad Y(u)=\log z(u;P^3),
$$
where $z$ is the full thermal trace in Perron units. Here $Z_{\mathcal V}$ is the raw integral averaged over symmetry closings. All the periods in each comparison use the same cutoff and bare parameters. Use $u\sim\alpha\log P$ with $uD$ even. The periods in the **measurement** are $P,P,P,T$, $T=MP$ as in the first link. Take mesh limits first. Suppose for some $0<\delta\le3$ that
$$
      \limsup_{\rm ordered}
       \frac{\log(1+B_{\mathcal V}(u))}{\log P}\le3-\delta .         \tag{1}
$$

* For $T=P^5$ or more generally $T/P^3\to\infty$ with polynomial $M$, every positive energy of a bounded local reflected reading in these limits is at least **$\delta/\alpha$**.
* On ordinary four-cubes $T=P$ the threshold obtained directly is **$\min(\delta,1)/\alpha$**. It is $\delta/\alpha$ there too if the same hypothesis uses the **unprojected** ratio.
* For any of these measurement periods, an exponential decay test at fixed physical times after the thermodynamic limit suffices. Write
  $$
   b_{\mathcal V}(u)=\limsup_{P\to\infty}\limsup_{D\to\infty}
                         P^{-3}B_{\mathcal V}(u).
  $$
  If on any sequence $u\to\infty$ of even integer physical clocks
  $$
           \liminf -u^{-1}\log b_{\mathcal V}(u)\ge m_*>0,          \tag{2}
  $$
  then the local threshold is at least **$m_*$**, with $-\log0=+\infty$. This version retains the full exponential rate.

These tests concern local limiting spectral support even if the entire finite-volume transfer has much smaller levels. The [spectral boundary proof](WILSON_SPECTRAL_ROUNDNESS.md) and [its extension](WILSON_LONG_TIME_COLUMNS.md#3-local-limits-and-the-column-argument) upgrade each energy threshold $m$ to $E^2-|\mathbf p|^2\ge m^2$ on positive support. Neither (1) nor (2) is assumed to be a necessary condition. No estimate proving either condition for the refining Wilson measure is given here.

## 2. A finite-band inequality

Let $G$ be the time difference (1) of the volume proof for a real local reading $F$ of modulus at most one. Fix a finite window $W=\{p:\|p\|_\infty\le k_0\}$ in physical momentum. Let $c_W(u/2)$ be the reflected pairing of $G$ at delay $u/2$ restricted to that window. Write
$$
     A(P,u,T)=\limsup_D\big[B_{\mathcal V}(u)+Y(T-u)-Y(T)\big]
$$
where $u$ is allowed the indicated grid rounding, and $u<T/2$. For all sufficiently large $P$,
$$
 \boxed{\displaystyle
       \limsup_D c_W(u/2)^2
           \ \le\ C_{w,k_0}\frac{\log(2P)+A(P,u,T)}{P^3}.}         \tag{3}
$$
Here $w$ bounds the support of $F$. The constant can include the fixed pressure data and is independent of $u$. There is no charge projection on the measurements.

Indeed take any even $n$ from 2 through the grid cardinality $V\asymp_w P^3$. By [the volume estimate (2)](WILSON_VOLUME_PRODUCT_COUNTS.md#1-volume-in-place-of-a-side), [the return inequality (1)](WILSON_SPATIAL_RETURN_PRODUCTS.md#1-a-finite-inequality), and $\log z_{\mathcal V}(u)\le B_{\mathcal V}(u)$,
$$
 \limsup_D c_W(u/2)^2
   \le \frac{C n}{V}
      \exp\left(\frac{A(P,u,T)+\log384+6\log(2+n k_0 P/\pi)}{n}\right).
$$
Choose the least even integer at least $A(P,u,T)+\log(2P)$. When it exceeds $V$ the trivial $c_W(u/2)\le1$ suffices with an adjusted constant. This proves (3).

For clarity about what $c_W$ detects, with $\nu_F$ the finite zero-delay reflected spectral measure at signed differences,
$$
 c_W(u/2)=
 \int_{p\in W}e^{-u E/2}\,2^{-16}(1-e^{-2E})^{16}\,
                                         d\nu_F(E,p).               \tag{4}
$$
All terms are nonnegative. Translation of a mark away from the facing plane on the two sides respectively increases the tested gap by the corresponding two amounts. The slab contains all shifts, including at its endpoints after padding. For a fixed $0<l<v$, (3)–(4) imply
$$
 \limsup_D \nu_F\{l\le E\le v,\ p\in W\}^2
     \le C_{w,k_0,l}\,\limsup_D e^{u v}\,
                    \frac{\log(2P)+A(P,u,T)}{P^3}.                 \tag{5}
$$
The bounded-support requirement is uniform within a reading family. It includes arbitrary dependence on the cutoff. At positive finite energies the boundary convention for a mark touching the initial cut follows by first shifting it a tick inward.

## 3. The temperature change

The reference supplies $Y(t_0)\le CP^3$ for a fixed sufficiently large $t_0$. By log convexity,
$$
 0\le Y(T-u)-Y(T)
        \le \frac{u}{T-t_0}Y(t_0)
        \le \frac{C uP^3}{T-t_0}.                                 \tag{6}
$$
For $T/P^3\to\infty$ and $u=O(\log P)$ this is $o(\log P)$, and for $T=P$ it is $O(P^2\log P)$. Thus in (5) the right side tends to zero for $v$ strictly below the respective thresholds in §1. If one has the unprojected logarithmic ratio $B(u)$ instead, then
$$
          B_{\mathcal V}(u)\le2Y(u)\le2B(u),\qquad
                       Y(T-u)-Y(T)\le B(u)
$$
since $T-u\ge u$. This gives the asserted improvement. Taking open band interiors, then exhausting positive energies below the threshold and finite momenta, gives the local exclusion. The first cone gives tightness at bounded energies. Complex readings follow by polarization or splitting into real and imaginary parts.

For a fixed $u$, the right hand side of (6) divided by $P^3$ tends to zero even on ordinary cubes. Thus (5) gives
$$
 \limsup_{\rm ordered} \nu_F\{l\le E\le v,\ p\in W\}^2
                              \le C_{w,k_0,l} e^{uv} b_{\mathcal V}(u).
$$
The constant is the same along the entire sequence in (2), since the time difference (1) in the volume proof is fixed. For $v<m_*$ the right side tends to zero. This proves (2)'s implication without identifying the thermodynamic pressure of a projected measure with the ordinary one.

## 4. The count consequence

On the long boxes with $T/P^3\to\infty$, if a bounded local reading sees weight in $0<E<m$, then for every $v>m$ there are positive $C,c$ such that
$$
 \boxed{\displaystyle
  \liminf_D N_{\mathcal V}(2nv)
     \ge (C nP)^{-6}\left(\frac{P^3}{C n}\right)^n
                  \quad(\log(2P)\le n\le cP^3,\ n\text{ even}).}    \tag{7}
$$
Use the argument of [the earlier count (4)](WILSON_SYMMETRIC_ENTROPY.md#2-a-growing-energy-threshold-for-exact-counts) with the time difference (1), which retains positive weight in a fixed momentum window by (4). The tail of the initial energies is still negligible compared to a constant to the power $n$ times $(nP)^{-3}$, since now $n\le cP^3$ and $T/P^3\to\infty$. The final tail costs $e^{-t(nv_1-\epsilon)}$ for $m<v_1<v$ as there. Keeping the common momentum as in (2) of the return argument gives a single-momentum count lower bound proportional to $N^2/H_n$ times a fixed constant to the power $n$ divided by $(nP)^6$. Now $N^2/H_n\ge (V/(Cn))^n$ in the mesh limit by the volume proof. The [linear-energy comparison](WILSON_INVARIANT_MULTIPLICITY.md#1-a-finite-symmetry-estimate) costs a constant at the two intermediate slopes as before. This proves (7).

For example with $n\sim P^\rho$ and $0<\rho<3$, the lower exponent in $\log N_{\mathcal V}(2nv)/(n\log P)$ is now **$3-\rho$**. At any sufficiently small fixed $\epsilon>0$ take $n\sim\epsilon P^3$. The lower limit of the invariant log count per volume at energy $2nv$ is at least $\epsilon\log(1/(C\epsilon))$. These are lower bounds forced by light local states, independent of a particle interpretation. They leave the needed upper estimates, nontriviality, reconstruction and vacuum selection open.
