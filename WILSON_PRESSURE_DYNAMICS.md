# From the thermodynamic pressure to the Wilson vacuum correction

Research argument · [Dyadic observable](WILSON_DYADIC_TEST.md) · [Companion A69–79](../yang_mills_mass_gap/circle/plaquette_gap_20261211/physical/gap/exterior.md) · [Physical extraction](../yang_mills_mass_gap/circle/plaquette_gap_20261211/physical/thermo/plateau.md)

The ordinary periodic pressure with one finite period bounds the vacuum correction with three finite periods by an explicit integral. The area coefficient is sharp for rectangular spectra. At faster than fourth-power decay, a single residual constant determines whether the dyadic observable tends to zero. The argument does not establish the required decay for the Wilson action.

## 1. Same-coefficient pressures

Use the uniform reference bound [A6](../yang_mills_mass_gap/circle/plaquette_gap_20261211/physical/gap/directions.md), and one common rectangular extraction as in [D216](../yang_mills_mass_gap/circle/plaquette_gap_20261211/physical/thermo/plateau.md). Let $p$ be the limiting log partition above the infinite-volume bulk divided by the physical four-volume. In each comparison the auxiliary periods use the same bare coefficient as the reference. Let $p_r(x_1,\ldots,x_r)$ be this pressure with the remaining $4-r$ periods sent to infinity **after extraction**. Write $p_r(s)$ for all its finite sides equal to $s$. Choose $R$ strictly above the reference and all required rectangular thresholds.

These infinite-period limits are infima in each length, so the order of successive infima does not matter. The full bulk has $p_0=0$. Indeed, before extraction, for all other lengths at least $R$, convexity of $l p(l)$ in any one tick length in physical units gives the finite-cutoff version of
$$
 0\le p(l)-p(\infty)\le \frac{R}{l-R}[p(R)-p(l)]\le \frac{C_R}{l-R}.      \tag{1}
$$
Use grid versions of $R$ with slack and compare the secant to the asymptotic slope. Apply this in all four directions and then take limits. In particular a single infinite side gives the same result as the limit of the finite-cutoff vacuum pressure. By the leading-exponent formula in D216 the dimensionless cubic vacuum correction is
$$
                     c(L)=L h(L,L,L)=L^4p_3(L).
$$
Here $c$ is indexed by physical length. In [the scale estimates](WILSON_SCALE_CLOSURE.md) the argument of $c$ is instead $\log(L/L_0)$.

There is an exact identification of the one-period source on this extraction. At physical clock $t>R$ on a spatial cube of physical side $P$, denote the log thermal trace in Perron units by $Y_P(t)$. For the corresponding finite-cutoff densities $p^{\rm cut}$ one has, up to using the actual grid clock,
$$
 \frac{Y_P(t)}{P^3}
    =t\,[p^{\rm cut}(t,P,P,P)-p^{\rm cut}(\infty,P,P,P)].
$$
The second term in brackets is $O_R(1/P)$ by (1). For any fixed $S>2R$ and $P\ge S$, the first term differs from $p^{\rm cut}(t,S,S,S)$ by at most $3C_R/(S-R)$ by (1). Take the given limits at each fixed $t,S$, then send $S$ to infinity. Thus the physical log thermal trace per spatial volume has limit $t p_1(t)$ on this extraction. This applies also to the ordered limits first at fixed reference and then in that reference. It compares no separately retuned systems.

## 2. A triangular pressure comparison

For $1\le r\le3$, an individual finite length $x$, and the remaining finite lengths $Y$, one has for $x\ge s\ge R$
$$
 p_r(x,Y)\le \frac{s^2}{x^2}p_r(s,Y)+
          \left(1-\frac{s^2}{x^2}\right)p_{r-1}(Y).               \tag{2}
$$
For $r=3$ use the planar reading in $x$ and the one infinite axis, with both members of $Y$ fixed as spectators. The planar subtraction in A69 is precisely $p_2(Y)$. The product of spectator lengths cancels in [A76](../yang_mills_mass_gap/circle/plaquette_gap_20261211/physical/gap/exterior.md). For $r=2,1$ send one or both spectators to infinity in that density inequality. This argument requires the one infinite axis, so we do not apply (2) to a four-sided finite torus.

Put $F_r(L)=L^{2r}p_r(L)$. Iterating (2) separately in the $r$ coordinates gives
$$
 F_r(L)\le \sum_{q=1}^r {r\choose q}(L^2-s^2)^{r-q}F_q(s)
                     \qquad (L\ge s\ge R).                       \tag{3}
$$
Each finite-coordinate pressure is locally Lipschitz by separate convexity of the length times the pressure and the reference bound, using secants on compact intervals with slack. This remains true after the infimum limits by the uniform secant bounds. Hence (3) gives the almost-everywhere inequalities
$$
      F_1'\le0,\qquad F_2'\le4 L^3 p_1(L),\qquad
                 (L^2c(L))'=F_3'\le6 L F_2(L).                   \tag{4}
$$
In particular for every $L\ge R$,
$$
 \boxed{\displaystyle
 c(L)\le \frac{R^2}{L^2}c(R)+3\left(1-\frac{R^2}{L^2}\right)F_2(R)
      +12\int_R^L s^3\left(1-\frac{s^2}{L^2}\right)p_1(s)\,ds .} \tag{5}
$$
Indeed, integrate the second inequality in (4), insert it into the third and interchange the two finite nonnegative integrals. The source $s^3 p_1(s)$ equals $s^2$ times the actual limiting log thermal trace per spatial volume.

Some consequences follow directly. If $p_1(s)\le C s^{-2-\alpha}$ on the tail and $0\le\alpha<2$, then
$$
             c(L)\le \frac{24 C}{(2-\alpha)(4-\alpha)}
                                L^{2-\alpha}+O(1).                 \tag{6}
$$
At $\alpha=2$ the upper bound becomes $12C\log L+O(1)$. For $\alpha>2$ it is bounded. The fourth-power case is relevant to massless relativistic thermal pressure. The logarithmic bound alone permits a nonzero limiting correction.

## 3. Cost of the finite clock and sharp area coefficient

For $L_j=2^j L_0$, $m_j=(j+1)^2$ let $B_j=m_j^{-1}\log Z(m_jL_j,L_j,L_j,L_j)$ with full bulk subtraction. The original two-integral observable is $\Delta_j=B_j-B_{j+1}/16$. For $W(L)=Z(L,L,L,L)$, the Perron-normalized trace decreases in time and each of the four log derivatives on the cube is bounded above by $h$. Consequently
$$
 \begin{split}
 0\le B_j-c(L_j)&\le \frac{\log W(L_j)-c(L_j)}{m_j}\\
 &\le \frac{\log W(R)+4\int_R^{L_j} c(s)\,ds/s}{m_j}.
 \end{split}                                                        \tag{7}
$$
Equations (5) and (7) bound $\Delta_j$ directly since $0\le\Delta_j\le B_j$. For a positive power in (6), the clock error is $O(L_j^{2-\alpha}/m_j)$. It is $O(1)$ under $c(L)=O(\log L)$ and $O(1/j)$ under $c(L)=O(1)$.

The number $D=\lim_{s\to\infty}s^2p_1(s)$ exists by (4). Equivalently $D$ is the limiting clock times the log thermal trace per spatial volume, on this one extraction. Monotonicity and (5) give
$$
    D\le\liminf_{L\to\infty}\frac{c(L)}{L^2}
       \le\limsup_{L\to\infty}\frac{c(L)}{L^2}\le3D.              \tag{8}
$$
For the last inequality take $R$ so large that $F_1(R)\le D+\varepsilon$ and then let $\varepsilon$ decrease. Put $b_j=B_j/L_j^2$. By (7) the same bounds hold for $b_j$. Since $\Delta_j/L_j^2=b_j-b_{j+1}/4$, one obtains
$$
 \frac D4\le\liminf_j\frac{\Delta_j}{L_j^2}
 \le\limsup_j\frac{\Delta_j}{L_j^2}\le \frac{11D}4,\qquad
 \limsup_{N\to\infty}\frac1N\sum_{j=1}^N\frac{\Delta_j}{L_j^2}
                                  \le \frac{9D}4 .               \tag{9}
$$
Thus $\Delta_j=o(L_j^2)$ is equivalent to $D=0$. The coefficient $3$ in (8) and the averaged coefficient $9/4$ in (9) are sharp under the rectangular hypotheses. In [the companion example A80–83](../yang_mills_mass_gap/circle/plaquette_gap_20261211/physical/gap/sharp.md), $p_1(s)=D/s^2$ and $c(L)=3D L^2+D/L^2$ with $D=\pi/12$. The same example saturates (5) for every $R$. The [Wilson shift comparisons](../yang_mills_mass_gap/circle/plaquette_gap_20261211/physical/swarm/transfer/swap_skew.md) exclude that particular example, so it imposes no optimality assertion on the Wilson dynamics.

## 4. The residual at faster thermal decay

Suppose now that
$$
                          \int_R^\infty s^3p_1(s)\,ds<\infty.     \tag{10}
$$
This holds at any strictly faster power than $s^{-4}$. A bare $o(s^{-4})$ does not in general ensure this integrability. The quantity $F_2(s)-4\int_R^s t^3p_1(t)\,dt$ is nonincreasing by (4) and bounded below. Hence
$$
                           F_2(s)\longrightarrow \kappa\ge0.      \tag{11}
$$
Also $s^4p_1(s)\to0$ by integrating on $[s/2,s]$ and using monotonicity. More precisely for $R\le x\le y$, applying (2) once in each orientation gives
$$
 F_2(y)-(y^2-x^2)y^2p_1(y)
    \le x^2 y^2p_2(x,y)
    \le F_2(x)+(y^2-x^2)x^2p_1(x).                               \tag{12}
$$
Thus the two-period pressure has a scale-invariant residual
$$
          L^4p_2(Lx,Ly)\longrightarrow \kappa/(xy)^2
$$
locally uniformly on the positive quadrant. Formula (12) also handles diverging aspect ratios if $(y/x)^2 x^4p_1(x)\to0$ as $x\to\infty$. For example, if $p_1(x)=O(x^{-4-\delta})$ with $\delta>0$, every aspect $y/x=o(x^{\delta/2})$ is allowed in the convergence of $x^2 y^2 p_2(x,y)$.

Now (4), $c(L)\ge F_2(L)$ and (7) give
$$
 \begin{split}
 \kappa&\le\liminf c(L)\le\limsup c(L)\le3\kappa,\\
 \frac{13}{16}\kappa&\le\liminf\Delta_j\le\limsup\Delta_j
                                      \le \frac{47}{16}\kappa,\\
 \limsup_{N\to\infty}\frac1N\sum_{j=1}^N\Delta_j
                                      &\le \frac{45}{16}\kappa .
 \end{split}                                                       \tag{13}
$$
For the first upper bound integrate $(L^2c)'\le6 L F_2(L)$ starting at any sufficiently large fixed length, then use (11). In this regime $\Delta_j\to0$ is equivalent to $\kappa=0$. This does not assert the rate $O(1/j)$ when the limit vanishes.

For comparison, if $p_1(s)=o(s^{-4})$ without (10), (4) gives the weaker $F_2(L)=o(\log L)$ and $c(L)=o(\log L)$. More generally, whenever $F_2(L)\le C/\log L$ eventually, (4) gives $\limsup c(L)\log L\le3C$ by integration. The [scale argument](WILSON_SCALE_MARGIN.md) therefore applies for $C\le1/4$. This last condition remains an additional estimate.

For ordinary Wilson transfers with the stated additional diagonal reading, the [two-dimensional shift test](WILSON_RESIDUAL_TEST.md) forces an area-normalized combination of shifted logs to be at most $-\kappa/4$ in upper limit. A different [rational translation comparison](WILSON_SKEW_AREA.md) identifies the coefficient $D$ of (8).

## 5. A nonzero residual with vanishing one-period pressure

Let $B$ be the positive modular sum [A80](../yang_mills_mass_gap/circle/plaquette_gap_20261211/physical/gap/sharp.md), so $B(q)=B(1/q)$, $B(q)=\sum_{m\ge0}d_m e^{(\kappa-\pi m)q}$, $d_0=1$, $d_1=2$, and $\kappa=\pi/12$. On rectangles set
$$
         Z(t,x,y,z)=B(tx/(yz))\,B(ty/(xz))\,B(tz/(xy)).
$$
Inversion and the three unordered pairings of the four axes give full permutation symmetry. Every clock has a positive discrete list with integer multiplicities. The leading exponent in the $t$ reading is
$$
                h(x,y,z)=\kappa\left(\frac{x}{yz}
                        +\frac{y}{xz}+\frac{z}{xy}\right).
$$
Taking one and then two spatial lengths to infinity in $h/(xyz)$ gives $p_2(x,y)=\kappa/(xy)^2$ and $p_1(x)=0$. The full bulk vanishes, the equal-side partition is $B(1)^3$, and $c(L)=3\kappa$. This saturates (5) and both upper coefficients $3$ and $45/16$ in (13) for $c$ and the averaged dyadic observable. The first positive finite-box energy is $\pi/L$, and $\Delta_j\to45\kappa/16$.

The example supplies only rectangular spectral data. It has no specified common local fields or Wilson shift action. Because its one-period pressure vanishes, it cannot demonstrate gapless **local** fields satisfying [the pressure implication D221](../yang_mills_mass_gap/circle/plaquette_gap_20261211/physical/thermo/plateau.md). It shows that a fast thermodynamic pressure bound by itself leaves a finite-volume obstruction in the dyadic test. The [half-integer dispersion example](WILSON_DYADIC_TEST.md#4-a-gapless-control-with-exactly-the-same-rectangular-symmetry) instead has the massless fourth-power thermal density and a nonzero constant $c$.

The [short-time Wilson calculation](WILSON_THERMAL_COUNT.md) evaluates a window of fine-lattice clocks. Its leading coefficient cannot be inserted at arbitrarily large physical $s$ in (5). Neither the decay in (10) nor suppression of the residual in (11) has been proved for the desired Wilson family here.

## 6. Wilson translations exclude the exact residual example

One can check directly that the model of §5 fails the [quarter-period and half-period tests GBR1180–85](../yang_mills_mass_gap/circle/plaquette_gap_20261211/physical/swarm/transfer/swap_skew.md). This rules out that precise spectrum. The conclusion does not extend here to arbitrary spectra with $\kappa>0$.

Assume the additional Wilson translation and holomorphic projection inputs of §1 of that reference. At a generic spatial shape the three excitation labels $(l,m,n)$ in §5 are distinct in energy for different triples. Indeed their coefficient functions $x/(yz),y/(xz),z/(xy)$ are linearly independent Laurent monomials. Each label has multiplicity $d_l d_m d_n$. The assignments of these multiplicities to quarter-period characters are constant in shape, by the proof of GBR1182. To check applicability, only finitely many labels stay above any fixed exponent threshold on a compact box because the three coefficients are uniformly positive there. On a coordinate segment between generic points the finite labels can have only isolated crossings. The holomorphic slit argument there continues their character multiplicities across each such crossing. Spatial permutations permute the three labels in the same way as the lengths.

Let $Z_2(t,x,y,z)$ be the trace with a shift by half the $x$ period. For the label $(0,m,0)$ the exchange of $x,z$ leaves the label fixed. A character odd in the $x$ half-period must have an odd residue in $x$ modulo four. If the $z$ residue is odd too, independent reflections give at least four characters. If it is even, the two signs in $x$ together with their images under exchanging $x,z$ again give at least four. For $1\le m\le3$ the multiplicities $d_m=2,1,2$ are all smaller than four. Thus every such level has positive half-period sign. The same holds for $(0,0,m)$ by exchanging $x,y$ in the orbit argument, and the vacuum character is even by reflection.

Take $t,x\to\infty$ at fixed ratio with $y,z$ fixed and divide by $\exp(\kappa tx/(yz))$. Only $l=0$ survives by absolute convergence of the unsigned product. Write $v=ty/(xz)$, $w=tz/(xy)$. The shift identity $Z_2(t,x,y,z)=Z_2(x/2,2t,y,z)$ implies
$$
 \begin{split}
 F(v,w)&=\sum_{m,n\ge0} A_{mn}\,
                e^{(\kappa-\pi m)v+(\kappa-\pi n)w}
             = F(1/(4w),1/(4v)),\\
 |A_{mn}|&\le d_m d_n,\qquad A_{m0}=A_{0m}=d_m\quad(0\le m\le3).
 \end{split}
$$
For the diagonal $v=w$ one may just set $y=z$ above the rectangular threshold after the continuation of the assignments.

Choose $a=2/5$, $b=5/8=1/(4a)$. For $m+n\ge1$ every exponential decreases in the change from $(a,a)$ to $(b,b)$. Put
$$
 \Phi(s)=e^{\pi s/6}(1+4q+2q^2+4q^3),\qquad q=e^{-\pi s}.
$$
The known coefficients contribute $\Phi(a)-\Phi(b)$ including the vacuum. Bounding all others by negative unsigned multiplicities yields
$$
 F(a,a)-F(b,b)\ge2[\Phi(a)-\Phi(b)]-B(a)^2+B(b)^2
    >2(2.9501-2.2360)-3.7083+2.3722=0.0921.
$$
This contradicts the required equality.

The [arithmetic check](scripts/wilson_pressure_dynamics.py) uses rational bounds on the exponentials and the inverted series at $1/a,1/b$. For $u>1$ and $q=e^{-\pi u}$, it uses
$$
  1+2q\le e^{-\kappa u}B(u)
       \le(1+2q+2q^4/(1-q))(1-q^2)/(1-2q^2)
$$
by the Gaussian tail and the product bound from GBR1185. Run `python3 -B scripts/wilson_pressure_dynamics.py` to reproduce [the record](data/wilson_pressure_dynamics.json), including the pressure comparison algebra. The script does not estimate any large-volume Wilson partition function.
