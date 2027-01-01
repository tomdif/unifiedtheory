# A directional pressure test for a physical gap with no smallness condition on the inverse-log coefficient

24 December 2026 AST · Conditional proof for review · [Averaged rectangles](WILSON_SCALE_CURRENT.md) · [Shifted clocks](WILSON_DIRECTION_TEST.md) · [Physical pressure data](WILSON_PRESSURE_DYNAMICS.md)

## 1. Statement

Use one common physical extraction of periodic isotropic four-dimensional $SU(2)$ Wilson integrals at the actual bare coefficients. Assume the one-reference pressure bound [A6](../yang_mills_mass_gap/circle/plaquette_gap_20261211/physical/gap/directions.md) and the resulting rectangular setting of [K1344](../yang_mills_mass_gap/circle/plaquette_gap_20261211/physical/swarm/sign/thermal_four.md). In particular at real lengths above a fixed threshold $R$, the **bulk-subtracted** partition function has the symmetric positive integer-multiplicity readings
$$
           Z(t,X)=\sum_j e^{t\eta_j(X)},\qquad h(X)=\max_j\eta_j(X)\ge0 .
$$
Use the [individual-level comparison](WILSON_SCALE_CLOSURE.md#3-transport-when-all-three-spatial-lengths-vary), the [planar pressure inequality](WILSON_PRESSURE_DYNAMICS.md#2-a-triangular-pressure-comparison) and the ordinary Wilson translation and diagonal transfers on the compatible meshes of [the directional test](WILSON_DIRECTION_TEST.md#2-removing-one-displacement-while-keeping-the-others). The same physical lengths must give the prescribed rectangular limit after rounding to multiples of any fixed integer. This is automatic for the common continuous rectangular extraction by squeezing nearby shapes. All shifted comparisons will be eliminated at fixed shapes before taking any large-length limits.

Write $p_j$ for log partition per four-volume above bulk with $j$ finite lengths and $4-j$ infinite ones. For $L=L_0 e^u$, $L_0>R$, set
$$
  a(u)=L^4p_1(L),\qquad c(u)=L^4p_3(L,L,L)=Lh(L,L,L),
                  \qquad W(u)=Z(L,L,L,L).
$$
Thus $0\le a\le c$. The first function is $L^3$ times the infinite-spatial-volume log thermal trace per spatial volume in Perron units. The second uses three finite periods.

**Proposed theorem.** The following two bounds together suffice for an exponential separation above finitely many levels on large comparable rectangles.
$$
 \boxed{\displaystyle
       c(u)=O(1/u),\qquad \int_0^U a(u)\,du=o(\log U) .}             \tag{1}
$$
There is **no smallness restriction** on the constant in the first hypothesis. The second holds, for example, if $u\,a(u)\to0$, or if $\int_{L_0}^{\infty}t^3 p_1(t)\,dt<\infty$. In the first hypothesis one can use $L^4 p_2(L,L)=O(1/u)$ by $(L^2c)'\le6L^5p_2(L,L)$ in the length variable. This test supplements the [earlier $0.75303$ criterion](WILSON_SCALE_CURRENT.md#1-claim-and-scope), which needs no extra assumption on $a$.

The spectral conclusion, with $r=\min X$ and $\max X\le4r$, is that for some $k\ge1$, $\mu>0$ and all sufficiently large $r$,
$$
       \max_{j\le k}r|\eta_j(X)|\le e^{-\mu r},\qquad
                                      \eta_{k+1}(X)\le-\mu.        \tag{2}
$$
An absent next exponent means $-\infty$. The [field and ordered-limit hypotheses of D216–21](../yang_mills_mass_gap/circle/plaquette_gap_20261211/physical/thermo/plateau.md#4-what-this-gives-for-local-fields) are separate inputs to exclude positive reconstructed energies accumulating at zero. The result allows a vacuum cluster. **Neither inequality of (1) has been proved for the required weak-coupling family here.**

The point of the proof is that growth of a nearly flat cube trace forces an excess on a rectangle with two long sides. A positive *linear* combination of translated partition functions detects that excess. Taking an average of logarithms instead would require an additional sign estimate.

## 2. Scale averaging

We give the quantitative intermediate claim. Suppose $c(u)\to0$ and put
$$
 A(U)=\int_0^U c(u)\,du,\qquad A_1(U)=\int_0^U a(u)\,du,\qquad
 B(u)=\max_{0\le v\le u} W(v).
$$
Along a sequence $U\to\infty$ with $A(U)\to\infty$ assume
$$
                  \frac{\log B(U)}{A(U)}\to\sigma,\qquad
                        \frac{A_1(U)}{A(U)}\to\alpha.
$$
For every two integers $K\ge16,\ J\ge2$,
$$
 \boxed{\displaystyle
  \frac{\sigma}{4}(1-2/K)
      \le \frac{120}{K}+\frac{K}{J}(9+8\log J)
                           +\alpha(1+11K^3 J).}                   \tag{3}
$$
In particular $\alpha=0$ implies $\sigma=0$, by sending $J$ and then $K$ to infinity.

Here are the averaging details. Use the construction of [normalized shapes, §2](WILSON_SCALE_CURRENT.md#2-normalized-shapes). Select $\ell\to\infty$ with $A(\ell)=o(A(U))$ and denote by brackets integration from $\ell$ to $U$ divided by $A(U)$. At the current $u$ let
$$
 z(u,\mathbf t)=Z(L\mathbf t)/B(u),\quad w(u)=W(u)/B(u),\qquad
     F_U(\mathbf t)=\langle z(u,\mathbf t)-w(u)\rangle .
$$
On any fixed compact box of positive lengths the lower cutoff eventually makes these expressions meaningful. We record the argument since normalization matters for the shifted comparisons.

* The clock derivatives of $\log Z$ are bounded above by the corresponding $h$. At a cube, $W'\le4cW$. Thus $b=\log B$ is locally absolutely continuous with $0\le b'\le4c$, supported up to a null set on $W=B$. In particular $0\le\sigma\le4$.
* On $[1/D,D]^4$ put $p=c(u-\log D)$. Pressure monotonicity bounds each dimensionless top exponent by $D^7 p$. Integrating along coordinate paths gives $w(u+\log D)e^{-C_D p}\le z\le w(u-\log D)e^{C_D p}$. In particular $z\le1+o(1)$ uniformly on the tail. The averages of fixed translates of $c,a$ converge to $1,\alpha$ respectively, and $\langle p^2\rangle=o(1)$. Translated differences of $w$ telescope up to bounded endpoint integrals. Hence $F_U$ is locally bounded.
* Separate convexity gives local uniform secant bounds. In any clock $s$ write $E_j=-L\eta_j(LX)$. The negative part is bounded by $C_Dp$. The secants and the derivative formula imply
$$
       \left\langle B^{-1}\sum_j |E_j|e^{-sE_j}\right\rangle=O_D(1).
                                                                    \tag{4}
$$
Here and in such formulas the negative part bound refers to each energy. The sum of the negative contributions to the first moment costs at most $C_D pz$ before averaging. Earlier clocks give the corresponding local bounds on all higher absolute moments. Local compactness and approximation by short secants give, along a subsequence, $F_U\to F$ and convergence of the first derivatives locally uniformly. The limit is symmetric, $C^1$, separately convex and $F(\mathbf1)=0$.
* At record times $z(u,\mathbf 1)=1$. Separate convexity and the upper bound $1+o(1)$ on each larger box force $z\to1$ uniformly on compact boxes at records. Indeed write each coordinate of $\mathbf1$ as a convex combination of the desired coordinate and a point on the opposite side in a larger box, with weight bounded below on the desired value. Now $\sum_i t_i\partial_i z=\partial_u z+b'z$. Average this equality. The endpoint term vanishes and $\langle b'z\rangle\to\sigma$ by record convergence. Thus
$$
       \sum_i t_i\partial_i F=\sigma,\qquad
                   \partial_i F(\mathbf1)=\sigma/4.               \tag{5}
$$

All these steps also hold if the chosen sequence is not a sequence of record times.

## 3. Two long sides force a signal

For $t\ge1$ put $f(t)=F(t,t,1,1)$. We claim
$$
       f(t)-t f'(t)/2\le-\sigma/4,\qquad
       F(x,y,1,1)\ge (\sigma/4)(xy-1)\quad(x,y\ge1).               \tag{6}
$$
To see the first inequality, operate the first clock while changing the second side from $1$ to $t$. With $0<\delta<1/2$ and $E(x)=-L\eta_j(Lx,L,L)$, [the individual bound (7)](WILSON_SCALE_CLOSURE.md#3-transport-when-all-three-spatial-lengths-vary) gives
$$
             |E'(x)|\le E(x)/(x-\delta)+C_{t,\delta}p,\qquad
                    p=c(u+\log\delta),\quad 1\le x\le t.
$$
This follows by using $\delta L$ as the earlier length. The normalized top exponent for the rectangle at $\delta L$ costs at most $\delta^{-3}p$. The restored planar slope costs at most a constant times the same bound. The ranks are locally absolutely continuous. After adding $C'_{t,\delta}p$ to $E(x)$ one can make the quantity nonnegative with absolute derivative at most itself divided by $x-\delta$. Consequently, with $r=E(1)$,
$$
           t E(t)\ge q r-C''_{t,\delta}p,\qquad
              q=\frac{t(1-\delta)}{t-\delta}\in[1/2,1].
$$
There is a corresponding upper bound $t E(t)\le C_t|r|+C_{t,\delta}p$.

For $g(v)=(1+v)e^{-v}$, $g'(v)=-v e^{-v}$. For $r>0$ the upper bound on $g(tE(t))-g(qr)$ is $C_{t,\delta}p(r+p)e^{-r/4}$. In fact a point to the right of $qr$ costs nothing, and on the interval of length $O_{t,\delta}(p)$ to its left this is the derivative estimate. For $r\le0$ both arguments are $O_{t,\delta}(p)$ and $C_{t,\delta}p^2$ suffices. Sum, divide by $B$ and average, first at fixed $\delta$. The error tends to zero by (4), the local bound on $z$ and $\langle p^2\rangle=o(1)$. The expression for $g$ is exactly the insertion for $F_U-s\partial_s F_U$ after the same subtraction of $w$ on both sides. This proves
$$
        F(t,t,1,1)-t\partial_1 F(t,t,1,1)
                   \le F(q,1,1,1)-q\partial_1 F(q,1,1,1).
$$
Take $\delta\downarrow0$ and use (5). This proves the first part of (6). Integrate $(f(t)/t^2)'\ge\sigma/(2t^3)$ to obtain $f(t)\ge(\sigma/4)(t^2-1)$ and then $f'(t)\ge\sigma t/2$. For $x\ge y$ use separate convexity to bound $F(x,y,1,1)$ below by $f(y)+(x-y)f'(y)/2$. This proves the second part. We will use also
$$
    F(v,1,x,y)\ge (\sigma/4)(xy-1)-(1-v)xy
                     \quad (0<v\le1,\ x,y\ge1).                    \tag{7}
$$
Indeed $\partial_1 z\le z\,xy\,c(u)$ by pressure monotonicity, so $\partial_1 F\le xy$.

## 4. The large-side upper bound

For each fixed $v>0$,
$$
  F(v,1,x,y)\le vxy\,H(v)+O_v(x+y+1),\qquad x,y\ge1,
 \qquad H(v)=
 \begin{cases}
       v^{-2}+\alpha v^{-4} & (v\le1),\\
       v^{-2}+\alpha & (v\ge1).
 \end{cases}                                                       \tag{8}
$$
First bound $P_2(v,1)=L^4p_2(Lv,L)$. For $v\le1$ the [planar pressure inequality](WILSON_PRESSURE_DYNAMICS.md#2-a-triangular-pressure-comparison) at the smaller side $vL$ gives
$$
       P_2(v,1)\le v^{-2}c(u+\log v)+v^{-4}a(u+\log v).
$$
For $v\ge1$ it gives $P_2(v,1)\le v^{-2}c(u)+a(u)$. Thus the upper limit of the average is at most $H(v)$. For $y\ge1$, apply the same comparison to $P_3(v,1,y)=L^4p_3(Lv,L,Ly)$ in $y$ with starting length $L$. This gives $P_3(v,1,y)\le P_2(v,1)+y^{-2}P_3(v,1,1)$. The average of the last pressure with arguments $(v,1,1)$ is bounded solely in terms of $v$. The largest exponent in the $x$ clock therefore gives
$$
          \partial_x F(v,1,x,y)\le vy H(v)+C_v/y .
$$
Here we used $z\le1+o(1)$ on every fixed box **before** letting $x,y$ grow. The bound on the limit has the stated constants for all $x,y$. Integrate first from $1$ to $y$ at $x=1$, then from $1$ to $x$ at the final $y$, using symmetry in the last two coordinates. This proves (8).

## 5. Translated traces give a linear inequality

We detail the order of comparison. Fix $K,J$ as in (3), choose $s=1/(KJ)$, and take an integer $v\ge2$ as the late clock. The spatial sides in units of the current $L$ are $1,X,Y$ with $X=C_1 M,Y=C_2 M$ for suitable integers $C_1,C_2$, and $M$ a positive integer taken large **after** the averaging limit. Draw a displacement on the last two axes
$$
             \mathbf d=(s(I_1-I'_1),s(I_2-I'_2))
$$
with all four indices independent uniform on $0,\ldots,J-1$. Denote the finite-cutoff partition function with temporal generator $(r,0,\mathbf d)$ and these spatial sides by $Q_r(\mathbf d)$, including the same bulk subtraction per site. Round $L$ in ticks to a sufficiently divisible multiple so that all specified lengths and clock comparisons are exact. The common rounded unit is used in every term of a finite comparison.

For $\theta=(v-1)/(v-s)$ the ordinary spectral decomposition gives
$$
   \mathbb E_{\mathbf d} Q_1(\mathbf d)\ \le\
       \theta\,\mathbb E_{\mathbf d} Q_s(\mathbf d)
        +(1-\theta)\,\mathbb E_{\mathbf d} Q_v(\mathbf d).          \tag{9}
$$
Each translation character has nonnegative average by the independent difference construction. Each positive eigenvalue to the clock power is convex in that clock, including the bulk normalization. This proves (9) for the partition functions without any sign hypothesis on their logarithms.

Use the geometry of [the shift comparison](WILSON_DIRECTION_TEST.md#2-removing-one-displacement-while-keeping-the-others). We restate it to specify the linear substitutions in (9). Each shift may first be reflected to nonnegative coordinates.

* For the late clock drop the shift using the ordinary positive transfer. For the short clock write $z=\max_i|d_i|$. If zero keep the ordinary shape. Otherwise with $X_i$ the corresponding wide side take $q=X_i/z$ integral. Replace its spatial generator by $q$ times the temporal generator minus that spatial generator. Read the $z$ coordinate as clock and drop the translation on its transverse quotient. In the original time direction the remaining length is $qs$, with another translation that can be dropped by the ordinary transfer. The result is bounded by the ordinary partition function on $(z,1,qs,X_{\rm other})$. The four-volume is unchanged. The unmodified transverse periods and these generator replacements use only large nondegenerate lattice quotients.
* For a lower bound on the middle clock, start at $t=1$. To remove the next positive displacement $z$ along side $X_i$ set
$$
       U=(t+z)/2,\quad V=(t-z)/2,\quad
       r=V/2,\quad l=X_i t/(t+z),\qquad e=4z/(t-z).
$$
The remaining displacement vector is denoted by $y$. Make the new transverse generator $(l,-l,0)$ by taking $X_i/(t+z)$ times the current temporal generator $(t,z,y)$, subtracting the $i$ period and removing the resulting multiples of the later periods. In the diagonal direction $(1,1)$ the clock is $U$ and the fixed closing is $V(1,-1)$ together with $y$. At clock $V$ with this closing, the first generator is $(t-z,0,y)$. Subtracting $l/(t-z)$ times this generator from $(l,-l,0)$ and clearing later periods gives the ordinary side $l$. The new time is $t-z$. At the **unshifted** earlier diagonal clock $r$, subtracting $l/r$ diagonal periods from $(l,-l,0)$ gives the side $2l$. Dropping the remaining ordinary shift bounds the earlier trace by the ordinary rectangular one with time $r$, side $2l$ and the other sides unchanged.
* These operations require $X_i/(t+z),l/(t-z),l/r$ integral and the indicated multiples of $y$ divisible by the later spatial periods. Choose $C_2$ first and then $C_1$ sufficiently divisible for all finitely many rational data, also including the short-clock choices of $q$. The second removal does not require removing a shift on the already shortened first side. The common length in ticks can then be chosen sufficiently divisible for all heights, parities and powers in the comparisons. None of these integers depends on $u$.

By [the return inequality A3](../yang_mills_mass_gap/circle/plaquette_gap_20261211/physical/gap/return.md#2-closing-with-a-shift), the current shifted partition $Q$, the next one $Q'$ with one displacement removed, and the rectangular upper bound $Z'$ on the earlier trace obey
$$
        Q\ge (Q')^{1+e}(Z')^{-e}
                      \ge (1+e)Q'-e Z' .                           \tag{10}
$$
The scalar inequality is the tangent at one for $x^{1+e}$. Here $U=(1+e)V-er$, so the bulk factors cancel in the first comparison. In (10) all terms represent actual partition functions with the common per-site subtraction.

Substitute (10) for at most two removals on the left of (9) and the ordinary upper bounds on the right. Both sides now use only rectangular data. All operations are linear with coefficients **summing to one on each side**. Take the rectangular mesh limit. Then divide by $B(u)$, subtract $w(u)$ on each side and average in $u$. Thus the very same inequality between rectangular combinations holds for $F$. No shifted limit, common logarithm of shifted traces, or interchange between the wide-box and mesh limits has been assumed.

## 6. Finishing the bound

Divide by $XY$, then let $M\to\infty$. The final middle shape has time at least $1-2/K$ and product of wide sides at least $(1-2/K)XY$. The positive multiplier is at least one and at most $(1+5/K)^2$. By (7) its contribution is at least
$$
       \frac{\sigma}{4}(1-2/K)-(1+5/K)^2(2/K)
$$
in the lower limit. In each earlier rectangle $r\ge1/5$, $r\le1/4$ and the product of wide sides is at most $2XY$. The upper bound (8) costs $2(r^{-1}+\alpha r^{-3})\le 10+250\alpha$. Thus a valid lower bound for the whole left side is
$$
       \frac{\sigma}{4}(1-2/K)-120/K-3000\alpha/K .                 \tag{11}
$$
Indeed $e\le5/K$, the total multiplier of earlier costs is at most $(1+5/K)^2-1$, and $K\ge16$. For the numerical constant $120$ use
$$
  2(1+5/K)^2+10(10+25/K)\le15241/128<120 .
$$
The bound on the shortened product follows by multiplying $t/(t+z)\ge(t-z)/t$ along the successive clocks.

For the early clock each shape costs at most $s H(\max(s,z))$ in the upper limit by (8) and the volume factor. A grid point has probability at most $1/J^2$. There are $8j$ points with $z=js$, $j\ge1$. The grid average therefore costs at most
$$
 \frac{K}{J}\left(1+8\sum_{j=1}^{J-1}1/j\right)
       +\alpha K^3 J\left(1+8\sum_{j=1}^{J-1}1/j^3\right)
 \le \frac{K}{J}(9+8\log J)+11\alpha K^3J .                        \tag{12}
$$
For the second inequality use $\sum_{j\ge1}1/j^3\le1+1/8+\int_2^\infty x^{-3}dx=5/4$. The late cost is at most $v^{-1}+\alpha v$, with multiplier $(1-s)/(v-s)\le1/v$. Letting $v\to\infty$ proves the claimed vanishing when $\alpha=0$.

To obtain the exact coefficient in (3) for $\alpha>0$ we absorb the last term of (11) into the slack of (12). Using $1+1/8+1/27+\int_3^\infty x^{-3}dx<1.22$ in the cubic series gives $1+8\sum j^{-3}<10.76$, and $3000/K\le0.24 K^3 J$ for $K\ge16,\ J\ge2$. This proves (3).

## 7. The gap implication

Under (1), $A(U)=O(\log U)$ and $A_1(U)=o(\log U)$. If $\log B(U)$ were not $o(\log U)$, then along a subsequence with $\log B(U)\ge\epsilon\log U$, the estimate $\log B(U)\le\log W(0)+4A(U)$ would give $A(U)\gtrsim\log U$. Pass to a further subsequence with positive $\sigma$ and $\alpha=0$. This contradicts (3). Thus
$$
          W(u)\le B(u)=u^{o(1)},\qquad c(u)W(u)\longrightarrow0 .
$$
At a point with $W'\ge0$ the total positive-energy cost $\sum_{E_j>0}E_j e^{-E_j}$ is at most $cW$, by (5)'s finite-scale clock identity on a cube. The total excess above one of the terms with $E_j\le0$ is also at most $cW$. The terms with $E_j>1$ contribute at most $cW$, and the total deficit from one on $0<E_j\le1$ is at most $e\,cW$. Thus $W$ is within $(2+e)cW$ of an integer at every such point. An unbounded differentiable $W$ must cross arbitrarily large half-integers from below. This contradiction bounds $W$. Apply [K1345–46](../yang_mills_mass_gap/circle/plaquette_gap_20261211/physical/swarm/sign/thermal_four.md#1-assumptions-and-conclusion) with $c\to0$ to get (2).

The argument also works if $\int_0^U c=O(\log U)$ and $c(u)=O(u^{-\delta})$ for some $\delta>0$ in place of the first bound in (1). In that variant $cW$ still vanishes, and all preceding estimates are unchanged.


## 8. Checks and scope

The [exact replay](scripts/wilson_directional_growth.py) uses integer and rational arithmetic. The [record](data/wilson_directional_growth.json) includes 5,069 signed displacements and 9,904 diagonal steps on five finite grids, checking the period identities, multiples of later periods, clock powers, volumes and coefficients. In a separate product of two symmetric cyclic transfers, 32 of 81 individual convexity differences are negative while the average is positive. The same test checks 3,080 multiplicative and affine returns. These are tests of the comparison, with no Wilson data fitted.

The [Lean file](UnifiedTheory/Audit/WilsonDirectionalGrowth.lean) and its [axiom check](scripts/CheckWilsonDirectionalGrowth.lean) cover 21 algebraic deductions, including the volume and loss estimates and the final absorption. They use only the usual Lean axioms. The spectral, compactness, geometry and integration arguments in this note are mathematical proofs for review and require independent scrutiny.
