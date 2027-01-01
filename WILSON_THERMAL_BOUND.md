# How much Wilson thermal information survives when one quarter of the links are hidden?

21 December 2026 · Research draft · [Scalar checks](UnifiedTheory/Audit/WilsonThermalBound.lean) · [Program](scripts/wilson_thermal_bound.py) · [Record](data/wilson_thermal_bound.json)

**Result.** On the ordinary isotropic four-dimensional $SU(2)$ Wilson torus, the conditional information in the logarithmic-time test of the companion mass-gap project can be recovered, in its ordered limits, from any of four complementary spatial link records at each of three cuts. Each record omits a quarter of the links throughout a time slab of vanishing physical thickness. The three omitted sets can be chosen independently. No plaquette is removed from the action.

The estimate uses the geometry of unit quaternions. For a single link in arbitrary prescribed spatial surroundings, the worst logarithmic cross ratio over three time steps is at most $3b+O(\log(2+b))$ at Wilson coefficient $b$. This improves the $4b$ estimate from a single step. On the trajectory $b/\log D\to11/(3\pi^2)$, the number of fine ticks needed to suppress direct transmission through all hidden paths can therefore be taken as $D^{0.557267}$ for sufficiently large $D$. The corresponding sufficient threshold from the single-step estimate is $2c_G=22/(3\pi^2)\approx0.743022013$.

**What remains.** This bounds one source of dependence with a power saving in **mesh size**. The required saving in **physical volume** remains open. In particular the resulting records contain data from many nearby times. They can carry more raw coordinates than a single complete cut. The result says that any obstruction to the entropy test is visible after each of the specified omissions.

**Further comparison.** The [logarithmic strip proof](WILSON_LOG_STRIP.md) bounds the spectral loss on the stationary cut directly. The [wall observation](WILSON_WALL_STRIP.md) omits all spatial box interiors in a slightly thicker strip.

## 1. The finite inequality

Let $s=PD$ be an even integer at least four. The time period and all three spatial periods are $s$ ticks, with $D$ ticks per physical unit. Use normalized Haar measure and price $b(1-\operatorname{Tr}U_p/2)$ per face in every orientation, $b>0$. Let $X_j$ be the spatial links at tick $j$ and write
$$
 J(r,u)=I(X_0;X_r\mid X_{r+u})
$$
in nats. This is the increment of the companion project's *Only the information lost in one physical time step*, equations D249–260 in [loss.md](../yang_mills_mass_gap/circle/plaquette_gap_20261211/physical/thermo/loss.md) in the adjacent checkout.

Choose integers $h\ge1$, $u>h$, $r>2h$ and $s-r-u\ge r$. Write $t=r+u$. Use the following slabs including both endpoints.

| Record | Times | Omission |
|---|---|---|
| $A$ | $[0,h]$ | One color |
| $B$ | $[r-h,r]$ | One color |
| $R$ | $[t-h,t+h]$ | One color |

A color is fixed throughout its own slab. On each slab keep the spatial links of the other three colors and the intervening temporal transports. Equivalently parallel transport the retained spatial links to one common time in the slab and take the orbit under spatial site gauges there. This gauge-invariant version gives the same information, as explained in §2. Put $\widehat J=I(A;B\mid R)$.

Define
$$
\begin{aligned}
 m&=3s^3/4,\qquad \tau=hJ(r-2h,1),\\
 L_3&=3b+6+4\log 8+6\log(1+2b),\\
 e_h&=4bm\min\left\{(\tanh b)^{h-1},
       [\tanh(L_3/4)]^{\lfloor(h-1)/3\rfloor}\right\}.
\end{aligned}
$$
Then the two errors have separate bounds
$$
 \boxed{J(r,u)-2\tau-6e_h\ \le\ \widehat J\
                     \le J(r,u)+3\tau+2e_h.} \tag{1}
$$
The $e_h$ term controls hidden paths even with arbitrary endpoint weights. The $\tau$ term pays for moving an observation by at most two slab widths. The finite comparison uses neither a spectral gap nor a pressure hypothesis.

## 2. Why the omitted links separate

Index the three spatial axes cyclically by $i=0,1,2$. Given an offset $z\in\{0,1\}^3$ of even parity, omit the positive $i$-link based at $x$ precisely when
$$
 x_{i+1}+z_{i+1}=0\pmod2,\qquad
 x_{i+2}+z_{i+2}=1\pmod2 .
$$
The two transverse conditions fix two offset bits and even parity fixes the third. Each link thus has a unique color. In a face in axes $i,i+1$, the last bit decides which of the two edge directions can qualify. Exactly one of that pair qualifies. Each color has $m$ links. This is also the largest possible number if every spatial plaquette is to contain at most one omitted link, by counting the four incidences per link.

To work with ordinary link variables first include the temporal transports in the record. Integrate the action conditional on a fixed retained record. On each hidden link trajectory use those transports to choose temporal gauge. Every spatial face now contains a single unfixed link. Writing the link as a unit quaternion $x_j\in S^3$, its spatial log weight is linear, $bH_j\cdot x_j$ up to a constant with $|H_j|\le4$. Left and right multiplication by fixed unit quaternions and inversion preserve the Euclidean norm. The temporal terms are $b x_j\cdot x_{j+1}$. The interior integrations therefore give a **product of one-link kernels** between the two hidden endpoints. The remaining spacetime may couple all the hidden links on either side.

The raw record, up to invertible changes of variables, consists of temporal transports and the array of spatial links parallel transported to the first tick. Gauges at all noninitial slab times change the transports transitively without changing this array. Haar invariance makes the transports independent uniform variables conditional on the arrays in all three disjoint slabs. The remaining independent spatial gauge group at each slab acts on its array by a common site transformation at all times. Conditional on the three separate orbits the representative choices have the product of the uniform orbit laws by compact group invariance. Discarding these independent randomizations preserves $\widehat J$. The proof of (1) below uses the raw version, so there is no need to fix representatives in a conditional bridge.

## 3. A three-step bound for arbitrary neighboring links

For a positive kernel $K$ let
$$
 \Delta(K)=\sup_{x,x',y,y'} \log
 \frac{K(x,y)K(x',y')}{K(x,y')K(x',y)} .
$$
Multiplication by arbitrary positive functions at either end does not change $\Delta$. One temporal factor has $\Delta=4b$. Consider three successive factors with arbitrary fields $H_1,H_2$ as above, integrating the two interior quaternions. We claim $\Delta\le L_3$.

**Exchanging two endpoint assignments.** For the two direct assignments choose maximizing paths $a_i,b_i$ at indices $0,\ldots,3$ with the specified endpoints. In this paragraph use $b_i$ for a path coordinate. Let $s_i=(a_i+b_i)/2$ and $v_i=(a_i-b_i)/2$. Then $s_i\perp v_i$ and $|s_i|^2+|v_i|^2=1$. Keeping $s_i$ fixed preserves the sum of both spatial field contributions. In the sum of kinetic exponents divided by the coefficient, the only varying part is
$$
 2(D_0+C_0),\qquad
 D_0=v_0\cdot v_1+v_2\cdot v_3\le2,\qquad C_0=v_1\cdot v_2\le1 .
$$

Let $v_1=p u$, $v_2=q w$, where $u,w$ are unit vectors and $p,q\ge0$. Choose unit $a,c$ along $s_1,s_2$ respectively, so $a\perp u$ and $c\perp w$. If a vector vanishes, complete the orthonormal pair arbitrarily. Take a unit $n$ perpendicular to $a,u,c$. This uses the four real quaternion coordinates. Project $n$ onto the complement of $c,w$ and normalize to a unit $n'$ there. Then
$$
 n\cdot n'=\sqrt{1-(n\cdot w)^2}\ge |u\cdot w|,
$$
by Bessel's inequality for $n,u$. In the zero projection case choose any such $n'$, since $u\cdot w=0$.

Replace the differences by
$$
 v'_0=v_0,\quad v'_1=v_1/2\pm(\sqrt3/2)p n,\quad
 v'_2=-v_2/2\pm(\sqrt3/2)q n',\quad v'_3=-v_3
$$
using the same sign twice. The new paths $s_i\pm v'_i$ are unit and have exchanged final endpoints. Averaging the varying kinetic part over the two choices gives
$$
 D_0-C_0/2+3p q(n\cdot n')/2\ \ge\ D_0+C_0 .
$$
Thus one choice costs at most $D_0+C_0\le3$ in units of the coefficient. For two constant antipodal paths and zero field the constructed loss is exactly three.

**From maxima to Haar integrals.** Bound each direct integral by the exponential of its maximum. Around each of the four constructed interior quaternions integrate independently over its angular cap of radius $\delta=(1+2b)^{-1/2}$. Its normalized volume is
$$
 (2/\pi)\int_0^\delta\sin^2 x\,dx\ge\delta^3/8
$$
by $\sin x\ge5x/6$ on $[0,1]$. Its conditional mean is the central vector times a factor $z\ge1-\delta^2/2$. In one path the two exterior bonds and both fields lose at most $10b(1-z)$ in expectation. The middle bond loses at most $b(1-z^2)$. Together these are at most $6b\delta^2\le3$. Jensen's inequality on each crossed integral now costs six for the pair, in addition to $3b$ for the exchange and $4\log(8/\delta^3)$ for the volumes. This proves the claim uniformly in the fields.

## 4. From paths to conditional information

For positive functions $f,g$ let $d(f,g)=\operatorname{osc}\log(f/g)$. A kernel of diameter $\Delta$ satisfies
$$
 d(Kf,Kg)\le\tanh(\Delta/4)\,d(f,g).
$$
Indeed interpolate $g(f/g)^v$ for $0\le v\le1$. Differentiating the log integral gives the expectation of $\log(f/g)$ against the tilted row. Between any two normalized rows the likelihood ratio has range $[l,u]$ with $u/l\le e^\Delta$. Its total variation distance is at most $(1-l)(u-1)/(u-l)\le\tanh(\Delta/4)$ by the chord bound for the positive part, with distance zero for equal rows. Integrate the derivative difference.

Start at one end with two rows of a single temporal factor and apply this contraction over the remaining $h-1$ steps, individually or in triples. Any spare steps are nonexpanding. The diameters add over independent factors, giving $e_h$ for all hidden paths on a slab of length $h$, and at most $e_h$ for any longer slab.

**Separation rule.** Suppose two sets of exterior variables are connected only through already observed slabs. Conditional on those records their joint density has the form
$$
 L(x)\,K(x,y)\,Q(y)
$$
up to normalization, where the intervening hidden path kernels form $K$. The two sides $L,Q$ can be arbitrary, including restrictions from further conditioning within each side. If $\Delta(K)\le E$, multiply the cross-ratio inequality by the side weights and integrate over the other pair of endpoints. The joint density is at most $e^E$ times the product of its marginals. The conditional mutual information is thus at most $E$, also after discarding any variables separately on the two sides. Two disjoint connecting slabs cost the sum of their diameters. In particular the central cut $X_t$ communicates with the exterior of $R$ by two length-$h$ pieces after $R$ is known, so its remaining information is at most $2e_h$.

## 5. Proof of the sandwich

Write $C=X_t$, and let $A_*,B_*$ include **all** links in their respective slabs. The following elementary identities also specify where the error from moving cuts arises. For the positive physical Wilson transfer $K$ on the spatial Haar space put $H_j=\mathbb E\log K^j(X_0,X_j)$, including the diagonal at $j=s$, and $d_j=H_j-H_{j+1}$. The conditional densities on the ring give
$$
 J(r,u)=H_r-H_{r+u}-H_{s-u}+H_s,\qquad
 J(r,1)=d_r-d_{s-1}.
$$
The inner second differences of $H$ are conditional informations between cuts given their two neighboring outer cuts, by the same bridge formula. The last is $J(s-2,1)$. Hence $d_j$ decreases, $J(j,h)\le hJ(j,1)$, and $J(j,1)$ decreases in $j$. A second outer cut on the opposite arc can only reduce the increment here. Indeed, given the two original outer cuts the middle point is independent of the extra cut. Apply the chain rule.

In particular
$$
 I(A_*;B_*\mid C)=J(r-2h,u+h)\le J(r,u)+2\tau . \tag{2}
$$
The equality follows by the two nearest full cuts, since $C$ blocks the opposite arc. The difference of the two $J$ values is the sum of $2h$ decrements starting at $r-2h$ less two sums of $h$ decrements starting at $r+u-h$ and $s-u-h$. Bound each difference by $J(r-2h,1)$.

To change the conditioning record use the exact chain rule
$$
\begin{aligned}
 I(U;V\mid R)-I(U;V\mid C)
  ={}& I(U;R\mid V,C)-I(U;R\mid C)\\
     &+I(U;C\mid R)-I(U;C\mid V,R).
\end{aligned} \tag{3}
$$

* **Upper bound.** Enlarge $A,B$ to $A_*,B_*$. In (3) the first positive term is at most $J(s-t-h,h)\le\tau$. Given $B_*,C$, the half of $R$ before $C$ lies on the independent arc. For the other half use the two cuts at $t+h$ and zero, with $C$ and $X_{r-h}$ as outer cuts. The other positive term is at most $2e_h$ by §4. Combine with (2).
* **Lower bound.** First take $U=X_0$, $V=X_r$ in (3). The first negative term is bounded in magnitude by $J(t-h,h)+J(s-t-h,h)\le2\tau$. To see this enlarge $R$ to its full slab, expose $X_{t-h}$ first and $X_{t+h}$ second, and use the two-outer-cut comparison for the second term. The last negative term costs at most $2e_h$ by the same separation rule even with $X_r$ known.
* Now enlarge the left variable by $A$ and then the right by $B$, each time applying the chain rule. The extra costs to bound $I(X_0;X_r\mid R)$ by $\widehat J$ are $I(X_0;X_r\mid A,R)$ and $I(A;X_r\mid B,R)$. In each case the observed slabs separate the two arcs by lengths $h$ and $2h$, costing at most $2e_h$ each. This proves (1).

The asymmetric use of (3) is important. It charges the displacement of the conditioning record to the **long** distance from $X_0$. There is no need for a pressure estimate at the short distance $u$.

## 6. Consequence for the weak-coupling test

For the D249 application take $s=PD\in4\mathbb N$, $r=D\lceil a\log P\rceil$, $u=D$, and $b/\log D\to c_G=11/(3\pi^2)$ at each fixed large $P$. For any fixed $3c_G/2<\alpha<1$ take $h=\lceil D^\alpha\rceil$. Since $1-\tanh(L_3/4)\ge e^{-L_3/2}$,
$$
 e_h\le 4bm\exp[-\lfloor(h-1)/3\rfloor e^{-L_3/2}]
       =O(D^{-M})\qquad\text{for every fixed }M .
$$
This is uniform over the choices of omitted colors. With only the one-tick estimate the sufficient threshold would be $\alpha>2c_G$. The constants matter at finite mesh. The [scale check](data/wilson_thermal_bound.json) uses $P=8$, $b=c_G\log D$ and target $e_h\le1/D$. The one-tick bound gives a smaller sufficient width at $\log D=100$. The triple bound improves it at $\log D=200$.

**A stronger finite pressure bound.** In Perron units let $Y(j)=\log\operatorname{Tr}K^j$ and let $v>0$ be the Perron function. For any $1\le j<s$,
$$
 0\ \le H_j-H_s\ \le Y(j)-Y(s).
$$
For the upper bound use $K^j(x,y)\le\sqrt{K^j(x,x)K^j(y,y)}$ and nonnegative relative entropy of the actual cut law against the normalized $j$-diagonal. For the lower bound put $l=s-j$. At fixed initial cut $x$, compare the actual conditional density and the Perron transition density
$$
 W_l(x,y)=\frac{K^l(x,y)K^j(y,x)}{K^s(x,x)},\qquad
 Q_l(x,y)=K^l(x,y)\frac{v(y)}{v(x)} .
$$
Both integrate to one. Averaging $D_{\rm KL}(W_l(x,\cdot)\Vert Q_l(x,\cdot))$ over the actual initial cut gives exactly $H_j-H_s$, since the two log Perron terms cancel by stationarity. This supplies the sign needed for $-d_{s-1}$ in D259. The upper bound in D258 alone gives the opposite direction.

Thus $d_{s-1}\ge0$. For every $2\le k\le s-2$ and $1\le j<k$,
$$
 0\le J(k,1)\le d_k\le \frac{H_j-H_k}{k-j}
                 \le\frac{Y(j)-Y(s)}{k-j}. \tag{4}
$$
Only one shorter trace is needed. Use $k=r-2h$, $j=\lfloor k/2\rfloor$, and the single-reference pressure hypothesis of D249–260. The reference bound controls the shorter trace at fixed $P$ in the mesh limit by rectangular pressure monotonicity. Hence $\tau=O_P(h/D)$, and
$$
 \lim_{D\to\infty}|\widehat J-J(r,u)|=0 .
$$
In particular the original information increment and each of the $4^3$ projected choices have the same upper mesh limit. Under the stronger rectangular pressure estimate used for D260 the displacement error is $O((h/D)P^3/(\log P)^2)$ in the same ordered sense. No uniform rate of convergence of the continuum pressure was used.

The unresolved step is still to gain a power of $P$ on $P^3/(\log P)^2$. A bound by $P^{3-\delta+o(1)}$ for even one of these complementary records would suffice in D249, under the companion project's separate reconstruction hypotheses. The argument here isolates dependence visible through each complement and leaves its size open.

## 7. Verification

~~~sh
python3 -B scripts/wilson_thermal_bound.py --write
lake build UnifiedTheory.Audit.WilsonThermalBound
lake env lean scripts/CheckWilsonThermalBound.lean
~~~

The numerical program checks the face colors on three even tori, 3,000 pairs of quaternion trajectories and the constant antipodal case. Nine small transfer examples use two unfrozen center spins on a face, with the other links pinned. Direct conditional entropies are compared with the ring formulas and slab inequalities using only the single-step estimate. These examples test the bookkeeping. They do not simulate the full $SU(2)$ torus.

The [eight Lean checks](scripts/CheckWilsonThermalBound.lean) cover the color arithmetic, projection and rotation scalar inequalities, the cap loss, the likelihood-ratio estimate and the closing entropy algebra. The geometric construction, path integration, conditional separation and limit arguments are written mathematics.
