# Preserving the full exponent from sparse Wilson clocks

24 December 2026 AST · Proof for review · [Finite entropy test](WILSON_FINITE_ENTROPY.md) · [Power comparisons](WILSON_ENTROPY_EXTENSION.md#5-carrying-a-power-sum-between-integer-clocks) · [Real derivative test](WILSON_FINITE_JETS.md)

## 1. Two choices of spatial limit

Use the ordinary isotropic $SU(2)$ Wilson action at one real $b>0$. Normalize Haar to probability. Let $p(t,L)$ denote log partition per four-site on $(t,L,L,L)$, $K_L$ the spatial transfer divided by its Perron value, $z_L(t)=\operatorname{Tr}K_L^t$, and $\gamma_L=-\log\lambda_2(K_L)$. Write
$$
 d_{t,L}=p(t,L)-p(2t,L),\qquad
 R_{t,L}=2tL^3 d_{t,L}=2\log z_L(t)-\log z_L(2t).
$$
The normalization by a scalar per site cancels. With $f$ the bulk log pressure, define
$$
 d_{t,\infty}=\lim_{L\to\infty} d_{t,L},\qquad
 P(t)=t[p(t,\infty)-f]=\lim_{L\to\infty} L^{-3}\log z_L(t).
$$
These limits exist. Pressure decreases in each side by positive transfer powers and is bounded below. Sending any subset of sides to infinity gives commuting infima, including taking the time limit first to get the log Perron value per spatial site. Also
$$
            0\le\log z_L(t)\le R_{t,L}\le 2\log z_L(t),\qquad
            0\le P(t)\le 2t d_{t,\infty}\le 2P(t).                \tag{1}
$$

Fix $m>0$. In each test use any unbounded sequence of even integers $t$. All errors $o(t)$ may depend on the fixed bare coefficient.

* **Finite cubes.** If $d_{t,2t}\le\exp[-mt+o(t)]$ on this sequence, then $\liminf_{L\to\infty}\gamma_L\ge m$. For each $0<\alpha<m$ and all sufficiently large integers $L$,
$$
               z_L(T)-1\le e^{-\alpha T}\qquad(T\ge L/2).           \tag{2}
$$
Every periodic-cube local limit has a simple vacuum and no energy in $(0,m)$ on its time reflection space.
* **Three infinite spatial directions.** If $d_{t,\infty}\le\exp[-mt+o(t)]$ on the sequence, every periodic-cube local limit has no energy in $(0,m)$ on that space. The time-invariant part may have dimension greater than one. Almost every time-ergodic component has a simple vacuum and the same exclusion. This test alone makes no assertion about $\gamma_L$.

Energy is in lattice units. The factor in front of $m$ is one even when ratios of successive good clocks are unbounded. These are conditional implications. Neither hypothesis is established here at large $b$.

## 2. Finite cubes, including odd intermediate sides

The following quantitative version is useful. Put $h_r(x)=r\log(1+e^{-x})-\log(1+e^{-rx})$. Suppose at an integer $t\ge1000$ that
$$
                  R_{t,2t}\le h_2(x),\qquad x\ge11 .
$$
Then for all integer $L\ge2t$, $T\ge L/2$,
$$
     \boxed{\quad \gamma_L\ge (x-3.01)/t,\qquad
                   z_L(T)-1\le e^{-(x-3.01)T/t}.\quad}             \tag{3}
$$
Here $x$ has no upper cutoff. For $x\ge11$, $h_2(x)\ge e^{-x}$ by $\log(1+s)\ge s-s^2/2$, $\log(1+s^2)\le s^2$. Thus the first hypothesis of §1 allows $x=\beta t$ for any $\alpha<\beta<m$ and any sufficiently large good clock, absorbing the polynomial $2t(2t)^3$. This proves (2).

For a probability list $\pi$ let $H_r=-\log\sum_i\pi_i^r$. If $H_2=h_2(x_*)\le h_2(x)$ then $x_*\ge x$, the total odds against the largest atom are at most $e^{-x_*}$ and
$$
 H_r\le h_r(x_*)\quad (r\ge2),\qquad H_r\ge h_r(x_*)\quad(1\le r\le 2).
$$
For the inequalities, put $c=1/(1+e^{x_*})$. The largest atom exceeds $1/2$ and is at least $1-c$ by merging the others and comparing purities. Under weights $\pi_i$, the variable $\pi_i$ has the same mean as in the binary list $(1-c,c)$. Subtract the tangent at $c$ from the convex function $u^{r-1}$ for $r\ge2$, or $-u^{r-1}$ for $1<r<2$. The residual is nonnegative, increases above $c$, and in the binary list only the larger atom contributes. Its contribution is at most that of the actual largest atom. This proves both directions, with the endpoints direct. A point mass is covered by a limit.

Consider the thermal list at time $t$ on a spatial triple with a side $2t$. Change just that side to $2tv$ with both lengths integral and $1\le v\le1+1/t$. Write $R$ for the cost $H_2$ there. Then
$$
                        R_{\rm new}\le H_{2v,\rm old}.
$$
Indeed the numerator $Z(t)^2$ in the cost ratio increases by at most replacing it with $Z_{\rm old}(t)^{2v}$ by spatial power comparison. The new denominator $Z_{\rm new}(2t)$ equals $Z_{\rm old}(2vt)$ by permuting the extended side and the time direction. In particular $R\le h_2(y)$ gives $R_{\rm new}\le h_{2v}(y)$.

For $y\ge10$ and $\epsilon=v-1\le1/1000$,
$$
                  h_{2v}(y)\le h_2(y-1.001\epsilon).               \tag{4}
$$
In fact $\partial_r h_r(y)\le e^{-y}+y e^{-2y}$ for $r\ge2$. For $y-1.001\epsilon\le s\le y$,
$$
 -h_2'(s)=2[(1+e^s)^{-1}-(1+e^{2s})^{-1}]
                        \ge 2e^{-y}(1-3 e^{-y}).
$$
Use $e^{0.002002}<2$ and $(1+e^y)^{-1}\ge e^{-y}-e^{-2y}$. Now $1.001(1-3e^{-y})\ge1+y e^{-y}$ since $(y+3.003)e^{-y}$ decreases and $e^{10}>20000$. Integrate both bounds to prove (4).

Advance from the cube of side $2t$ to $2(t+1)$ by three spatial changes. The resulting parameter is at least $x-3.003/t$. The same lower bound holds on the intermediate cube of side $2t+1$ using three shorter changes directly. On either cube the excited sum at time $t$ is at most $\exp[-x+3.003/t]$ by the odds bound. Raise these weights to any power $T/t\ge1$ and use $\sum a_i^{T/t}\le(\sum a_i)^{T/t}$. Keeping any one level gives the gap bound.

On the final cube let $x_*$ match the cost before changing time and use $v=1+1/t$. At the new time the cost is
$$
         H_{2v}-2H_v\le h_{2v}(x_*)-2h_v(x_*)=h_2(v x_*).
$$
Thus the new parameter can be taken to be
$$
        v(x-3.003/t)\ \ge\ 3.01+v(x-3.01).
$$
Iteration preserves the starting condition and the rate $(x-3.01)/t$, proving (3). This proof also works with different integer side increments within each spatial step when the intermediate shapes are required.

For the periodic-cube statement apply the [signed energy bound for slab readings](WILSON_SLAB_PERIODS.md#4-observations-up-to-half-the-period) or argue directly. At a fixed positive separation and fixed slab widths a bounded marked kernel is dominated pointwise by its norm bound times the corresponding unmarked kernel, so its operator norm is bounded uniformly in $L$. In the long complementary interval replace $K_L^{L-O(1)}$ by its rank-one projection at trace-norm cost $z_L(L-O(1))-1\to0$. This applies also to one-point means. In the resulting vacuum pairing of a centered observable at separation $q$, the intermediate power off the vacuum has norm at most $e^{-\alpha q}$. Take $L\to\infty$ first, then $\alpha\uparrow m$. This gives clustering and the claimed exclusion by positivity of the reflected spectral measures. The stationary limits with infinite time taken first obey the same conclusion.

## 3. Infinite spatial volume, with just a subsequence of good clocks

The [fixed-coupling argument D1–14](../yang_mills_mass_gap/circle/plaquette_gap_20261211/physical/thermo/increments.md) already proves the pressure implication for limits with infinite time first. Here we use a different closure of that argument for simultaneous periodic cubes. It uses [D26](../yang_mills_mass_gap/circle/plaquette_gap_20261211/physical/thermo/endpoints.md) and the local resampling identity in [GBR837–839](../yang_mills_mass_gap/circle/plaquette_gap_20261211/physical/swarm/transfer/pressure_tail.md#3-extending-the-identity-to-finite-cylinders). The resampling identity below is applied to vectors before projecting onto any low-energy interval. We will need no pressure estimate on the intervening clocks.

Let $\mu$ be any local periodic-cube limit at the stated fixed coefficient. We use reflection $\theta$ through time zero, reversing link orientations and conjugating scalars. For positive-time continuous cylinders $F$ write $[F]$ for their vectors in the completed reflection form, including spatial links on the plane. Integer time translation induces a positive self-adjoint contraction $T$. For clarity, on a large ring the forms at displacements $j=0,1$ are nonnegative by writing them as traces of a marked kernel, its adjoint and nonnegative powers of $K_L$. In the limit, reflection invariance and stationarity give symmetry of the shift. Its norm on the quotient is at most one by iterating Cauchy–Schwarz
$\|[\tau F]\|^2\le\|[F]\|\,\|[\tau^2F]\|$ and using $\|[\tau^kF]\|\le\|F\|_\infty$. Thus all integer displacements give moments of positive measures on $[0,1]$. We use $E=-\log\lambda$ for $\lambda>0$.

### 3.1. Skew observables

In a step put both spatial configurations $x,y$ into common frames by transporting the second along the temporal links. The unprojected kinetic weight is the tensor product $M$ of the strictly positive one-link Wilson convolutions. Fix a finite spatial edge list $A$. For the moment take a real skew reading
$$
             F(x,y)=J_A(x,y)/M_A(x,y),\quad J_A(y,x)=-J_A(x,y),
$$
with simultaneous gauge invariance and finite Peter–Weyl ranges in each argument of $J_A$. All Fourier multipliers of $M_A$ on these ranges are strictly positive at $b>0$. Hence $J_A=M_A^{1/2} C_A M_A^{1/2}$ with $C_A$ bounded skew-adjoint. Write $a=\|F\|_\infty$, $c=\|C_A\|$, $D=a^2+c^2/2$. Take $M_0\ge c_A L^3$ disjoint spatial translates on one step for all large $L$, with $c_A>0$.

For any real $u_i$ with $|u_i|a\le1/2$, on the original ring,
$$
       \log\mathbb E \exp\big(\textstyle\sum_i u_i F_i\big)
                              \le D\sum_i u_i^2.                  \tag{5}
$$
This is [D2–4](../yang_mills_mass_gap/circle/plaquette_gap_20261211/physical/thermo/increments.md#1-transfer-and-skew-observations). Indeed the product marks $1+u_i F_i$ insert the tensor product of $I+u_i C_A$ between the kinetic square roots, with operator norm at most $\prod_i(1+c^2u_i^2)^{1/2}$. The magnetic multipliers, gauge projections and remaining transfer powers give a positive trace functional on this insertion with unmarked value one. Use $v-\log(1+v)\le v^2$ on $|v|\le1/2$. The same estimate holds for the reversed readings.

Place the reflected step on $[-1,0]$ and the translated step on $[q,q+1]$. For $L>2q+2$ and $L\ge3q$ the mutual information of these two arrays is at most
$$
      \left(2+\frac{2q}{L-2q}\right)\log z_L(2q)
$$
by D26, enlarging one strip if necessary. Conditional on the second array under the product of marginal laws, apply (5) to the first with coefficients $u F_i$ from the second. Write $d_L$ for the pairing of the two single readings. The entropy variational inequality for the sum of the products gives
$$
             M_0(u d_L-Da^2u^2)\le I_{\rm arrays}.
$$
Choose $u=d_L/(2Da^2)$, allowed since $|d_L|\le a^2\le D$, with a zero mark omitted. Passing to the local limit gives
$$
       |\langle[F],T^q[F]\rangle|^2\le (8Da^2/c_A)\,P(2q).         \tag{6}
$$
Taking $2q=t$ on the good sequence and using (1) proves $\mathbf1_{(e^{-m},1]}(T)[F]=0$. Indeed any mass on $[e^{-\alpha},1]$, $\alpha<m$, would give a lower bound proportional to $e^{-2\alpha q}$ on the left. Uniformly approximate an arbitrary continuous skew invariant reading times $M_A$ by finite Fourier sums, antisymmetrize and average under simultaneous site gauges. These operations preserve finite ranges and division by $M_A$ is bounded on the fixed compact lists. By continuity of the spectral projection the conclusion holds for all such readings. The constants in (6) may diverge in this approximation.

### 3.2. Compressing a word to one step

We give details to specify how the skew tests reach the entire reflection space. Tail triviality is unnecessary. For cylinders meeting the reflection plane, averaging gauges strictly above the plane preserves the vector by invariance against every reflected test. To average gauges **on** the plane, first move the cylinder one tick away. All positive spectral intervals used below are bounded away from zero, so if the moved vector has zero projection there the original vector does too. This also handles plane observables carrying open indices.

In a gauge-invariant cylinder within an open slab gauge all temporal links to one, rooting at the initial layer. A reading becomes a function of spatial lists invariant under simultaneous gauge changes. When the spatial list $s$ on $A$ at layer 1 is resampled between $x$ at 0 and $y$ at 2, the conditional weight is
$$
             M_A(x,s) w(s;d) M_A(s,y)\,ds ,
$$
where $d$ comprises all other links in spatial plaquettes touching $A$ at 1 and $w$ is their product of weights including $s$. This is just the finite Wilson conditional integral, so identities against earlier readings pass to the limit. The frame changes are independent of $s$.

For a continuous invariant kernel $B(s,z;d)$ define
$$
 a_B(s,y;d)=\frac{\int B(s,z;d) M_A(z,y)\,dz}{M_A(s,y)},
 \qquad B^\sharp(z,s;d)=B(s,z;d)\frac{w(s;d)}{w(z;d)}.
$$
The reading $a_B$ always puts $d$ on its first layer. Write $\mathcal R$ for step reversal, which moves that collar to the other layer. We have the exact vector identity
$$
                       T[a_B]=[\mathcal R a_{B^\sharp}].           \tag{7}
$$
In the pairing with an arbitrary earlier test, multiplying by the conditional weight on the left gives
$M_A(x,s) w(s;d) B(s,z;d) M_A(z,y)$ under $ds\,dz$. On the right it gives the same integral after exchanging the two integration variables. The collar stays at time 1 on both sides. This proves (7) without assuming that step reversal acts on equivalence classes.

Let $\mathcal P=\mathbf1_{(e^{-m},1)}(T)$. By §3.1, $\mathcal P[\mathcal R G]=\mathcal P[G]$ for every invariant step reading. Applying (7) twice now gives $T^2\mathcal P[a_B]=\mathcal P[a_B]$ since $\sharp$ is an involution. The fixed space of $T^2$ on this interval is zero. These $a_B$ uniformly approximate every continuous invariant step reading by taking $A$ large enough, approximating $M_A(s,y)G(s,y)$ by finite Fourier sums in $y$, and inverting $M_A$ on that finite range. Simultaneous gauge averaging commutes with this construction. Hence the projection vanishes on all one-step readings.

For a word on layers $0,\ldots,k$ with $k\ge2$, take $A$ to contain all last-layer links used. Write its last three lists as $x,s,y$, the penultimate collar as $d$, and other arguments as $u$. Approximate uniformly
$$
    \int M_A(x,s)w(s;d)M_A(s,y)F(u,x,s,y,d)\,ds
       \quad\text{by}\quad \int B(u,x,d,s)M_A(s,y)\,ds
$$
by the same finite Fourier inversion, averaging the approximant over simultaneous gauges. Replace $F$ by $B(u,x,d,s)/(M_A(x,s)w(s;d))$ on the shorter slab. The conditional error after integrating $s$ is bounded by the uniform tolerance divided by the strictly positive minimum of the conditional normalizer. This is also a **reflection norm** approximation. Pair the error with its reflection and integrate the two disjoint lists at $\pm(k-1)$ conditionally. No plaquette contains links of both lists, and neither error uses the other list, so the squared norm is at most the squared conditional bound. Repeat a finite number of times. The shift and gauge observation at the start of this subsection and density of continuous cylinders now give $\mathcal P=0$.

### 3.3. Resolving the invariant part

The time-invariant sigma field $\mathcal I$ is contained modulo null sets in the positive half-space by shifting local approximants far forward. The reflection acts as the identity on $L^2(\mathcal I)$. Indeed it preserves that space and is an involutive unitary with nonnegative quadratic form there by reflection positivity and approximation. The reflection shifted by one tick also acts trivially there. Thus for either reflection and an invariant indicator $A$, positivity applies after multiplying a positive-side reading by $A$. This gives conditional reflection positivity given $\mathcal I$. To apply it simultaneously use a countable uniformly dense algebra on the finite link lists. Almost every time-ergodic component therefore has its own positive time contraction. Its reflected moments average to the original ones and measures on $[0,1]$ are determined by their moments. Nonnegativity and a countable dense family give the same open exclusion almost surely. Ergodicity removes the atom at one for centered readings by the mean ergodic theorem. Time-ergodic selection alone does not prove all Euclidean symmetries of a selected phase.

## 4. Limitations

At fixed $b$ the pressure tests say nothing about a lower bound in physical units as the mesh changes unless the rates themselves are controlled in those units. The film test can ignore finite-volume levels invisible to local observables. The finite test is stronger. Neither constructs an interacting continuum field or proves the required pressure bound along its trajectory.

[21 finite Lean deductions](UnifiedTheory/Audit/WilsonSparsePurity.lean) · [Axiom audit](scripts/CheckWilsonSparsePurity.lean) · [Numerical and exact controls](WILSON_FINITE_JETS.md#8-reproduction)
