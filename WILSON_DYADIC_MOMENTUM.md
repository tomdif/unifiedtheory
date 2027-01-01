# Summing the losses over all momentum denominators

24 December 2026 AST · Conditional proof for review · [Unit shifts](../yang_mills_mass_gap/circle/plaquette_gap_20261211/physical/swarm/transfer/swap_unit.md) · [Variation bound](../yang_mills_mass_gap/circle/plaquette_gap_20261211/physical/swarm/transfer/swap_variation.md) · [Two lengths](WILSON_TWO_LENGTH_FOLD.md)

**Update.** [Section 8](#8-removing-the-short-length-growth-assumption-for-the-gap-criterion) eliminates the short-length bound (1) from the gap criterion.

## 1. What small vacuum pressure buys

Use a rectangular Wilson extraction on all positive ratios with the transfer, shift and marking properties of [the invariant test](WILSON_INVARIANT_TUBES.md). All energy tests are liminf statements on the compatible original meshes. We work at a sequence of widths $r\ge1$ in fixed physical units. Use integer widths for simplicity, and meshes as in [the momentum comparison](WILSON_MOMENTUM_RETURN.md). Assume in the fixed units that the ordinary log partition after subtracting the bulk satisfies
$$
                 0\le F(x,x,x,x)\le C x^{-b}\qquad(0<x\le1) .       \tag{1}
$$
Any fixed finite $b\ge0$ is allowed. This short-length condition concerns the log and can be very weak. Section 6 explains its relation to the proposed renormalization estimates.

From now on scale lengths by $r$, energies by $1/r$, and pressures by $r^{-4}$. Thus $p_3(1,1,1)$ below is $r^4$ times the pressure above bulk at three physical sides $r$ and one infinite side. Put
$$
             P=1+Y(1/8;1,1,1),\qquad W\ge 2+P+r^4,\qquad W\to\infty,
$$
where $Y$ is the log trace in Perron units. The additional room in $W$ permits the use of an external large parameter. Here is one version of the result. Suppose
$$
 \begin{gathered}
    p_3(1/2,1,1)\le e^{-H},\qquad H\to\infty,\qquad \log W=o(H),\\
    G^0_{\mathbf 0}(1,1,1)\ge \delta,\qquad
                     e^{-H/20}\le\delta\le1.                       \tag{2}
 \end{gathered}
$$
The tested gap is on the **electric-neutral, zero-momentum subspace**, all parities, above the ordinary vacuum removed once. No information on any moving state is needed. Then the neutral amplification test holds on a larger cube. In particular, on the given extraction there is a uniform positive gap in physical units in the neutral sector on all sufficiently large spatial cubes of all sufficiently fine meshes. The local consequence has the same hypotheses as [the neutral test, §5](WILSON_NEUTRAL_TUBES.md#5-neutral-trace-large-cubes-and-local-observables). One successful choice of parameters with enough slack suffices.

An intermediate statement makes **no gap assumption**. On a spatial cube of side $M$ at clock $M$, the ordinary thermal probability of any nonzero momentum goes to zero if
$$
 \gamma=\lceil4+b\rceil,\quad k=2\lceil W^{2(\gamma+2)}\rceil,
 \qquad M\ge W^{10}k^6,\qquad k^4 M^4 p_3(1,1,1)=o(1).              \tag{3}
$$
Use rational $M$. We allow the trace itself to be very large. This is why simply bounding the weight of each individual label does not suffice. The proof first concentrates on multiples of one large integer at fixed four-volume. It then bounds the probability of the entire class that fails each successive divisibility test. These probabilities form a summable series. There is no assumption on the rate at which a momentum index can grow with energy.

This argument applies to the **exit** from a small pressure estimate. It does not alone provide the first small pressure estimate in the two-length argument, prove (2) for the Wilson law or construct the continuum theory.

## 2. Estimates on a change of shape

Write $Z(t,x)$ for the ordinary partition with the infinite-volume bulk removed and a fixed spectator pair $u,v\ge1$ understood. Let $\epsilon$ bound $p_3(1,1,1)$, with $0\le\epsilon\le1$. Whenever all four sides are at least 1 and their product is $V$,
$$
                  0\le\log Z(t,x)\le P+V\epsilon .                 \tag{4}
$$
At the unit cube this follows by increasing the clock from $1/8$ in Perron units. In each coordinate the derivative is bounded above by the limiting vacuum slope, at most the other three lengths multiplied together times $\epsilon$. Integrate while increasing the lengths. The same reasoning gives the bound on the derivative even if some lengths precede the particular shape being estimated.

We record the useful estimates for equal products. Take $x'\ge x\ge 8$ and $t'=t x/x'\ge8$, $V=txuv$ and $D=(x-1)/(x'-1)$. Write $Z_A$ for a marked part of the sum with specified integer labels, residues or their unions, including the ordinary sum as an option. Then
$$
       Z_A(t,x)\le e^{C(V\epsilon+P/x)} Z_A(t',x')
                         + C(V\epsilon+P/x) Z(t',x')              \tag{5}
$$
when $V\epsilon+P/x\le1$. First use the [marked comparison GBR1193](../yang_mills_mass_gap/circle/plaquette_gap_20261211/physical/swarm/transfer/swap_labels.md) with left endpoint 1. It applies after restoring the bulk-only convention since
$h_{\rm bulk}(1)\le uv\epsilon$, and $x=Dx'+(1-D)$. In particular
$$
      Z_A(t,x)\le e^{t(1-D)uv\epsilon} Z_A(Dt,x'),
                 \qquad 1-1/x\le Dt/t'\le1 .
$$
The individual energy estimate also follows by integration of the slope bound after adding back the linear planar term. For finite congruences use determinant factorization as in [the invariant comparison, §3](WILSON_INVARIANT_TUBES.md#3-a-bound-independent-of-the-denominator). Exact integer events follow by passage through increasing factorial moduli and dominated convergence at each fixed shape.

The ordinary log at $Dt$ exceeds that at $t'$ by at most $C(P+V\epsilon)/x$ by the left secant to $t'/2$, using (4). To estimate the change of the marked sum use Perron units there. All terms decrease as the clock increases, so the absolute change of a subsum in those units is at most the change of the total. Restoring the Perron factor costs at most a further $V\epsilon$ in the log. This proves (5) using $e^a-1\le C a$ on bounded intervals. For the ordinary sum in particular,
$$
   \log Z(t,x)-\log Z(t',x')\le C(V\epsilon+P/x).                   \tag{6}
$$
Exchange the axes and start at the primed geometry to bound the reverse difference by $C(V\epsilon+P/t')$. For (6) alone the bound also follows by applying the comparison to the ordinary trace and using the same secant. The equal-product comparison is used only at lengths large compared with $P$.

## 3. One large denominator at little cost

Take $u=v=M,\ L=k M,\ T=M/k,\ d=L/T=k^2,\ V=M^4$. Because $k$ is even, $4\mid d$. The [diagonal identity A104](../yang_mills_mass_gap/circle/plaquette_gap_20261211/physical/gap/denominator.md#2-comparing-the-diagonal-and-axial-traces-between-integer-ratios) on the isotropic Wilson lattice gives
$$
            Z(T,L)\ge Z(T,L;T)\ge Z(2T,L/2).                       \tag{7}
$$
Here the semicolon in the arguments denotes a closing shift of length $T$ along $L$. Indeed $(T,T),(0,L)$ generate the same lattice as $T(1,1),(L/2)(1,-1)$ since $L/(2T)$ is integral. In the latter unshifted torus, the original axial lattice of periods $2T,L/2$ has a diagonal reading with a unitary closing at these same lengths in diagonal coordinates. Dropping that closing proves the second inequality. To see the period basis directly, the axial generators $(2T,0),(0,L/2)$ contain $(L/2,-L/2)$ because $L/(4T)$ is integral. Use $(2T,0)$ as complementary generator, with diagonal time $T$ and diagonal displacement $T$.

By (6) starting at $x=T$ and increasing to $2T$, the log loss in (7) is $O(V\epsilon+P/T)$. Every integer momentum $p$ along $L$ not divisible by $d$ has $1-\cos(2\pi p/d)\ge8/d^2$. Thus at this shape the ordinary thermal probability of the event $A=\{d\nmid p\}$ is at most $C d^2(V\epsilon+P/T)$. Use (5) with $x=M,t=M,x'=L,t'=T$ and the reverse ordinary comparison in (6). We obtain for the thermal probability $\nu$ on the desired cube at clock $M$,
$$
                     \nu\{d\nmid p\}\le C d^2 (V\epsilon+P/T)
                                     =o(1).                        \tag{8}
$$
This statement allows $p$ to be an arbitrarily large multiple of $d$.


## 4. Eliminating all nonzero multiples

We detail the constants needed from the [consecutive-shift estimate GBR1233–36](../yang_mills_mass_gap/circle/plaquette_gap_20261211/physical/swarm/transfer/swap_variation.md), since a bound exponential in $P$ here would change the criterion. Take an even integer $D\ge 2d$ and $J=\lfloor(D/100)^{1/(\gamma+2)}\rfloor$. At fixed $D$ use divisible meshes and then the continuum limit. For $\nu$ as above set
$$
                    f(j)=\mathbb E_\nu\cos(2\pi j p/D).
$$
The absolute variation of $f$ through index $J$ is bounded by $C W(1+\log J)$ uniformly in $D$. All constants here can depend on the fixed data of (1).

First, on comparable ordinary rectangles with both active lengths between $M/8$ and $8M$, the log is between zero and $C W$ by (4). For $m\ge1$ the auxiliary long thin geometry with clock $q\asymp M/m$ and spatial period $2l\asymp mM$ has
$$
                  \log Z(q,2l)\le C W m^\gamma .                  \tag{9}
$$
If all sides are at least 1 use (4). Otherwise the short length $q<1$ suffices, up to fixed numerical changes in the ranges. Indeed by monotonicity of pressure per volume the bound is $C m^4$ times the log on the cube of side $rq$ in the fixed physical units. For $rq\le1$ use (1) and $1/(rq)\le C m$. For $rq>1$ monotonicity from the fixed unit gives a bound $C r^4$ on this cube. This proves (9).

Here are the transfer details for $4\le j<J$. All intermediate geometries have active lengths comparable to $M$. Changing an ordinary clock or an ordinary spatial length by $\Delta$ there changes the ordinary log by at most $C W|\Delta|/M$, using convexity and the bounds on the larger interval. At fixed spatial geometry the same bound holds for the **normalized ratio** with a unitary closing when the clock changes. Indeed the thermal average of the absolute log eigenvalue is at most twice the nonnegative top minus the mean log eigenvalue. Bound the top by the ordinary log at the given clock divided by the clock and the mean by the secant estimates. Differentiate the normalized sum. Positivity of the shifted integral gives $0\le f(j)\le1$.

Use $i,h\ge0$ with
$$
                 D/2=(j+1)^2 i+j(j+1)+j^2 h .
$$
Choose $i$ by the congruence modulo $j^2$ in $[0,j^2)$, which works since $D\ge100j^{\gamma+2}$. Start with width $M$ and displacement $a=(j+1)M/D$. Use $i$ crossings of ratio one, one with ratio $(j+1)/j$, then $h$ of ratio one. At a crossing with ratio $\rho=\ell/m$ the spatial width and shift change as
$$
 (x,a)\mapsto(\rho x-2a,a/\rho),\quad
        t_{\rm in}=\rho x-a,\qquad t_{\rm out}=x-a/\rho .
$$
At the end the width is $M$ and the shift is $jM/D$. Use clock $M$ for the loop, with intervening clock changes totaling $O(M/j)$, since $i+h\le D/(2j^2)$ and the exceptional ratio differs from one by $1/j$. The parity of the number of steps does not matter here as there are no transverse translations.

For each crossing the loss in the **one-sided** inequality, input normalized ratio at least output normalized ratio minus the loss, is at most $C W m^\gamma a/M$. For clarity, the generators $(\rho x-a,a),(0,x)$ give a diagonal spatial period $l=m(\rho x-a)$ and clock $x/(2m)$. The new torus has the same closing at clock $x/(2m)-a/\ell$. Use the [positive kernel inequality A3–4](../yang_mills_mass_gap/circle/plaquette_gap_20261211/physical/gap/return.md#2-closing-with-a-shift) with earlier clock $q=(\rho x-a)/(8\ell)$. The unshifted diagonal reference is bounded by the axial sum at $q,2l$ since $l/q$ is integral. The resulting power increment is $O(a/M)$ and the log price per power is bounded by (9). The ordinary log normalizations differ by $O(Wa/M)$ by exchanging the axes. This proves the claimed loss using $y^{1+\zeta}\ge y-\zeta/e$ on $[0,1]$. One can impose all parity and clock divisibilities before taking the limit since each particular loop is finite with rational parameters.

At clock $M$, summing gives $f(j+1)\ge f(j)-C W/j$. Indeed the exceptional cost is at most $C W j^\gamma(j+1)/D\le C' W/j$. Hence the variation bound at clock $M$ follows by summing negative increments and using the range $[0,1]$.

Now center a Fejér kernel of order $J$ at $1/2$ in the variable $p/D$ modulo one. Its value at the center is $J$, it is nonnegative, and its integral is the alternating sum of $f(j)$ with triangular weights for $|j|<J$. Summation by parts costs at most a constant times one plus the variation. Consequently
$$
        \nu\{p\equiv D/2\bmod D\}\le
                  C W(1+\log D)D^{-1/(\gamma+2)} .                 \tag{10}
$$
Unlike a comparison at a single modulus, this is effective on a whole doubling chain. Every **nonzero** integer multiple of $d$ belongs to exactly one of these classes with $D=2^{i+1}d,\ i\ge0$, by factoring out the largest power of two in $p/d$. Thus
$$
 \nu\{p\ne0\}
   \le C d^2(V\epsilon+P/T)
                 + C_\gamma W(1+\log d)d^{-1/(\gamma+2)}=o(1).     \tag{11}
$$
The sum is taken **after** lifting to integer momentum. There is no use of uniform congruence convergence along a growing list on one finite mesh. Apply the argument in the three directions and take a union bound. This proves the assertion under (3).

## 5. Returning the thermal estimate to a box with a tested gap

Take $M=\lceil e^{H/30}\rceil,\ m=\lceil W^2\rceil$. Then (3) holds with $\epsilon=e^{-H}$. On the cube of side $m$ the zero-momentum neutral gap is at least
$$
                 \frac{\delta}{(2m)^3}-3m^2\epsilon
                            \ \ge\ \frac{\delta}{16m^3}             \tag{12}
$$
by three applications of the ordered marked comparison with left endpoint $1/2$. Indeed (2) bounds the bulk-subtracted vacuum at that endpoint by $m^2\epsilon$ for every spectator pair along the enlargement. Each step loses a factor at most $2m$ and an additive error at most $m^2\epsilon$. Use translation subgroups at a fixed common large modulus to apply the ordered comparison with electric neutrality retained. At the initial cube one can take the modulus large enough to detect every nonzero momentum below the tested threshold by the integer lift. At each subsequent shape the true zero space is contained in the enlarged sector. The exact zero assertion follows. One could instead assume just $p_3(1,1,1)\le\epsilon$ and put the gap test at $(2,2,2)$, using left endpoint 1.

Put
$$
          T_0=M[(M-1)/(m-1)]^3,\qquad T_1=M^4/m^3 .
$$
At clock $T_0$ on the $m$ cube the probability of moving states is still $o(1)$. To check this, denote by $Z_{\rm mov}$ the partition restricted to at least one nonzero component of the momentum. Apply the marked comparison to increase the three spatial lengths from $m$ to $M$, at each step multiplying the clock by exactly $(m-1)/(M-1)$. As in (5), the resulting upper bound is
$$
            Z_{\rm mov}(T_0;m^3)\le e^{3T_0 M^2\epsilon}
                                      Z_{\rm mov}(M;M^3).
$$
Here $m^3,M^3$ inside the arguments denote the spatial triples. In the other direction, apply (6) three times to the **ordinary** sum, increasing the clock in the role of the spatial length and decreasing a spatial side from $M$ to $m$. The product stays $M^4$,
$$
          Z(M;M^3)\le e^{C(M^4\epsilon+P/M)} Z(T_1;m^3).
$$
As $1\le T_0/T_1\le1+C/m$, (4) and the secant from $T_1/2$ give $Z(T_1;m^3)\le e^{C(P+M^4\epsilon)/m}Z(T_0;m^3)$. All exponents in these three comparisons tend to zero. Apply (11) in the three directions at the $M$ cube to prove the claim.

The ordinary unnormalized sum is at most eight times the neutral sum at each shape by [the positive center average](../yang_mills_mass_gap/circle/plaquette_gap_20261211/physical/neutral/center.md). Thus the fraction of moving states **inside the neutral sum** at $T_0;m^3$ also tends to zero. By (12) and the ordinary sum at clock 1, the zero-momentum neutral excited sum there in Perron units is at most
$$
      \exp\{P+m^3\epsilon-(T_0-1)\delta/(16m^3)\}=o(1).
$$
Indeed $\log T_0=(4/30+o(1))H$ and $\log m=o(H)$. The unit vacuum and this excited sum already account for a fraction $1-o(1)$ of the neutral trace. Consequently $U^0(T_0;m^3)=o(1)$.

Finally increase each spatial side to $2T_0$ at the same clock. By [convexity of the neutral log in each side](WILSON_NEUTRAL_TUBES.md#5-neutral-trace-large-cubes-and-local-observables) and its upper bound by the ordinary partition, each derivative is bounded above by the ordinary limiting vacuum slope. Including the initial vacuum contribution gives
$$
       \log(1+U^0(T_0;(2T_0)^3))\le o(1)+8 T_0^4\epsilon=o(1)
$$
since $16/30<1$. Use [N10](../yang_mills_mass_gap/circle/plaquette_gap_20261211/physical/neutral/rigidity.md) at one such shape with strict slack and pass to sufficiently fine meshes. The neutral trace at fixed rational lengths is obtained by the center projections as in the cited neutral comparison. Rounding on the compatible grids can be avoided by imposing the fixed divisibilities. This proves the result stated in §1.

## 6. Short lengths in the proposed flow

Here is a sufficient version of (1) on the dyadically blocked trajectory, conditional on the same marked estimates as [the terminal test, §3](WILSON_SYM27_TERMINAL_TEST.md#3-a-compact-family-of-limiting-pressure-functions). Suppose that at any earlier stop $k-q$ the absolute log cost, after the common extensive scalar is removed, is at most $C(1+b_{k-q})^A$ per remaining site on admissible boxes, with $b_{k-q}\le C(1+q)$ and the minimum required side at most $C_*(1+q)$. These bounds only involve the earlier stop, including its error, on the original trajectory. For $0<x\le1$ choose a dyadic $x_0\in[x/2,x]$ and the first $q\ge0$ with $2^q x_0$ an integer at least $C_*(1+q)$, increasing $C_*$ to exceed 1. Then $q=O(1+\log(1/x))$ and $2^q x_0\le C'(1+q)$. On every integer multiple of this cube use the same stop and the same scalar. Subtract the comparison on arbitrarily large multiples to cancel the scalar. Monotonicity of pressure density from $x_0$ and $x/x_0\le2$ give
$$
             F(x,x,x,x)\le C''(1+\log(1/x))^{A+4}.
$$
This is more than sufficient for (1). A related estimate on the other trajectory is [GBR1270](../yang_mills_mass_gap/circle/plaquette_gap_20261211/physical/swarm/transfer/swap_stop.md). Neither the uniform estimates on the underlying integrations nor a successful pressure and spectral test are asserted here.


## 7. Checks

The [finite checks](scripts/wilson_dyadic_momentum.py) verify both period-basis changes for 512 choices, 5,120 crossing loops, 20,485 signed integer labels in the dyadic partition, and 15 return-clock examples. See the [record](data/wilson_dyadic_momentum.json). The [twenty Lean deductions](UnifiedTheory/Audit/WilsonDyadicMomentum.lean) include the equal-area adjustment, the closing of a loop, disjointness at a doubling, triangular variation and neutral return estimates. Their [axiom checks](scripts/CheckWilsonDyadicMomentum.lean) use only the standard axioms. The analytic and Wilson inputs are separate.


## 8. Removing the short-length growth assumption for the gap criterion

**Strengthening of §1.** In the implication from (2) to the neutral gap one may omit (1) completely and take $W\ge 2+P$ with $\log W=o(H)$, $W\to\infty$. We still assume the compactness and marking framework for all positive fixed ratios. The intermediate probability statement in (3) without any spectral hypothesis retains (1). The new argument uses the tested gap to control how many classes in (10) can actually occur at low energy.

Keep $M,m,T_0,T_1$ of §5. Replace $k$ in (3) by $k=2\lceil 10 W^{12}\rceil$, and use $d=k^2$ and the fixed Fejér order $J=\lfloor W^4\rfloor$. Then $d\ge100 J^6,\ M/J\to\infty$ and all shapes used in (9) for this order have every side at least 1. Their volume is at most $C M^4$. Use (4) in place of (9) and $\gamma=4$ in the variation argument. It follows from (8) and the proof of (10) that on the $M$ cube at clock $M$,
$$
 \begin{split}
      \nu\{d\nmid p\}&=o(1),\\
      \nu\{p\equiv D/2\bmod D\}&\le C W(1+\log J)/J
                          \quad(D=2^{i+1}d,\ i\ge0).               \tag{13}
 \end{split}
$$
The second bound is uniform in $i$, but we use it for only $O(W)$ values. For any union $A$ of finitely many residue events, the comparisons of §5 give
$$
                         \nu_{T_0,m}(A)\le(1+o(1))\nu(A),          \tag{14}
$$
where the left side denotes the ordinary thermal law on the $m$ cube at clock $T_0$. Indeed the marked upper bound there applies to $Z_A$ verbatim, and the ordinary reverse estimate is unchanged. The error does not depend on the number of events or their moduli.

**How many powers of two can occur.** Put $E_*=W^2/T_0$ and $n=\lceil4W\rceil$. Fix an axis of the $m$ cube. Among all ordinary states through energy $E_*$ there are fewer than $n$ different $i\ge0$ for which a label $p$ satisfies
$$
                         p=2^i d\,(2l+1),\qquad l\in\mathbb Z.      \tag{15}
$$
Suppose otherwise and take one eigenstate for each of $n$ distinct indices. Their subset sums of momentum labels are all distinct. In the difference of any two such sums, divide the indicated component by $d$ times the smallest power of two in the symmetric difference. One term is odd and the others are even. This proof works with negative momenta. Equivalently one can distinguish all the sums at the single modulus $2^{1+\max i}d$. At each fixed choice of parameters this whole list persists on every sufficiently refined mesh of the common labeled extraction. There is no bound needed on $\max i$ as the parameters vary.

For clarity take $N$ ticks per scaled unit, and work on the regulator with the ground-state Markov transform, one-step Dirichlet form $\mathcal E$, and stationary probability. Choose unit eigenvectors $f_j$ with the indicated labels, each in one electric character, and one-step energies at most $2E_*/N$. By (12) the one-step gap on neutral zero-momentum functions is at least $\Delta=\delta/(32m^3N)$ eventually. For $w_j=f_j/\max(1,|f_j|)$, contraction of distances by radial clipping and the gap for $|f_j|$ give
$$
     \mathcal E(w_j)\le2E_*/N,\qquad
     \|1-|w_j|\|_2\le\|1-|f_j|\|_2
                   \le\sqrt{4E_*/(N\Delta)} .
$$
Indeed $1-(\mathbb E|f_j|)^2\le\mathcal E(f_j)/\Delta$. For every subset $I$ the product $w_I$ has the sum momentum, and
$$
 \|w_I\|_2\ge1-n\sqrt{128 m^3 E_*/\delta}\ge1/2,\qquad
                     \mathcal E(w_I)\le 2n^2 E_*/N.                \tag{16}
$$
Use $1-\prod |w_j|\le\sum(1-|w_j|)$ and telescope the differences of the bounded factors on a stationary step, taking the $L^2$ triangle inequality in each case. The small loss in the norm follows from $n,m,W=e^{o(H)}$ and $\log(T_0\delta)\ge(4/30-1/20+o(1))H$.

The variational principle in each distinct character now gives at least $2^n$ states whose one-step eigenvalues in Perron units are at least $1-8n^2 E_*/N$, including the empty subset. Passing to clock 1 and the mesh limit gives
$$
             n\log 2-8n^2 E_* \le Y(1;m^3)\le P+m^3\epsilon .
$$
This is impossible since $n\ge4W$, $P\le W$ and $n^2 E_*=o(1)$. It proves the claim on (15).

**Using the classes.** At $T_0;m^3$ the probability above energy $E_*$ is at most
$$
      \exp\{P+(T_0/2)m^3\epsilon-W^2/2\}=o(1)
$$
by the ordinary half clock and (4). Below it, any nonzero component either fails divisibility by $d$ or lies in one of the fewer than $n$ classes just found. Use the union of those events in (14) and bound the right side by (13). The total probability is at most
$$
                   o(1)+C n W(1+\log J)/J=o(1).
$$
Use three axes and finish §5 from the center-average inequality onward. This proves the strengthening with no uniform estimate at small lengths. In particular the momentum growth condition on a fixed reference cube is not needed for this implication either.

The [finite checks](scripts/wilson_dyadic_momentum.py) include 98,280 subset sums modulo the appropriate powers of two. The [last six Lean deductions](UnifiedTheory/Audit/WilsonFoldedMomenta.lean) cover selected inequalities of §8.
