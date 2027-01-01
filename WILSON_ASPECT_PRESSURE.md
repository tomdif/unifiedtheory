# A short time interval can tolerate a growing number of states

[Finite integer comparison](WILSON_CLOCK_PROPAGATION.md) · [Two-cut selection](WILSON_TWO_CUT_SCALES.md) · [Exterior powers A69–76](../yang_mills_mass_gap/circle/plaquette_gap_20261211/physical/gap/exterior.md) · [Checks](scripts/wilson_aspect_pressure.py) · [Record](data/wilson_aspect_pressure.json)

There is a stronger comparison **after mesh refinement at each fixed geometry**. It needs the trace on just one spatial cube at two times. The shorter trace may grow as $\exp(o(n/s))$ across the selected geometries. The longer one must stay bounded for the application to the gap. The key is that the two real length intervals in the exterior-power argument may start at different thresholds. Only one of the four lengths ever needs to be shorter than $n$.

The [three-period comparison](WILSON_CLOCK_CURVATURE.md) removes the dependence on a common multiplicity. The [local covariance version](WILSON_LOCAL_CLOCK.md) uses the mixed rectangles in §5 with a time period equal to half the shorter spatial side.

## 1. Quantitative bound

Use ordinary periodic four-dimensional isotropic Wilson integrals in all sectors, at the same actual coefficient on every auxiliary shape at each cutoff. The coefficient may change with the cutoff. Write $p=\log Z/\mathrm{volume}$, $p_k$ for the pressure with $k$ finite periods and all others sent to infinity, and $f=p_0$. At a fixed cutoff these limits are commuting infima by [positive transfer and pressure monotonicity](WILSON_FINITE_ENTROPY.md#2-facts-at-integer-periods). Write $z_n(t)=Z(t,n,n,n)/\rho_n^t$ where $\rho_n$ is the largest transfer eigenvalue on $n^3$. Define
$$
 c_n=n^4[p_3(n,n,n)-f],\qquad X_n=n^4[p(n,n,n,n)-f]=c_n+\log z_n(n).
$$

Consider any sequence $n\to\infty$, with $4\mid n$, $4\le s\le n/2$ and $s/n\to a\in[0,1/2]$. Suppose $H=\limsup\log z_n(s)<\infty$. Then
$$
 \boxed{\displaystyle
  0\le\limsup c_n\le K(a)H,\qquad
  K(a)=\frac{a(3-3a^2+a^4)}{(1-a^2)^3}\le6a .}                    \tag{1}
$$
This is an analytic result using the logarithmic mean argument in the companion project. In particular it gives $c_n\to0$ at $a=0$. There is no asserted finite-mesh error rate. The [integer-time bound](WILSON_CLOCK_PROPAGATION.md) works also with certain traces diverging during a single refinement.

For a field application take the ordered upper limits $\mathcal U=\limsup_{P\to\infty}\limsup_{D\to\infty}$ of [the two-cut test](WILSON_TWO_CUT_SCALES.md#1-input-and-scope), or use a single field extraction. At fixed $j$ let $n_j/D\to L_j\in(0,\infty)$ and $s_j/n_j\to a_j$ in the indicated range. A sufficient pair of bounds under §5 is
$$
 \boxed{\displaystyle
  \sup_j\mathcal U\log z_{n_j}(n_j)<\infty,\qquad
  H_j=\mathcal U\log z_{n_j}(s_j)<\infty,\quad
  \liminf_j a_j H_j=0 .}                                         \tag{2}
$$
For example $a_j\downarrow0$ and $H_j\le a_j^{-1/2}$ suffice for the short clocks. In (2) either $\log z_n(t)$ can be replaced by the ordinary log ratio
$$
  Y_n(t)=\log\frac{Z(t,n,n,n)^2}{Z(2t,n,n,n)},\qquad
  \log z_n(t)\le Y_n(t)\le 2\log z_n(t).
$$
At even times, $Y_n(t)$ is also bounded by twice the [opposite-cut mutual information](WILSON_THIN_CLOCK.md#1-the-test). This is a condition on actual Wilson laws. We have no proof of (2) on the refining trajectory.

## 2. Extracting only the rectangles that are needed

Pass to a subsequence attaining $\limsup c_n$. First $c_n$ is bounded. For fixed $n$ and integer $m\ge2$, the [three secants (5)](WILSON_TWO_CUT_SCALES.md#4-what-the-long-cut-measures) give
$$
  (m-1)c_n\le14 C_n(m),\qquad
  C_n(m)=\log Z(n/2,mn,n,n)-\tfrac12\log Z(n,mn,n,n).
$$
Subtract the volume times $p_3(n,n,n)$ in each log. The second residual is $\log z_n(mn)\ge0$ by exchange of axes. The first is at most $m\log z_n(n/2)\le m\log z_n(s)$ by pressure monotonicity. Send $m$ to infinity at this fixed cutoff. Thus $c_n\le14\log z_n(s)$ and $X_n$ is bounded as well.

Rescale lengths by $n$ and densities by $n^4$. Let $Q_n(t,x,u,v)$ denote $n^4(p-f)$ on the corresponding grid. For $t\ge s/n$ and $x,u,v\ge1$,
$$
  0\le Q_n(t,x,u,v)\le Q_n(t,1,1,1)
      = c_n+t^{-1}\log z_n(tn)\le c_n+t^{-1}\log z_n(s).        \tag{3}
$$
We use the open intervals $t>a$ and $x>1$ and fixed $u,v\ge1$. In particular we never assume a bound on a cube of side $s$.

Extract limits on rational points, also including fixed sides equal to one and any infinite sides. The product of the **finite** lengths times the density is separately convex on the grid by log convexity of the trace, also after any other sides tend to infinity. On a compact interior rectangle the bounded values on a slightly larger rectangle bound the two-sided secant slopes in each free coordinate. This gives continuous limits by approximation and convergence for either rounding to ticks. Sides pinned at one can be kept exactly there throughout. Denote the limiting densities by $Q$, and let $c=\lim c_n$.

The large-period operations agree with the extracted infinite sides. Indeed for any fixed grid length $b>0$ and $w\ge b$ in a given direction, with the other sides fixed,
$$
  0\le Q_n(w)-Q_n(\infty)
   \le (b/w)[Q_n(b)-Q_n(\infty)].                             \tag{4}
$$
The trace after Perron normalization decreases with time. Taking the other sides to infinity preserves (4). In each use take $b$ in the bounded region (3), rounding to ticks if needed. The right side tends to zero uniformly as $w$ grows. Successive limits therefore give the specified faces, including $Q(\infty,\infty,\infty,\infty)=0$. These arguments also give continuity in any remaining interior variable after such limits.

## 3. Comparing two different thresholds

Fix finite spectators $u,v\ge1$ and put $V=uv$, $q_*=Q(\infty,\infty,u,v)$. With the planar subtraction set
$$
 \mathcal Z(t,x)=\exp\{t x V[Q(t,x,u,v)-q_*]\},\qquad
 h(t)=t V[Q(t,\infty,u,v)-q_*].
$$
We show
$$
 h(t)\le d h(dt)\qquad (0<d<1,\quad dt>a).                       \tag{5}
$$
This is [A76](../yang_mills_mass_gap/circle/plaquette_gap_20261211/physical/gap/exterior.md#4-all-thermal-weights-at-once) with time interval $(a,\infty)$ and spatial interval $(1,\infty)$. The distinction matters when $dt<1$.

**Spectral expansions.** At fixed real $x>1$, $\mathcal Z(t,x)=\sum_i e^{t\eta_i(x)}$ with decreasing real exponents counted with multiplicity. On the grids subtract the corresponding finite-cutoff planar density in the log trace. Use $n$ times the log of each nonzero eigenvalue with that linear subtraction. At an earlier grid time tending to $b\in(a,t)$ the sum is bounded by (3) on compacts. Hence all exponents are bounded above and only boundedly many can exceed $-A$ at each fixed $A$. Extract ordered limits allowing $-\infty$. The terms below $-A$ cost at most the earlier sum times $\exp[-(t-b+o(1))A]$ at the later grid time. This proves the representation, using earlier times decreasing to $a$. The largest exponent is $h(x)$ by exchange of axes, (4) and growth at infinity. The same argument at fixed $t>a$ gives the expansion in $x>1$ with largest exponent $h(t)$, using earlier **spatial** lengths above one. Each list is determined by its sum by successively removing the largest terms.

These series extend separately to $\Re t>a$ at real $x>1$ and to $\Re x>1$ at real $t>a$. They agree on the real rectangle and are locally bounded on this cross by the sums at real parts. By (4), $\log\mathcal Z(t,x)/t$ converges to $h(x)$ uniformly on compact real spatial intervals as $t\to\infty$. Moreover $h(x)$ is nonincreasing, by the Perron normalization in the other direction, first at finite lengths of the long axis and then by (4).

**Exterior powers.** Let $E_k(t,x)$ be the elementary symmetric sum of degree $k$ in the time weights $e^{t\eta_i(x)}$, and $S_k(x)$ the average of the top $k$ exponents, equal to $-\infty$ at missing ranks. Then
$$
 S_k(x)=\lim_{T\to\infty}\frac{\log E_k(T,x)}{kT},\quad
 |E_k(t,x)|\le
 \begin{cases}
 E_k(\Re t,x)& x\text{ real},\\
 \mathcal Z(t,\Re x)^k &t\text{ real}.
 \end{cases}                                                     \tag{6}
$$
For the spatial extension use the signed permutation expansion [A70–71](../yang_mills_mass_gap/circle/plaquette_gap_20261211/physical/gap/exterior.md#2-exterior-powers-and-a-finite-rank-comparison). Each cycle of length $m$ contributes $\mathcal Z(mt,x)$ with modulus at most $\mathcal Z(t,\Re x)^m$. The local bounds allow the [logarithmic mean inequality A60](../yang_mills_mass_gap/circle/plaquette_gap_20261211/physical/gap/disc.md#3-continuation-along-the-boundary). It works with these intervals by translating the two coordinates separately and contracting each toward its own real center. Only the boundary has to stay on the cross.

Fix $x>p>1$, $x'=p+d(x-p)$. Use the direct disc from [A73–74](../yang_mills_mass_gap/circle/plaquette_gap_20261211/physical/gap/exterior.md#3-a-concentrated-clock). With $w=(1+z)/(1-z)$, $c_0=\sqrt{1-d^2}$ and $g_M(y)=(M+1)y/(M+y)$ take
$$
 P_M=g_M(\sqrt{c_0^2+d^2w^2}),\quad
 B_M=g_M(\sqrt{d^2+c_0^2/w^2}),\quad
 t(z)=T[\epsilon+(1-\epsilon)P_M],\quad x(z)=p+(x-p)B_M .
$$
The center is $(T,x)$. On the boundary arc $J=\{|\Im w|\ge c_0/d\}$ space is real. Off $J$ time is real. Throughout $\Re x(z)\ge p>1$, $\Re t(z)\ge\epsilon T>a$ for large $T$. With normalized arclength $\nu$, the measures $\mathbf1_J\Re P_M\,d\nu$ converge to $d\delta_1$ by A73, and $x(1)\to x'$.

For $b>a$, $A>0$ put $U(y)=\max\{-A,\log E_k(b,y)/(kb)\}$, continuous even at missing ranks by truncation. On $J$ use (6) and power-sum monotonicity to get $\log |E_k|/(kT)\le(\Re t/T)U(x(z))$ for $\epsilon T\ge b$. Off $J$ the second bound gives at most $(t/T)[h(p)+o(1)]$ uniformly for fixed $M,\epsilon$. Take the logarithmic mean at the center. Send $T$ to infinity, then $\epsilon$ to zero, then $M$ to infinity. On $J$ the spatial coordinate remains in a compact interval and converges uniformly near $1$. This yields $S_k(x)\le d U(x')+(1-d)h(p)$. Let $A$ and then $b$ tend to infinity. Thus
$$
               S_k(x)\le d S_k(x')+(1-d)h(p).
$$
This compares every partial sum with that of $\xi_i=d\eta_i(x')+(1-d)h(p)$. At any threshold $y$ maximize the partial sums minus $ky$, including $k=0$, to get $\sum_i(\eta_i(x)-y)_+\le\sum_i(\xi_i-y)_+$. Integration against $t^2e^{ty}\,dy$ gives
$$
       \mathcal Z(t,x)\le e^{t(1-d)h(p)}\mathcal Z(dt,x').
$$
Divide the log by $x$ and let $x\to\infty$. Since $x'/x\to d$, (4) proves (5). The anchor $p$ stays fixed.

## 4. Paying for three finite periods

Let $P_k(y)$ be $Q$ with $k$ entries equal to $y\ge1$ and the rest infinite. In particular $P_0=0$ and $P_3(1)=c$. Fix $a<r<1$. For $k=1,2,3$ use (5) with $t=y$ and $d=r/y$, retaining $k-1$ spectators at $y$ and taking the remaining spectator limits using (4). This gives
$$
 \begin{aligned}
 P_k(y)-P_{k-1}(y)
 &\le(r/y)^2[Q(r,\underbrace{y,\ldots,y}_{k-1},\infty,\ldots)-P_{k-1}(y)]\\
 &\le(r/y)^2[c+H/r-P_{k-1}(y)] .
 \end{aligned}                                                   \tag{7}
$$
At $y=1$ the time variable is interior to $(a,\infty)$ and the spectators can be pinned at one. The last line uses (3). The distance from the common upper bound $c+H/r$ retains a fraction at least $1-(r/y)^2$ at each step, so
$$
 P_3(y)\le [1-(1-r^2/y^2)^3]\,(c+H/r).
$$
At $y=1$ solve this inequality for $c$ and send $r\downarrow a$. This proves (1) including $a=0$ by continuity. Indeed $K(r)/r$ is the sum of $(1-r^2)^{-i}$ for $i=1,2,3$, bounded by $148/27$ up to $r=1/2$.

We will also use the estimate at every $y\ge1$. Since $1-(1-v)^3\le3v$ for $0\le v\le1$,
$$
  \boxed{\displaystyle
  \limsup c_{yn}\le3 y^2\,\frac{aH}{(1-a^2)^3}.}                \tag{8}
$$
For this claim start the extraction with a subsequence realizing the left side, rounding the fixed multiple $yn$ to ticks. Its $c$ is bounded by (1). Apply the preceding estimate to $y^4P_3(y)$ and send $r\downarrow a$. In particular (8) has a zero right side at $a=0$. The same argument applies to ordered upper limits at each fixed index by diagonal selection.

## 5. Two ways to apply the result

**Sparse scales with two clocks.** Under (2), select a subsequence with $a_jH_j\to0$. By (1), $\mathcal U c_{n_j}\to0$ and $\sup_j\mathcal U X_{n_j}<\infty$ there. These are exactly the two inputs of [the pressure formulation of the two-cut selection](WILSON_TWO_CUT_SCALES.md#4-what-the-long-cut-measures). In detail, for any integers $m_j\to\infty$ the costs satisfy
$$
 C_{2n}(1)\le 8 X_n,\qquad C_{2n}(m_j)/m_j
       \le 8[c_n+m_j^{-1}\log z_n(n)] .
$$
The selection uses one fixed sufficiently favorable index before refinement. Assuming [the companion propagation and field hypotheses](WILSON_TWO_CUT_SCALES.md#3-choosing-the-reference-scale-before-refinement) it gives a finite-dimensional spectral subspace below some positive energy, hence separation of zero from the positive spectrum. No uniqueness of the vacuum follows. The [finite matrix test](WILSON_CUT_PROBES.md#4-direct-eigenvalue-bounds) can supply upper bounds on the traces used here.

**Dyadic scales with only the short clock.** Let $L_j=2^{j-1}L_1$, $n_j=2^{j-1}n_1$. Put $D_j=a_j H_j/(1-a_j^2)^3$, with $H_j$ finite for each $j$. A first sufficient test is $\sum_j D_j<\infty$. Indeed
$$
                  X_{2n}\le X_n+15 c_n
$$
by subtracting $p_3(n,n,n)$ times volume and using residual monotonicity under the four successive enlargements, as in [the finite loss estimate](WILSON_TWO_CUT_SCALES.md#2-a-finite-loss-estimate). The first $X$ has finite upper limit by §2. Sum at each fixed finite endpoint, then use (8) at $y=1$. This recovers (2) without a separate ordinary-time assumption.

There is also a nonsummable allowance under the common physical rectangular, level comparison and field hypotheses of [the scale margin argument](WILSON_SCALE_MARGIN.md). With $D_j$ as above either line suffices,
$$
 \boxed{\begin{aligned}
        &\limsup_{j\to\infty} jD_j\le 32/77,\\
        &a_j\to0,\qquad \limsup_{j\to\infty} j a_j H_j\le 4/9 .
 \end{aligned}}                                                   \tag{9}
$$
For example take $a_j=j^{-2}$ for $j\ge2$. An eventual bound $H_j\le4j/9$ suffices. One may use the log of the raw partition ratio for $H_j$, so the ratio may grow exponentially in the doubling index.

**Using the next size for the shorter period.** Write $q$ for the limiting excess density in physical units. From (5), (3) and (1), if $t>a_j$ and every other finite spectator is at least $L_j$, removing the period $tL_j$ with at least one other direction already infinite costs
$$
 L_j^4 [q(tL_j,\ldots)-q(\infty,\ldots)]\le D_j/t^2 .          \tag{10}
$$
Indeed for $a_j<r<t$ the bound is $(r/t)^2(c_j+H_j/r)$ with $c_j=L_j^4q(L_j,L_j,L_j,\infty)$. Send $r\downarrow a_j$ as in §4. At $t=a_j>0$ the same upper bound follows from (3) on the grid at $s_j$ and continuity of the common physical extraction at the length in question. In particular at $t=a_j=1/2$ one may directly use $s_j\le n_j/2$. Only lengths at least $L_1$ are needed in the applications of (10). The asymmetric extraction in §2 agrees with the common physical limits there by (4).

Take an integer $m\ge1$ with $a_{j+m}\le2^{-m}$ eventually. The choice $m=1$ always works, and when $a_j\to0$ we can take any fixed $m$. Write $x=4^{-m}$ and $M_j=\max_{j\le i\le j+m+1}D_i$. For the last finite length $L_j$, use (10) from index $j+m$ at time $2^{-m}$. Multiplication by $2^{-4m}$ to express densities in units of $L_j$ gives $L_j^4 q(L_j,\infty,\infty,\infty)\le x M_j$. For the last length $2L_j$ the bound is $xM_j/16$ by shifting one index.

Let $h_k$ be $L_j$ times the largest bulk-subtracted exponent with $k$ of the three sides doubled from $L_j$. Thus $h_k=2^k L_j^4 q(\text{three sides},\infty)$. Remove shorter sides first. While a short spectator remains use (10) from $j$ at cost $M_j$ per side in units of $L_j^4$. Once all remaining spectators are doubled or infinite, use $j+1$ at cost $M_j/4$ for a short side and $M_j/16$ for a doubled side. Use the preceding bound for the final side. This yields
$$
 \begin{aligned}
 h_0&\le(2+x)M_j, &
 h_1&\le 2(1+1/4+x/16)M_j,\\
 h_2&\le4(1/4+1/16+x/16)M_j, &
 h_3&\le8(2/16+x/16)M_j .
 \end{aligned}
$$
For instance in $h_1$ removing the first short side leaves one short side and one doubled side. The doubled side permits charging the second short side at the next index.

Put $u=\log(L/L_1)$, write $c(u)$ for the limiting vacuum correction and $A(u)=\int_0^u c(v)\,dv$. By the [three spatial chords](WILSON_DYADIC_TEST.md#2-the-cost-between-successive-cubes), the integral over this doubling is at most
$$
 \frac{h_0+h_1+h_2+h_3}{4}
       \le \left(\frac{27}{16}+\frac{15x}{32}\right) M_j .
$$
The weights are $1/4$ since each cubic Bernstein polynomial integrates to $1/4$ and $c\,du$ is the top exponent times $dL$. In (9) we have $c(u)=O(1/u)$ by (8), and $\limsup j M_j=\limsup jD_j$ for every fixed $m$. Sum the integral estimates. For $m=1$ the coefficient is $231/128$, and $(231/128)(32/77)=3/4$. If $a_j\to0$, take the upper limit in $u$ first and then send $m\to\infty$, using $(27/16)(4/9)=3/4$. Either way $\limsup A(u)/\log u\le3/4$.

By [the strict exponent bound (1)](WILSON_SCALE_MARGIN.md#1-result) the bulk-subtracted cube partition $W(u)$ satisfies
$$
   W(u)\le C e^{\lambda A(u)}=O(u^\gamma)
   \qquad\text{for some }\lambda<4/3,\quad 3\lambda/4<\gamma<1.
$$
Thus $W(u)(1-e^{-c(u)})\to0$. The [integer crossing inequality](WILSON_SCALE_CLOSURE.md#2-an-integrality-obstruction-to-growth) precludes unbounded $W$, because every late upward crossing of an integer plus $2/e$ needs that product above $1/e$. This gives bounded $X$ on the common limiting family and $c\to0$. Apply the [four-length conclusion and field implication](WILSON_SCALE_CLOSURE.md#1-statement-and-normalization) on that extraction. If the strict exponent improvement is omitted, the strict versions of (9) follow directly from the vanishing increments of $\exp(4A/3)$ in that reference.

**What failure would require.** Suppose the same physical hypotheses hold and positive energies accumulate at zero. For $a_j=j^{-2}$, whenever the fixed-shape upper limits are finite on a tail, (9) and $Y_n(s)\ge\log z_n(s)$ force
$$
 \limsup_{j\to\infty}
   \frac{\mathcal U Y_{n_j}(s_j)}{\log(L_j/L_1)}
       >\frac{4}{9\log 2}.
$$
For even clocks the opposite-cut mutual information must exceed half this rate in upper limit. At $a_j=j^{-3}$ the necessary growth is stronger, with $\limsup_j \mathcal U Y_{n_j}(s_j)/j^2>4/9$. Thus **any fixed polynomial bound in physical side** on the raw ratio at this latter schedule suffices for separation. The clock $L_j/j^3$ still tends to infinity in physical units. An exponential in spatial volume does not supply the polynomial bound.

All these implications concern physical lengths on the same bare trajectory, with mesh refinement first at each fixed shape. None asserts the required Wilson trace growth or constructs the fields.

## 6. How close is the coefficient?

**Discrete rectangular spectra.** Use the modular function $B$ in [A80](../yang_mills_mass_gap/circle/plaquette_gap_20261211/physical/gap/sharp.md#1-a-modular-function-with-nonnegative-integer-coefficients), with $B(t)=B(1/t)$ and $\log B(t)=b_0 t+O(e^{-\pi t})$ at infinity, $b_0=\pi/12$. At each $n$ fix $g=\beta n^2$, $0<\beta<1$, across all shapes. On four periods $\ell_i$ of product $W$ set
$$
 Z(\ell)=\sum_{m=0}^3\prod_{i\ne m}B(g\ell_i^2/W).
$$
Each spatial factor can be inverted to have an argument linear in time. Products and the direct sum preserve discrete positive power sums with integer multiplicities in all directions. The bulk is zero by taking all periods large together at fixed $g$. In units of $n$ the cube trace at time $t$ is
$$
    B(t/\beta)^3+3 B(t/\beta)^2 B(t\beta).
$$
The largest exponent is $3b_0/\beta$, unique since $\beta<1$. Thus $c_n=3b_0/\beta$. For any fixed $0<a\le1/2$, after removing this exponent at time $a$ we find
$$
 H=\frac{b_0}{\beta}(a^{-1}-a)+\log 3+o(1),\qquad
 \frac{c_n}{aH}\longrightarrow\frac{3}{1-a^2}\quad(\beta\downarrow0).
$$
For each $\beta$ the trace is finite throughout refinement. In particular the leading constant 3 as $a\downarrow0$ in (1) cannot be lowered using just the rectangular power sums. Even the bound $3aH$ fails at positive $a$ for these data. This example makes no claim of a common local Wilson action, compatibility with shifted tori or a common bare trajectory across $j$.

**The scalar inequalities.** For $a>0$ and each finite list of lengths $x_i\ge a$ set
$$
 Q=C\left[1-\prod_i(1-a^2/x_i^2)\right],\qquad C>0,
$$
where an infinite length contributes factor one. Then $Q$ decreases in each coordinate and each directional excess is exactly proportional to the inverse square of that length. In (7) at $r=a,y=1$ all three inequalities are equalities, with $c=C[1-(1-a^2)^3]$ and $H=a C(1-a^2)^3$. This saturates (1) at every $a$. The log partition in one length is of the form $A t+B/t$ with $B\ge0$. Where $B>0$ the normalized trace tends to one with an algebraic correction, impossible for a discrete trace finite at a positive time with simple maximum. This example tests only the scalar part of the proof.

The [Lean audit](UnifiedTheory/Audit/WilsonAspectPressure.lean) covers the pressure tail algebra, the three-step estimate with errors, solving for the coefficient, its monotonicity, the bound at larger sides, the mixed-box coefficients and passage to zero. The [checker](scripts/CheckWilsonAspectPressure.lean) lists 24 declarations. Run `python3 -B scripts/wilson_aspect_pressure.py` to reproduce the rational and spectral controls in the [record](data/wilson_aspect_pressure.json). The spectral extraction, analytic disc, field construction and physical Wilson estimates are outside these checks.
