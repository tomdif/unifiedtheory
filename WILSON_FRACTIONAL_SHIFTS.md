# A Wilson gap test on two ordinary four-cubes

30 December 2026 (New York) · Proof for review · [Coupling intervals](WILSON_FRACTIONAL_INTERVALS.md) · [Half shifts](WILSON_HALF_SHIFT_AMPLIFICATION.md) · [Integer check](scripts/check_wilson_fractional_shifts.py) · [Progress](WILSON_MASS_GAP_PROGRESS.md)

A [further comparison at aspect two](WILSON_SHIFTED_SECTORS.md) uses the same momentum subsets in both clock readings. It permits $U_N((2N)^3)\le .097382$ for a gap on spatial sides at least $4N$, using the fractional rows here after the first step.

## 1. A test that uses no shifted integrals as inputs

On periodic integer lattices take the isotropic four-dimensional $SU(2)$ Wilson weight $\exp(b\operatorname{Tr}U_p/2)$ at **one** $b>0$, in all electric sectors. Write $Z(n)$ for the ordinary partition function on the four-cube of side $n$, and $f$ for the infinite-volume log partition per site. Define
$$
       d_2(n)=16\log Z(n)-\log Z(2n),\qquad
       F(n)=\log Z(n)-n^4 f.
$$
Let $\gamma(c)$ be the gap per time step above the Perron vector for the positive gauge-projected transfer on the spatial triple $c$. A missing second positive eigenvalue gives infinite gap. The following are sufficient conditions.

| Integer size | Assumption | Spatial sides covered | Lower bound on $\gamma(c)$ |
|---|---|---|---|
| $n$ a positive multiple of 60 | $d_2(n)\le .19337$ | $c_i\ge 1.7n$ | $.09466/n$ |
| $n\ge 1000$ | $d_2(n)\le .19183$ | $c_i\ge 2\lceil17n/20\rceil$ | $.14476/n$ |
| $n$ a positive multiple of 60 | $F(n)\le .012888$ | $c_i\ge 6.8n$ | $.02366/n$ |

The first comparison requires no estimate on $f$. It permits the ratio $Z(2n)/Z(n)^{16}$ to be as small as $\exp(-.19337)$. The third row allows a choice among three starting scales. For comparison the [earlier delayed entropy calculation](WILSON_DELAYED_ENTROPY.md#1-conditional-bounds) used $d_2(n)\le .06560$ at $n\ge40000$ in its last row.

On a family with lattice spacing $\epsilon\to0$, using $n$ a multiple of 60 with $n\epsilon\to R>0$, the first row would give a limiting transfer rate at least $.09466/R$ if the estimate holds eventually. A strict limiting inequality suffices. See §6 for the scope of this statement. **The requisite bound on these Wilson integrals at bounded physical size remains open.**

## 2. The trace statement

Use the [transfer and gluing properties](WILSON_HALF_SHIFT_AMPLIFICATION.md#2-the-half-shifts-and-their-absolute-bounds) of the ordinary Wilson integrals. Write $T_c$ for the transfer, $\ell_c$ for its Perron eigenvalue, and
$$
     U_t(c)=\operatorname{Tr}(T_c/\ell_c)^t-1,\quad
     D_t(c)=\log(1+U_t(c)),\quad
     p(t,c)=\frac{\log Z(t,c)}{t\prod_i c_i}.
$$
The pressure is symmetric and nonincreasing in every length. At fixed spectators $t p(t,c)$ is convex by Hölder. These properties use the positive spectrum, and the limit $p(\infty,c)$ exists. In particular $D_t(c)=t\prod_i c_i[p(t,c)-p(\infty,c)]$.

Take even $s_0\ge4$ and an integer $a_0\ge2$. Require $r\le s_0/a_0\le2$, with the lower bound $r$ in a chosen row below. The sole input is $U_{a_0}(s_0,s_0,s_0)\le u$. Put $s_j=2^js_0$. If all three sides double in the first step, use a new **integer** clock $a_1$ with $s_1/a_1\in[3/2,2]$ and $a_1/a_0\ge\alpha$. Later full steps double the current clock. For $\alpha=2$ one can use $a_1=2a_0$. All three conclusions hold with $c_i\ge s_0$.
$$
 \boxed{\begin{aligned}
     \gamma(c)&\ge G/s_0,\\
     U_t(c)&\le e^{-Gt/s_0} &&(t\ge2^{16}s_0,\ c_i\le2t),\\
     U_t(c)&\le e^{-Ht/s_0} &&(t\ge s_0,\ c_i\le3t/2).
 \end{aligned}}                                                     \tag{1}
$$

| $r$ | $u$ | $\alpha$ | $G$ | $H$ |
|---:|---:|---:|---:|---:|
| $3/2$ | .009706 | 2 | 4.12095646 | 3.54976443 |
| $3/2$ | .02000 | 2 | 2.72566658 | 2.16805723 |
| $3/2$ | .03000 | 2 | 1.66171093 | 1.15048147 |
| $3/2$ | .035214 | 2 | 1.02823005 | .60513275 |
| $3/2$ | .03800 | 2 | .51660784 | .26539314 |
| $3/2$ | .03880 | 2 | .10904903 | .05801602 |
| $3/2$ | .03882 | 2 | .05978613 | .03120996 |
| $17/10$ | .06300 | $113/50$ | .24639206 | .12750748 |
| $17/10$ | .06330 | $34/15$ | .16092786 | .08413863 |
| 2 | .09550 | $53/20$ | .07662268 | .03990187 |
| 2 | .09590 | $8/3$ | .09424558 | .05089688 |

The [full record](data/wilson_fractional_shifts.json) gives 22 implications. The last two rows use different clock restrictions. For $s_0=2n,a_0=n$, take $a_1=\lfloor8n/3\rfloor$. For $n\ge40$ the first of these two rows applies with ordinary purity at least $.84085$. For $3\mid n$ the second applies with purity at least $.84030$. Purity here means $Z(2n)/Z(n,2n,2n,2n)^2$. The conversion follows in §6.

## 3. Keep the reflection multiplicities at the intermediate clock

At a stage of side $s$ and clock $a$, double $q$ of the eligible sides from $s$ to $2s$, leaving the spectators fixed. In the resulting triple $c$ group the excited eigenvalues of $(T_c/\ell_c)^a$ by the subset $A$ of the $q$ axes with odd momentum index. Let $b_A$ be their sum. Put $V=U_a(c)$, $X=U_s(c)$ and $W=U_{2a}(c)$. For $J$ among the doubled axes write $P_J$ for the trace at $a$ closed by translation by $s$ on $J$, with the Perron term removed. Then
$$
 P_J=\sum_A(-1)^{|A\cap J|}b_A,\qquad P_\varnothing=V .
$$
For $J\ne\varnothing$ this depends only on $j=|J|$, by permutation symmetry of these equal axes. Denote it by $P_j$.

Each eigenvalue $x$ in group $A$ occurs there at least $d_A=2^{|A|}$ times. Reflection reverses momentum, and an odd label on a cyclic side $2s$ cannot equal either 0 or $s$ because $s$ is even. Thus $x\le b_A/d_A$. For every integer clock $t$ with $t/a\ge\lambda\ge1$,
$$
 U_t(c)\le\sum_A d_A(b_A/d_A)^\lambda.                             \tag{2}
$$
In fact $x^{t/a}\le x^\lambda\le x(b_A/d_A)^{\lambda-1}$. Sum the inequalities in each group. The case $\lambda=1$ follows directly. Finite partial sums suffice by positivity. The earlier comparison at $s$ interpolated between the two total traces at $a$ and $2a$. Equation (2) keeps the individual group bounds until the last sum.

Suppose $V\le v$ and $|P_j|\le p$ for $1\le j\le q$. Put
$$
 \begin{aligned}
 K_{hj}&=\sum_i(-1)^i\binom hi\binom{q-h}{j-i},\\
 L_h(\sigma)&=\frac{v+p\sum_{j=1}^q K_{hj}\sigma_j}{2^{q+h}},\\
 B_{q,\lambda}(v,p)
    &=\max_{\sigma\in\{-1,1\}^q}
          \sum_{h=0}^q\binom qh 2^h [L_h(\sigma)]_+^\lambda .
 \end{aligned}                                                       \tag{3}
$$
Use zero for invalid binomial coefficients and $[x]_+=\max(x,0)$. Inverse Fourier transformation gives $b_A/d_A$ by replacing $v$ by $V$ and $p\sigma_j$ by $P_j$ in $L_{|A|}$. Increasing $V$ can only increase the bound. The positive part extends it to the whole sign box, including vertices with negative coordinates after inversion. Convexity bounds it by the largest vertex value, since each point of the box is a convex combination of its vertices. Thus $U_t(c)\le B_{q,\lambda}(v,p)$. At most eight vertices are needed. This avoids a sign assumption at noninteger powers. At power two the [positive quadratic formula](WILSON_HALF_SHIFT_AMPLIFICATION.md#3-what-the-seven-inequalities-buy) also applies.

## 4. Propagation on integer periods

Use $r\le s/a$ at each stage. At stage zero use the table value, at later stages use $3/2$ while three sides remain eligible and 2 after a side freezes. Suppose $v_-,w_-$ bound $U_a,U_{2a}$ on the previous corner, with one of the $q$ sides shortened to $s$. Then
$$
  1+V\le (1+v_-)^2(1+X)^{1/r},\qquad
  |P_J|\le (1+w_-)(1+X)^{1/r}-1\quad(J\ne\varnothing).              \tag{4}
$$
For the first inequality use pressure monotonicity at $a$ and exchange the time $s$ with the side $2s$ to compare Perron factors. For the second choose a shifted axis. In that plane the periods $(a,s),(0,2s)$ can be replaced by $(a,s),(2a,0)$, with the other half shifts on the first period. The twice-shifted spectators close exactly. Reading along the chosen axis gives time $s$ with the new spatial length $2a$. The ratio of the new to old Perron factors is at least one by monotonicity at infinite time, since $2a\le2s$ and the four-volumes agree. Bounding the signed excited trace by its absolute sum then gives the [ordinary trace inequality](WILSON_HALF_SHIFT_AMPLIFICATION.md#2-the-half-shifts-and-their-absolute-bounds). This sign of the Perron comparison is needed for the absolute value. Replacing $a/s$ by $1/r$ only enlarges both bounds.

At the undoubled corner start with $v=u,w=u^2,x=u^r$, now using $u$ for the current input. For each successive corner start with $v=(1+v_-)^{2r/(r-1)}-1$, $x=\min(v,v^r)$, using $X\le V$ in (4). Repeatedly apply
$$
 \begin{aligned}
 v&\gets\min\{v,(1+v_-)^2(1+x)^{1/r}-1\},\\
 p&\gets\min\{v,(1+w_-)(1+x)^{1/r}-1\},\\
 x&\gets\min\{x,B_{q,r}(v,p)\}.
 \end{aligned}                                                       \tag{5}
$$
Save $v_q=v,x_q=x,w_q=B_{q,2}(v,p)$. Every update gives a bound, so one can stop at any finite iteration. In the first full step with three doubled sides use $B_{3,\alpha}(v,p)$ for the output at $a_1$. For example with $r=2,u=.09590$ the bound at $2a_0$ on the fully doubled spatial box is $.131183$. The later integer clock $8a_0/3$, when available, gives $.038736$, within the range of the $3/2$ calculation.

For a fixed target triple clip each side at $s$ and let $f_0$ count those still at the cap, including ties. Compute corners $j=0,\ldots,f_0$. If all eligible sides reach $2s$, carry the full-step bound into the same class. This includes $f_0=0$, when the update is simply squaring. If only $q<f_0$ reach $2s$, freeze the other sides at their targets and use the new clock $s$. In class $q$ the available bound is
$$
       \max_{q\le j\le f_0}(1+x_j)^{2^{f_0-j}}-1 .                 \tag{6}
$$
Take the maximum over all incoming bounds to a class. A frozen side stays fixed. All classes below three use the same clock, half the new side.
The same interpolation works at the earlier clock. With two spectators fixed, for $s\le M\le2s$ and $a\le s$,
$$
       D_a(M)\le \frac M{2s}D_a(2s)+(2-M/s)D_a(s)
                   \le \max\{D_a(2s),2D_a(s)\}.                   \tag{7}
$$
Indeed $p(a,2s)\ge p(s,2s)=p(2s,s)\ge p(\infty,s)$. Use convexity of $M p(a,M)$ between $s$ and $2s$, then $p(\infty,M)\ge p(\infty,2s)$. Substitution gives (7). This proves (6) at $a=s$, including odd intermediate sides. Using (7) with the actual input clock gives a bound on **all** target sides up to $2s$ by replacing $x_j$ by $v_j$ and starting the maximum in (6) at zero.

## 5. The infinite sequence and the early clocks

Let $K=65536$. After 16 stages the [directed calculation](scripts/wilson_fractional_shifts.py) checks $K u<e^{-G a/s_0}$ for every class at its own clock $a$, using $a\le 2s/3$ in class three and $a=s/2$ in the other classes. At that point keep each target's ratio fixed and simply double its clock thereafter. Here are the constants in the [infinite tail argument](WILSON_HALF_SHIFT_AMPLIFICATION.md#6-an-explicit-infinite-tail).

While enlarging an eligible side from $s$ to $m\in[s,ds]$, pressure and the same time exchange as in (4) give $D_a(\mathrm{new})\le dD_a(\mathrm{old})+(a/s)D_s(\mathrm{new})$. This costs a factor at most $3d$ in $D_a$. Through three directions $U_a$ grows to at most $(1+u)^{(3d)^3}-1$. For $d=2$ this is at most $256u$, and for $d=4$ it is at most $Ku$, using $u\le 1/K$. Squaring after the first bound proves persistence of the smallness condition. For $s\le t<2s$ use the second bound once to reach sides at most $2t$ and power from $a$ to $t$. This proves the second line of (1). Keeping any finite triple fixed and sending $t$ to infinity proves the first.

For the third line choose $s$ with $s\le 3t/2<2s$. The current clock satisfies $a\le t$. At stage zero use (6) with $q=0$ at clock $s_0$, including the fully doubled corner in the maximum. At stages 1 through 15 the verifier checks the maximum from (7) at the input clock against $e^{-Ha/s_0}$, then powers to $t$. At all later stages the same infinite tail estimate with $d=2$ suffices. This gives a trace bound starting at the very first side.

## 6. From two cubes to the trace input

Take $a_0=n$ and $n<s_0\le2n$. Keep the spatial triple $c=(s_0,s_0,s_0)$ fixed in the following purity,
$$
  \mathcal P=\frac{Z(2n,c)}{Z(n,c)^2},\qquad
  -\log\mathcal P=2ns_0^3[p(n,c)-p(2n,c)]
                    \le\frac{(s_0/n)^3}{8}\,d_2(n).              \tag{8}
$$
The inequality uses monotonicity at both endpoints. For the thermal probabilities at $n$ the largest entry $p_0$ satisfies $p_0\ge\mathcal P$. Also $\mathcal P\le p_0^2+(1-p_0)^2$ by merging the other entries. Consequently for $0<u<1$,
$$
  \mathcal P\ge\frac{1+u^2}{(1+u)^2}
           \quad\Longrightarrow\quad U_n(c)=1/p_0-1\le u .         \tag{9}
$$
This also proves the purity conversions in §2. For the first two rows of §1 set $s_0=2\lceil17n/20\rceil$ and $a_1=\lfloor4s_0/3\rfloor$.

* For $60\mid n$, $s_0/n=17/10$ and $a_1/n=34/15$. Equations (8) and (9) give $u=.06330$ when $d_2(n)\le .19337$.
* For $n\ge1000$, $17/10\le s_0/n\le851/500$ and $a_1/n\ge113/50$. Now $d_2(n)\le .19183$ gives $u=.06300$.

In both cases $3/2\le 2s_0/a_1\le2$. The table in §2 gives the rates after dividing $G$ by $s_0$. The integer check uses seven positive terms of the series for $2\operatorname{atanh}((x-1)/(x+1))=\log x$ at $x=1/\mathcal P_{\rm required}$ to verify the decimal allowances.

For the third row use $d_2(n)=16F(n)-F(2n)$ and $F\ge0$. If $d_2$ is at least $.19337$ at $n,2n,4n$, then $4096F(n)\ge273(.19337)$. This contradicts $F(n)\le.012888$. Applying the first row at a successful scale proves the third.

**Consequence for a refining family.** Suppose ordinary $F(n)$ and $d_2(n)$ have limits $\mathcal F(R)$ and $\mathcal D(R)$ on a common extraction for $n\epsilon\to R$, including all dyadic multiples of $R$ and rounding to multiples of 60. Suppose also that the conclusion of a uniform positive transfer rate in physical units on all sufficiently large physical rectangles fails on that extraction. Then
$$
        \mathcal D(R)\ge .19337,\qquad
        \mathcal F(R)\ge .19337/15                                \tag{10}
$$
at every such $R$. Otherwise the first row applies eventually, or the identity $\mathcal F(R)=[\mathcal D(R)+\mathcal F(2R)]/16$ and its iterates contradict nonnegativity. This gives a definite lower bound on the finite-size correction any failure of that uniform estimate would require. The implication is one-way. Passing a transfer rate to a nontrivial continuum Hamiltonian requires the separate field, limit and phase arguments, for example the [selected-spectrum inputs](WILSON_SELECTED_HOLE.md).

## 7. A direct implication for the low-mass problem

There is a stronger statement for the [single-walk construction](WILSON_SINGLE_WALK_SPECTRUM.md#1-the-remaining-wilson-test). Use its sampling, projection, common-limit and selection hypotheses on the same refining sequence, with $k$ ticks per physical time unit, independent of the period at fixed mesh. Require these inputs on the subsequences in use, with the same selected theory. **No limit of the auxiliary cube pressures is needed.**

Fix $R>0$. Suppose that on infinitely many meshes there exists some positive multiple $n$ of 60, possibly a different choice at every mesh, satisfying
$$
                   n\le Rk,\qquad d_2(n)\le .19337.               \tag{11}
$$
All ordinary auxiliary integrals use the actual bare coefficient of that mesh. Then the selected mass gap is at least $.09466/R$. In particular this test would exclude both a null shell and positive masses accumulating at zero.

Here is the estimate before taking limits. On those meshes take $s_0=1.7n$, $L=Pk$ and $Q=T_{(L,L,L)}/\ell_{(L,L,L)}$. Put $\psi$ for its unit Perron vector. For each fixed sampled walk, its conditional fine-field reading is bounded in modulus by one and fits in a positive strip of length $b\le Ck$. Denote its normalized strip operator by $B$, so $\|B\|\le1$ by [kernel domination](WILSON_INFINITE_TRANSFER.md). For integer physical delay $j$ the reflected return is
$$
       C_j=\frac{\operatorname{Tr}(Q^{L-2b-jk}B^* Q^{jk}B)}
                         {\operatorname{Tr}Q^L}.
$$
Put $l=L-2b-(j+2)k$. For $P$ large at fixed $j$ we have $l\ge 2L/3$ and $l\ge s_0$. The outer powers for delays $j,j+1,j+2$ differ from the Perron projection in trace norm by at most $U_l\le e^{-Hl/s_0}$ from (1), with $H=.08413863$. Keep the common denominator, which is at least one. The second difference of the three leading numerators is
$$
             \langle B\psi,Q^{jk}(1-Q^k)^2 B\psi\rangle .
$$
The factor $(1-Q^k)^2$ removes the Perron state. Equation (1) and $s_0\le1.7Rk$ now give
$$
 |C_j-2C_{j+1}+C_{j+2}|
    \le e^{-(.09466/R)j}
          +4\exp\!\left(-\frac{H(P-2C-j-2)}{1.7R}\right).           \tag{12}
$$
The error is uniform in the mesh. Take one common limiting choice along the successful meshes first and then let $P$ tend to infinity, at each fixed delay. This gives the [exponential walk criterion](WILSON_SINGLE_WALK_SPECTRUM.md#1-the-remaining-wilson-test) with a common rate for all walks. The proof takes care of the order of limits even when the finite spatial cube and the number of time slices increase simultaneously.

There is also a version with **no divisibility constraint**. On infinitely many meshes require some integer $1000\le n\le Rk$ with $d_2(n)\le .19183$. The second row in §1 gives the same argument with $s_0\le1.702Rk$, $H=.12750748$ and selected mass at least $.14476/R$. These are two independent sufficient tests.

In particular, if the selected theory is gapless under these hypotheses, then for **every** fixed $R$ all sufficiently fine meshes satisfy $d_2(n)>.19337$ simultaneously at every multiple of 60 in $[60,Rk]$. Moreover
$$
 \liminf_{k\to\infty}\ 
       \min_{\substack{60\mid n\\60\le n\le Rk}} F(n)
                                  \ge .19337/15 .                 \tag{13}
$$
For any fixed $J$ apply the preceding statement at the larger radius $2^J R$, use $J$ terms of the dyadic identity for $F$ from §6 and discard the nonnegative remainder. Then let $J$ tend to infinity. This quantifies the pressure obstruction for the selected theory even if the scale of a possible small correction moves with the cutoff. Proving (11) on the actual weak-coupling trajectory is the remaining dynamical step for this argument.

## 8. What the checks establish

The [Arb computation](scripts/wilson_fractional_shifts.py) agrees at 160 and 256 bits after outward rounding. The [second calculation](scripts/check_wilson_fractional_shifts.py) uses only integers and rational numbers, a different iteration count and the full character table. For powers $p/q$ it verifies the upper grid point by comparing integer $q$th powers. It proves $2Ku<1$ simultaneously for all classes after at most nine stages in every listed case. If this occurs at stage $N$, $G=2^{-N}$ works since $a\le2^{N+1}s_0/3$ and $\log 2>2/3$. This gives [independent smaller positive rates](data/wilson_fractional_integer.json). The larger rates and early-time estimates in (1) use Arb.

The [model controls](scripts/wilson_fractional_models.py) include 4,500 power comparisons on finite spectra with the prescribed reflection orbits. The Gaussian tests cover 210 shifted determinants, 135 fractional bounds, 846 intermediate lengths and 45 two-cube comparisons. The second difference in (12) is checked with 288 rational strip matrices. See the [record](data/wilson_fractional_models.json). The [Lean file](UnifiedTheory/Audit/WilsonFractionalShiftBounds.lean) and [axiom list](scripts/CheckWilsonFractionalShiftBounds.lean) check 27 deductions including (2) for finite partial sums, the convex combination inequality, clock rounding, the three-scale pressure implication, the scalar second difference and the tangent inequality used in the coupling calculation. The transfer construction, passage to the infinite sequence and graph estimates remain analytic arguments for review. The following commands run from the project root.

~~~sh
python3 -B -W error scripts/wilson_fractional_shifts.py
python3 -B -W error scripts/check_wilson_fractional_shifts.py | diff -u data/wilson_fractional_integer.json -
python3 -B -W error scripts/wilson_fractional_models.py | diff -u data/wilson_fractional_models.json -
python3 -B - <<'PY'
import os, sys
sys.path.insert(0, "scripts")
import check_wilson_invariant_return as replay
replay.AUDITS = ("FractionalShiftBounds",)
replay.verify_lean(os.environ.copy())
PY
~~~
