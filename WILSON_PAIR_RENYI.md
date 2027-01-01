# A fractional moment of two Wilson slices

30 December 2026 (New York) · Proof for review · [Finite records](WILSON_PAIR_REGENERATION.md) · [Earlier second moment](WILSON_QUARTER_PAIR.md) · [Lean deductions](UnifiedTheory/Audit/WilsonPairRenyi.lean) · [Replay](scripts/check_wilson_pair_renyi.py) · [Progress](WILSON_MASS_GAP_PROGRESS.md)

## 1. A single probability estimate

Use the ordinary isotropic periodic four-dimensional $SU(2)$ Wilson law at one bare coefficient $b>0$, with all sectors. On a cube of side $s$ divisible by 28, take the complete spatial fields at times 0 and $s/4$. Write $W$ for the law of this pair, $\pi$ for the one-slice marginal and $m=dW/d(\pi\otimes\pi)$. Define
$$
 M_\alpha=\int m^\alpha\,d(\pi\otimes\pi),\qquad
 D_\alpha=\frac{\log M_\alpha}{\alpha-1}.
$$
Under the [fractional shift comparison](WILSON_FRACTIONAL_SHIFTS.md#2-the-trace-statement) the following implication holds at this cutoff.
$$
 \boxed{\quad M_{3/2}\le1.00375
   \quad\Longrightarrow\quad
   \gamma(c)\ge .08481591/s\quad(c_i\ge9s/7).\quad}                 \tag{1}
$$
Here $\gamma$ is the transfer gap per tick on the indicated spatial triple at the same coefficient. One can also use $M_{3/2}=\mathbb E_W\sqrt m$. Neither an earlier trace nor an independent pressure measurement is an input to (1). Section 5 gives an integer rounding option. The [reverse comparison](#6-what-the-pressure-bounds-prove-for-the-actual-pair) shows that the two-cube pressure test implies this test on a larger cube. In particular the required smallness on a refining weak-coupling family at bounded physical size remains open.

For context, the [earlier Rényi estimate](WILSON_QUARTER_RENYI.md) uses a likelihood of all the cuts on a circle. The argument below only requires an adjacent pair. It works for every order $\alpha>1$. For orders below two it permits examples with arbitrarily large second moments, as discussed in [the companion note](WILSON_PAIR_REGENERATION.md#4-the-role-of-rare-labels).

## 2. From one pair to a spectral moment

Use the [finite-box transfer and gluing assumptions](WILSON_HALF_SHIFT_AMPLIFICATION.md#2-the-half-shifts-and-their-absolute-bounds). The argument here only needs a real self-adjoint positive semidefinite transfer $Q$ in Perron units with nonnegative kernels and finite positive integer traces. Take finite matrices or the continuous positive kernels on the compact cut space of a finite Wilson lattice. Omit null modes. Write
$$
 z(t)=\operatorname{Tr} Q^t,\quad Y(t)=\log z(t),\quad Z=z(s),
 \qquad p_i=q_i^s/Z,\quad q_0=1 .
$$
Use an even $r\ge4$ dividing $s$ and measure at separation $s/r$. Only this pair changes in the definition of $m$. For $\alpha>1$ put
$$
 \theta=1-1/\alpha,\qquad k=1+(1-2/r)\theta,\qquad
 \beta=1/k,\qquad q=r/k .
$$
The statistical inequality is
$$
 \boxed{\quad kY(s/k)-Y(s)
     = k\log\sum_i p_i^\beta
     \le \theta D_\alpha =\frac{\log M_\alpha}{\alpha} .\quad}       \tag{2}
$$
Equivalently $(1-2/r)H_\beta(p)\le D_\alpha$ with $H_\beta$ the Rényi entropy. At order one this gives $(1-2/r)H(p)\le I(W)$ by taking the limit at fixed cutoff. For $r=4$, $\alpha=3/2$, the left side of (2) is $(7/6)Y(6s/7)-Y(s)$.

Conjugate $A=Q^{s/r}/Z^{1/r}$ into $L^2(\pi)$ as in the [two-slice calculation](WILSON_QUARTER_PAIR.md#2-an-inequality-for-a-positive-transfer). Write $a$ for its kernel. The density of the $r$ cuts relative to $\pi^{\otimes r}$ is $\prod_{j=1}^r a(X_j,X_{j+1})$ with cyclic indices. Its integral is $\operatorname{Tr}A^r=1$ and each consecutive pair has density $m=a\,A^{r-1}$, with the second factor denoting the kernel of the operator power. The proof of (2) also works with a common reference probability $\rho$ on each cut in place of $\pi$ and with the likelihood relative to $\rho\otimes\rho$. Use a positive density bounded above and away from zero relative to $\pi$ and conjugate accordingly.

**Estimating the cycle integral.** Allow a symmetric measurable function $0\le u\le1$ on pairs. Use $u=1$ for (2). Put $b_0=a u$ and let $B_0$ be its integral operator. Products and powers of kernels inside integrals are pointwise unless otherwise indicated. Define
$$
 h=\frac r{r-\theta},\qquad
 J=\int\prod_{j=1}^r b_0(X_j,X_{j+1})^h\,d\pi^{\otimes r},\quad
 C=\int b_0^h\,d\pi^{\otimes2},\quad M=\int(m\cdot u)^\alpha\,d\pi^{\otimes2}.
$$
If $L$ is the symmetric operator with kernel $b_0^h$, then $C=\langle1,L1\rangle\le\|L\|_{\rm op}\le J^{1/r}$ because $r$ is even. Apply Hölder on the **original** probability of the entire circle to the $r$ factors $a^{h-1}u^h$. Cyclic symmetry and $r(h-1)=h\theta$ give
$$
 J\le \int m\,a^{r(h-1)}u^{rh}\,d\pi^{\otimes2}
   \le \int (m\cdot u)\,b_0^{h\theta}\,d\pi^{\otimes2}
   \le M^{1/\alpha} C^\theta .
$$
The middle inequality discards a factor $u^{r-1}$. Therefore $J^{1-\theta/r}\le M^{1/\alpha}$, with the zero case immediate. At $r=4,\alpha=3/2$ this says $J^{11}\le M^8$.

**Interpolating the kernel.** For $0\le\Re z\le1$ use the kernel $b_0^{h(1+z)/2}$, with value zero where $b_0=0$, and denote its operator by $L_z$. On the left boundary its Hilbert–Schmidt norm is $C^{1/2}\le J^{1/(2r)}$. On the right its Schatten $r$-norm is at most $J^{1/r}$ by taking absolute values in the cycle for $\operatorname{Tr}(L_z^*L_z)^{r/2}$. At $\xi=1-2\theta/r$ the kernel is $b_0$ and $(1-\xi)/2+\xi/r=1/q$. Thus
$$
      \|B_0\|_{S^q}\le J^{1/(rh)}\le M^{1/(r\alpha)} .             \tag{3}
$$
For detail, take any finite list of nonzero eigenvalues $\mu_j$ of $B_0$ with real orthonormal eigenfunctions $v_j$. Put $d_j=|\mu_j|^q/\sum|\mu_j|^q$ on this list. Apply the three-lines principle to
$$
 \sum_j \operatorname{sgn}(\mu_j)
      d_j^{\,1-(1-z)/2-z/r}\langle v_j,L_z v_j\rangle .
$$
The finite dual test has norm one in the appropriate conjugate Schatten class on each boundary. The function is analytic inside the strip, continuous and bounded to its boundary by boundedness of $b_0$ and positivity of the real exponent. At $\xi$ its value is $(\sum|\mu_j|^q)^{1/q}$. The interpolated exponent of $J$ is $(1-\xi)/(2r)+\xi/r=1/(rh)$. Take increasing lists. This uses no spectral positivity of the truncated operator.

With $u=1$, $B_0=A$ and $\|A\|_{S^q}^q=\sum_i p_i^\beta$. Taking logs in (3) gives (2). For the quarter-period example, $T=\sum_i p_i^{6/7}$ satisfies $T^{14}\le J^{11}\le M^8$.

## 3. The reverse moment bound

For the **true marginal** reference there is an upper estimate independent of the number of cut variables.
$$
 \boxed{\displaystyle M_{2-1/r}\le \frac{z(s/r)}{Z^{1/r}},\qquad
 D_\alpha\le \frac{rY(s/r)-Y(s)}{r-1}
             \quad(1<\alpha\le 2-1/r).}                            \tag{4}
$$
Let $d(x)=a(x,x)$ and $e(x)=A^{r-1}(x,x)$. The thermal diagonal $A^r(x,x)=1$ holds almost everywhere. Hölder in the eigenfunction expansion gives $e(x)\le d(x)^{1/(r-1)}$. Positive semidefiniteness of the two kernels gives
$$
 m(x,y)^{(r-1)/r}\le\sqrt{d(x)d(y)}.
$$
Average under $W$ and use the arithmetic mean and the actual marginals. This gives $\int d\,d\pi=\operatorname{Tr}A$ as the upper bound. The second inequality follows by Hölder between orders one and $2-1/r$. A diagonal transfer has $m(i,i)=1/p_i$ with probability $p_i$ under $W$, giving equality at the endpoint. This upper estimate explains the choice of an order strictly below two.

## 4. Enlarge three sides at one clock

Let $a_0$ be a positive integer divisible by four with $s/k\le a_0<s$ and let $L=3a_0/2\ge s$. From here on use the Wilson symmetries and keep the coupling fixed. Write $R=s/a_0$. On the spatial triple with $j$ sides of length $L$ and $3-j$ sides of length $s$, use $Y_j,U_j$ for the log trace and trace excess in Perron units. Put
$$
 J_j=R Y_j(a_0)-Y_j(s),\qquad
 G_R(v)=R\log(1+v)-\log(1+v^R).
$$
Then
$$
 J_0\le \frac{\log M_\alpha}{\alpha},\qquad
 J_{j+1}\le\frac32 Y_j(a_0)-Y_j(L)\le\frac32 Y_j(a_0).             \tag{5}
$$
Indeed $Y_0(t)/t$ is nonincreasing, so rounding $s/k$ up only decreases the starting cost. For a change $s\to L$ in one spatial axis, write the unnormalized integrals as $\mathcal Z$. Suppress the two common spectators. Monotonicity of the pressure gives $R\log\mathcal Z(a_0,L)\le(3/2)\log\mathcal Z(a_0,s)$, and $\mathcal Z(s,L)=\mathcal Z(L,s)$. Subtract these equal logarithms. The Perron normalizations cancel in both differences.

For $1<\kappa\le R$ and $0<v<1$ the implication
$$
                   J_j<G_\kappa(v)\quad\Longrightarrow\quad
                              U_j(a_0)<v                            \tag{6}
$$
retains the contribution from merging all excited states. In fact set $V=U_j(a_0)$ and $X=U_j(s)$. Then $X\le\min(V,V^R)$. For $V\le1$ we have $J_j\ge G_R(V)$, and for $V\ge1$ we have $J_j\ge(R-1)\log2=G_R(1)$. The function $G_R$ is nondecreasing on $[0,1]$ by differentiation and increases with $R$. This excludes the entire large-$V$ branch.

For (1) take $s=28d,a_0=24d,L=36d$ and $\kappa=R=7/6$. One may use the following four upper bounds on $U_j(a_0)$.
$$
 (v_0,v_1,v_2,v_3)=(.00320,.00658,.01482,.03880).
$$
The [rational check](scripts/check_wilson_pair_renyi.py) proves
$$
 \tfrac23\log(1.00375)<G_\kappa(v_0),\qquad
 \tfrac32\log(1+v_j)<G_\kappa(v_{j+1})\quad(0\le j<3).               \tag{7}
$$
Each margin exceeds $4.39\cdot10^{-6}$. Equations (5) and (6) now give the last bound on the $L$ cube. The [aspect $3/2$ row](WILSON_FRACTIONAL_SHIFTS.md#2-the-trace-statement) gives $\gamma(c)\ge .10904903/L$ on $c_i\ge L$ and $U_t(c)\le e^{-.05801602t/L}$ for $t\ge L,\ L\le c_i\le3t/2$. This proves (1).

## 5. Other numerical choices and rounding

At $s=28d$ the same calculation gives the following alternatives. Each rate uses the corresponding [propagation row](WILSON_FRACTIONAL_SHIFTS.md#2-the-trace-statement). The last column only uses the smaller rates from its independent integer calculation.

| $M_{3/2}-1$ at most | $U_3(a_0)$ below | Lower bound on $s\gamma(c)$ | Integer calculation |
|---:|---:|---:|---:|
| .00375 | .03880 | .08481591 | $7/2304$ |
| .00372 | .03800 | .40180609 | $7/576$ |
| .00356 | .035214 | .79973448 | $7/288$ |
| .00323 | .03000 | 1.29244183 | $7/144$ |
| .00250 | .02000 | 2.11996289 | $7/144$ |

For every $4\mid s$ with $s\ge20412$ use $a_0=4\lceil 3s/14\rceil$. Then $s/a_0\ge729/625$ and $L\le9s/7+6$. The allowance $.00375$ still works with $\kappa=729/625$ and $(.0032036735,.0065741787,.0148132124,.03880)$ in (7). Use $\gamma(c)\ge .10904903/L$ for $c_i\ge L$. This avoids assuming that the available physical periods are multiples of seven.

For any fixed even $r\ge4$ and $1<\alpha<2$, $1<k<3/2$. Higher orders can use the order-$3/2$ result by monotonicity of Rényi divergence. For sufficiently large multiples $s$ of $r$ choose $a_0=4\lceil s/(4k)\rceil$ and $\kappa=(1+k)/2$. Starting with $v_3=.03880$, choose successively smaller positive $v_j$ satisfying the second part of (7). Since $G_\kappa(v_0)>0$, this gives an absolute positive allowance for $M_\alpha-1$ independent of the lattice spacing. At exact integer clocks one may use $\kappa=k$. Examples from the [full table](data/wilson_pair_renyi.json) follow.

| Lag | $\alpha$ | $k$ | Required divisor of $s$ | $M_\alpha-1$ at most |
|---|---:|---:|---:|---:|
| $s/4$ | 1.01 | $203/202$ | 812 | .000000042 |
| $s/4$ | 1.1 | $23/22$ | 92 | .000070 |
| $s/4$ | $5/4$ | $11/10$ | 44 | .00079 |
| $s/4$ | $4/3$ | $9/8$ | 36 | .00156 |
| $s/4$ | $7/4$ | $17/14$ | 68 | .00832 |
| $s/6$ | $3/2$ | $11/9$ | 132 | .00780 |
| $s/8$ | $3/2$ | $5/4$ | 40 | .01041 |
| $s/12$ | $3/2$ | $23/18$ | 276 | .01343 |
| $s/24$ | $3/2$ | $47/36$ | 1128 | .01686 |
| $s/60$ | $3/2$ | $119/90$ | 7140 | .01911 |

## 6. What the pressure bounds prove for the actual pair

On the ordinary Wilson cube let $F(n)=\log Z_{\rm cube}(n)-n^4 f$, with bulk log per site $f$. Under the [early trace and pressure estimates](WILSON_FRACTIONAL_INTERVALS.md#4-an-actual-two-cube-estimate-in-these-intervals), $F(n)\le(56/15)e^{-gn}$ in their range. On the spatial $s=4n$ cube, pressure monotonicity gives $Y(n)\le64F(n)$ by [the clock comparison](WILSON_QUARTER_PAIR_RECORDS.md#6-an-upper-bound-in-the-fixed-coupling-intervals). Consequently (4) gives
$$
       \log M_{3/2}\le\tfrac23 Y(n)
               \le \tfrac23(3584/15)e^{-gn}.                        \tag{8}
$$
For $gn\ge11$ this implies $M_{3/2}<1.00267$. Under the stated graph and propagation inputs one can take $g=.59162$ for $0<b\le1.020$ or $g=.00966$ for $0<b\le1.02328535$. The resulting order-$3/2$ test passes at every multiple of 28 from 84 or 4564, respectively. These are fixed-coupling consequences. They do not extend the coefficient intervals.

There is also a comparison **without graph estimates**, conditional on the finite transfer and fractional shift arguments. Use $d_2(n)=16\log Z_{\rm cube}(n)-\log Z_{\rm cube}(2n)$.

* At $60\mid n$, $d_2(n)\le .19337$ gives the early rate $g=.08413863/(1.7n)$ from side $1.7n$ by [the two-cube comparison](WILSON_FRACTIONAL_SHIFTS.md#6-from-two-cubes-to-the-trace-input). Take $s=896n$ and apply (8) at the smaller clock $s/4=224n$. Then $g s/4>11$, so the pair passes (1).
* If (1) passes at $s=28d$, use the early rate from §4 and the [pressure telescoping bound](WILSON_FRACTIONAL_INTERVALS.md#4-an-actual-two-cube-estimate-in-these-intervals) at $n=100L=3600d$. This is a multiple of 60 and $d_2(n)\le56e^{-5.801602}<.19337$.

Thus the existence of successful boxes of bounded physical size on infinitely many meshes is equivalent between these two tests. No earlier trace ceiling needs to be added on the pair side. The measurement only uses probabilities in a single ordinary cube. The proof of its sufficiency uses the transfer on auxiliary shapes with the same bare coefficient.

## 7. Physical scope and verification

Use the [common-limit, sampling, projection and selection assumptions](WILSON_FRACTIONAL_SHIFTS.md#7-a-direct-implication-for-the-low-mass-problem) on all subsequences involved and require the same selected theory. If on infinitely many refining meshes with $D$ ticks per unit there is a multiple $s$ of 28 with $s\le R_*D$ passing (1), the selected mass is at least $.08481591/R_*$. Indeed $L\le (9/7)R_*D$ and the early rate controls the outer strip in the reflected-walk difference. For each fixed walk and delay $j$ the bound there is
$$
      e^{-(.08481591/R_*)j}
          +4e^{-.05801602(P-2C_*-j-2)/((9/7)R_*)}
$$
at large reference period $P$, where $C_*D$ bounds the strip width. Take the mesh limit first and then let $P$ increase. These hypotheses and the smallness of the Wilson pair moment on a successful refining family remain essential to this route.

The [Lean source](UnifiedTheory/Audit/WilsonPairRenyi.lean) with the [axiom list](scripts/CheckWilsonPairRenyi.lean) checks finite inequalities used in the proof. These include the four-factor comparison, weighted cubic Hölder, the fourth cycle lower bound, $J^{11}\le M^8$ from its scalar inputs, the strip implication with analytic and boundary hypotheses, the exponents, binary inversion and the quarter-period spatial steps from the four scalar comparisons. It also checks parts of the [regeneration estimate](WILSON_PAIR_REGENERATION.md). It does not formalize the full operator interpolation, Wilson transfer identities or continuum passage.

The [replay](scripts/check_wilson_pair_renyi.py) checks 21 rows. The threshold computation uses exact rational bounds, rounding the power $v^\kappa$ up by integer comparisons and enclosing $\log(1+x)$ by the alternating sums of lengths 14 and 15. It checks the link to the earlier propagation records and the reverse exponential bounds. Independent 224-bit Arb controls use normalized matrices with nonuniform marginals. They cover 216 combinations of transfer, separation and order, including 432 additional comparisons after removing part of the pair probability. A separate rational model tests the [finite-label construction](WILSON_PAIR_REGENERATION.md#3-finite-labels-with-a-linear-total-bit-budget) with a shared random predictor and four cutoffs. The replay also checks the constants for the [logarithmic improvement](WILSON_PAIR_REGENERATION.md#6-a-finite-version-of-the-logarithmic-gain). All results are in the [saved record](data/wilson_pair_renyi.json). No continuum or weak-coupling probability is inferred from the finite models.

~~~sh
python3 -B -W error scripts/check_wilson_pair_renyi.py | diff -u data/wilson_pair_renyi.json -
python3 -B -W error scripts/check_wilson_pair_renyi.py --lean
~~~
