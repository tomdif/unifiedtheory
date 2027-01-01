# A stronger Wilson trace test using the same spectrum at two times

31 December 2026 (New York) · Proof for review · [Progress](WILSON_MASS_GAP_PROGRESS.md) · [Sector identities](WILSON_SHIFTED_SECTORS.md) · [Later doublings](WILSON_FRACTIONAL_SHIFTS.md) · [Repeated rings](WILSON_REPEATED_STEPS.md) · [Slice mixtures](WILSON_SLICE_MIXTURES.md) · [Checks](scripts/check_wilson_joint_shift_moments.py) · [Record](data/wilson_joint_shift_moments.json) · [Lean](UnifiedTheory/Audit/WilsonJointShiftMoments.lean)

## 1. Four finite implications

Use the ordinary isotropic periodic four-dimensional $SU(2)$ Wilson model at one coefficient $b>0$, including all electric sectors. For the spatial triple $c$, let $Q_c$ be the gauge-projected transfer divided by its Perron root $\ell_c$, $U_t(c)=\operatorname{Tr} Q_c^t-1$ and $\gamma(c)$ the energy gap above the Perron state in tick units. A missing second positive eigenvalue gives infinite gap. Take **even $N\ge8192$**, $s=2N$, $c_0=(s,s,s)$ and $c_3=(2s,2s,2s)$.

Each row gives an implication from $U_N(c_0)\le u$. The last column means $\gamma(c)\ge g/N$ for **every** $c_i\ge4N$.

| $u$ | Upper bound on $U_{8N/3}(c_3)$ | Upper bound at $\lfloor8N/3\rfloor$ | $g$ |
|---|---|---|---|
| $.10330$ | $.038740$ | $.0388$ | $.02726$ |
| $.10320$ | $.038480$ | $.0385$ | $.08376$ |
| $.10000$ | $.031320$ | $.035214$ | $.25705$ |
| $.097382$ | $.026550$ | $.03000$ | $.41542$ |

At a noninteger time $U_t$ denotes only a spectral sum. The same rows give
$$
    U_t(c)\le e^{-gt/N}\qquad(t\ge2^{16}\cdot4N,\quad 4N\le c_i\le2t).
                                                                    \tag{1}
$$
In particular the earlier [input $.097382$](WILSON_SHIFTED_SECTORS.md#1-two-sufficient-bounds) now gives a rate more than fifteen times its earlier guaranteed value. The open issue is to show that the Wilson model satisfies a row at bounded physical size on refining meshes.

**Reason for the gain.** Time $N$ gives bounds on the total weights of momentum sectors. Concentrating each sector on as few eigenvalues as possible can overestimate the later trace. The *same eigenvalues* have to satisfy a signed inequality at time $4N/3$. We subtract a nonnegative multiple of this second constraint before concentrating any weights.

## 2. Sector weights at the first time

Let $c_q$ have $q$ doubled sides $2s$ and $3-q$ sides $s$. Use
$$
 V_q=U_N(c_q),\qquad X_q=U_{2N}(c_q),\qquad W_q=U_{8N/3}(c_q).
$$
For one specified subset of $h$ of the doubled axes let $b_h$ be the sum of the excited eigenvalues $y$ of $Q_{c_q}^N$ whose odd momentum labels on the doubled axes are precisely that subset. All such subsets have the same weight by symmetry. The sector has reflection multiplicity at least $d_h=2^h$, so $y\le b_h/d_h$ and $V_q=\sum_h\binom qh b_h$.

Shorten one doubled axis $i$ to obtain $c^-=c_{q-1}$. Put $C=\ell_{c^-}^{2N}/\ell_{c_q}^{N}$. Use the [period change and pressure comparison (4)–(5)](WILSON_SHIFTED_SECTORS.md#2-an-exact-difference-of-two-sector-weights),
$$
 \begin{aligned}
   1\le C,\qquad C^2&=(1+X_q)/(1+U_{4N}(c^-)),\\
   1+V_q&\le C(1+V_{q-1})^2,\\
   b_h-b_{h+1}&=\mathbf1_{h=0}(C-1)+C t_h,\quad 0\le h<q .
 \end{aligned}                                                      \tag{2}
$$
Here $t_h$ is the signed excited trace on $c^-$ at time $2N$ in one specified subset of $h$ of its doubled axes. The sign comes from translating by $N$ on the shortened side of length $2N$. If $m_h$ is the preceding actual sector mass at time $N$, then
$$
                 -m_h^2/(2d_h)\le t_h\le m_h^2/d_h .              \tag{3}
$$
Indeed the positive bound sums squares with multiplicity $d_h$. For the negative bound discard the positive terms. Every remaining momentum is odd on the shortened side. Since $N$ is even it differs from both self-inverse labels $0,N$, giving one more independent reflection and multiplicity $2d_h$.

Suppose $V_{q-1}\le v_-$ and the preceding vector is dominated coordinatewise by one convex combination of a finite list of vectors $m$. Initially use $v_-=u$ and the single vector $(u)$. Given a current $X_q\le x$, take $c\ge\sqrt{1+x}$ and $v\ge c(1+v_-)^2-1$. For each vector $m$ form a box of differences with coordinates
$$
       D_h\in\mathbf1_{h=0}(c-1)+
                      c[-m_h^2/(2d_h),m_h^2/d_h] .
$$
At each box vertex put $G_h=\sum_{j=h}^{q-1}D_j$ with $G_q=0$, and include in the next list the vector
$$
         m'_h=\left[G_h+2^{-q}
            \left(v-\sum_{j=0}^q\binom qj G_j\right)\right]_+ .      \tag{4}
$$

The use of $c$ even at the *lower* endpoint of the first interval needs justification. First scale the **entire** vector including the Perron contribution, replacing $b_h$ by
$$
        b_h^*=(c/C)(b_h+\mathbf1_{h=0})-\mathbf1_{h=0}.
$$
It dominates $b$, has total excited mass at most $v$, and its differences are exactly $\mathbf1_{h=0}(c-1)+c t_h$. By Jensen in (3), each difference lies between the corresponding weighted averages of the box endpoints. Choosing the same fractional position in each interval for that coordinate realizes the full difference vector in the convex hull of the boxes. Formula (4) before clipping is affine in the differences and increasing in the total. It recovers $b^*$ at its actual total and differences. Clipping the vertices only increases the interpolated vector. This proves the required common domination at the new corner.

## 3. The second time and its rounding error

For a nonempty subset $J$ of the doubled axes, let
$$
           P_J(r)=\sum_{\rm excited}\sigma_J y^r,
       \qquad \sigma_J=(-1)^{\#\{\text{odd labels in }J\}}.
$$
For integer $a=rN$ near $4N/3$, close time $a$ by the half shifts in $J$. In the plane with one shifted side the periods $(a,s),(0,2s)$ may be replaced by $(a,s),(2a,0)$, since the other half shifts close after two translations. Reading in the shifted direction gives time $s$ and spatial length $2a$. Dropping all closing translations only increases the trace, by positivity and unitarity. Interchanging $s$ and $2a$ gives the ordinary partition on $c^-$ at time $2a$. Dividing by the Perron factors gives
$$
           C^{-r}(1+P_J(r))\le 1+U_{2rN}(c^-).                      \tag{5}
$$
Only the upper inequality is needed.

Put $p=4/3$. Interpolate (5) at the two neighboring integer times, in the variable $r$. For $0<z\le1$ and $r\ge5/4$ the second derivative of $z^r$ is at most $32z$, since $x^2\le 32e^{x/4}$ for $x=-\log z\ge0$. On an interval of length $1/N$ the chord therefore exceeds the function by at most $4z/N^2$. The same bound holds for $z=0$. On the left of (5) only the negative terms can cost anything in passing from chord to value. Their bases are $y/C$, summing to at most $V_q$. On the right the bases are the squares of the previous eigenvalues at $N$, summing to at most $V_{q-1}$. Summability justifies adding the estimates. Thus if $W_{q-1}\le w_-$, in every nonempty shift
$$
      P_J(p)\le L=c^p\left(1+w_-+4(v+v_-)/8192^2\right)-1.          \tag{6}
$$
When $3\mid N$ the interpolation error can be omitted.

## 4. Joint use of the two times

Average $P_J(p)$ over the $q$ single-axis shifts to get $P_{\rm one}$. Also let $P_{\rm all}$ use all $q$ axes at once. For nonnegative $\lambda,\eta$ put
$$
      A_h=\lambda(1-2h/q)+\eta(-1)^h .
$$
Then $\lambda P_{\rm one}+\eta P_{\rm all}$ is exactly the sum of $A_h y^p$ over excited states. For $t=2$ or $8/3$ set
$$
       f_{t,A}(r)=[r^t-A r^p]_+ .
$$
This function is increasing and convex on $r\ge0$. For $A\le0$ this follows termwise. For $A>0$ it vanishes up to $r^{t-p}=A$. Beyond that point both derivatives have the required signs since $t>p>1$, with a nonnegative jump of the first derivative at the join.

For a sector of mass $b$ and multiplicity $d$ each eigenvalue lies in $[0,b/d]$. Convexity and $f(0)=0$ give $f(y)\le (dy/b) f(b/d)$ when $b>0$. Summing the inequality $y^t-A y^p\le f(y)$ gives at most $d f(b/d)$, including the zero sector by continuity. Now apply (6), monotonicity and Jensen to the **same combination** of vectors from (4). This yields
$$
 \boxed{\displaystyle U_{tN}(c_q)\le
   (\lambda+\eta)L+
      \max_{m'}\sum_{h=0}^q\binom qh d_h f_{t,A_h}(m'_h/d_h).}      \tag{7}
$$
The multipliers can be chosen separately for each output time. They must be fixed before taking the maximum over vertices. Zero multipliers recover the ordinary sector bound.

## 5. Certified propagation and thresholds

Start with $W_0\le u^{8/3}$. At each corner start $x=(1+v_-)^4-1$, valid by (2) and $X_q\le V_q$. Update $x$ by its minimum with (7) at $t=2$, recomputing (4) and (6) using the preceding corner each time. Any finite number of passes is valid. Use (7) at $t=8/3$ for the next $w$. Carry forward $v,w$ and the new vertex list. In the $.10330$ calculation the following are upward rounded bounds.

| Doubled sides | Vertices | $V_q$ | $X_q$ | $W_q$ |
|---|---|---|---|---|
| 1 | 2 | $.229512$ | $.020213$ | $.004289$ |
| 2 | 8 | $.543909$ | $.043070$ | $.009625$ |
| 3 | 64 | $1.540584$ | $.136006$ | $.038723$ |

The [certificate](scripts/check_wilson_joint_shift_moments.py) uses rational multipliers in millionths. For example, the last corner of this row uses $(.391181,0)$ for $X_3$ and $(.159999,.011821)$ for $W_3$. Its first stage uses integer units $10^{-26}$. Each box is expanded outward before the affine map. The clipped masses and arguments of $f$ round up. At those arguments the first power rounds up, and the subtracted power rounds down when $A_h>0$ and up otherwise. The [integer power routine](scripts/check_wilson_fractional_shifts.py) verifies both sides of each rounded root.

With $M$ from column two in §1 and $m$ from column three, the [integer clock comparison (9)](WILSON_SHIFTED_SECTORS.md#4-the-numerical-step-with-outward-rounding) uses $V_3\le2$ and checks $2^{3/(5N)}M^{1-3/(5N)}<m$ by the first 32 binomial terms at $N=8192$. Apply [the later comparison (1)](WILSON_FRACTIONAL_SHIFTS.md#2-the-trace-statement) at side $4N$ and time $\lfloor8N/3\rfloor$, of aspect in $[3/2,2]$. The four certified rates before division by $4N$ are $.10904903,.33505968,1.02823005,1.66171093$. This proves §1. The script replays those rows at both 160 and 256 bits and checks entry to the infinite tail separately by integer inequalities.

There are two alternative ways to supply the input. Each entry below is an upper limit under mesh refinement.

| $u$ | $N^3\int_0^b (M_1^{(2)}-M_4^{(2)})\,dg$ | Sign affinity deficit |
|---|---|---|
| $.10330$ | $.003071$ | $.04796$ |
| $.10320$ | $.003068$ | $.04792$ |
| $.10000$ | $.002977$ | $.04653$ |
| $.097382$ | $.002903$ | $.04540$ |

For the first column of tests use the [two varied directions](WILSON_REPEATED_STEPS.md#5-the-original-two-varying-directions) at $b\asymp\log N$. For each displayed allowance $a$ the integer calculation checks
$$
       32a<\log(1+u)-\tfrac14\log(1+u^4)
$$
by taking the alternating lower sum through degree ten for the first log and $u^4$ for the second. The [four-repeat argument](WILSON_REPEATED_STEPS.md#4-why-four-repeats-preserve-the-allowance) then applies. The [slice mixture experiment](WILSON_SLICE_MIXTURES.md) has the same thresholds. For each sign allowance $B$ we check $(1-B)^2(1+u)>1$ and apply the [sign argument with its sampling conditions](WILSON_SHIFTED_SECTORS.md#5-what-this-changes-for-the-sign-test).

Under the common-coefficient, sector, sampling and reconstruction assumptions there, impose one test at $N/D_{\rm mesh}\to P_*>0$ for every sufficiently large fixed reference period. Take the mesh limit first. Equation (1) controls the excited columns and the gap in §1 excludes positive energies below $g/P_*$ in the limiting Perron column. This gives **conditional selected mass at least $g/P_*$**. The estimates here supply neither the initial Wilson bound nor the construction of the continuum theory.

## 6. Verification

~~~sh
OPENBLAS_NUM_THREADS=1 VECLIB_MAXIMUM_THREADS=1 python3 -B -W error scripts/check_wilson_joint_shift_moments.py | diff -u data/wilson_joint_shift_moments.json -
OPENBLAS_NUM_THREADS=1 VECLIB_MAXIMUM_THREADS=1 python3 -B -W error scripts/check_wilson_joint_shift_moments.py --lean
~~~

An independent floating-point scalar model checks 165 integer period swaps, 63 signed sector bounds and 54 joint moment inequalities. These diagnostics use small geometries and do not enter the certificate. The Lean file verifies thirteen finite steps, including the per-eigenvalue inequality with $z=y^{1/3}$ and $n=2$ or $4$. The geometric gluing, interpolation, spectral and limiting arguments here require mathematical review. The numerical implication uses the separate arithmetic certificate.
