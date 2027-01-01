# How much posterior dependence a nontrivial continuum limit requires

31 December 2026 · Conditional theorem for review · [Patch experiment](WILSON_POSTERIOR_PATCHES.md) · [Earlier obstruction](WILSON_PROBE_SCALE.md) · [Separated smearings](WILSON_CONTINUUM_ADVANCE.md) · [Exact checks](scripts/check_wilson_patch_necessity.py) · [Record](data/wilson_patch_necessity.json)

## 1. The logarithmic deficit would force triviality

Let $D$ be ticks per physical unit, $P$ the retained physical reference period and $\ell=PD$ the side of the actual reference four-cube. Take the ordinary isotropic periodic Wilson transfer $Q_c$ on spatial sides $c$ in Perron units, with all sectors and all shapes at the **coefficient of this reference cube**. Write $U_c(t)=\operatorname{Tr} Q_c^t-1$, abbreviating $(r,r,r)$ by $r$. The patch experiment uses
$$
                  u=U_{2N}(N),\qquad N/D\longrightarrow R,
                     \qquad 0<R<\infty .
$$
Here $N$ is the clock in the patch experiment. Its spatial side in physical units tends to $2R$. Use the retained meshes at each fixed retained $P$, then $P\to\infty$. One can choose $N$ separately on each mesh. The posterior estimates require their stated integer divisibilities.

Assume the Wilson transfer rules, the ordered separated smearing limits, continuity, and the selection and physical continuation hypotheses of [the continuum implication](WILSON_CONTINUUM_ADVANCE.md). Suppose the physical Hilbert space contains more than the vacuum line. Write $m=\inf\sigma(H|_{\Omega^\perp})$, finite and nonnegative, **possibly zero**. Simplicity at zero is unnecessary. Then
$$
 \boxed{\displaystyle
 \liminf_{P\to\infty}\liminf_{D\to\infty} u
 \ \ge\ \max_{(a,B,j)}\min\{a,B e^{-mR}\}>0 .}                     \tag{1}
$$
The first row only needs ordinary axis interchanges. Additional rows use half-period translations and coordinate reflections. No input about the success or rates of any previous trace test is needed.

| $a$ | $B$ | $j$ |
|---:|---:|---:|
| $1/86$ | $1/86$ | 0 |
| .08698 | .08843 | 10 |
| .085 | .11172 | 6 |
| .08 | .13568 | 5 |
| .07 | .16687 | 4 |
| .06 | .19111 | 4 |
| .05 | .21209 | 3 |
| .04 | .23108 | 3 |
| .03 | .24869 | 3 |
| .02 | .26527 | 2 |
| .01 | .28107 | 2 |
| .005 | .28874 | 2 |
| .001 | .29475 | 1 |
| .0001 | .29610 | 1 |
| .00001 | .29620 | 0 |

An independent version of (1) uses a nonzero unselected reflected signal and no physical reconstruction, as shown in §3. Both versions exclude $u=o(1)$ even on arbitrarily late retained meshes at arbitrarily large retained periods. A single isolated reference period or a simultaneous diagonal without convergence control need not have these quantifiers.

If the same bare coefficient is used at all reference periods on the retained meshes, one auxiliary experiment at each such mesh already serves every larger reference. A simple sufficient matching estimate is also available for different coefficients $b,b'$ on the test geometry. For the Wilson half-trace convention,
$$
             |\log(1+u_b)-\log(1+u_{b'})|\le96N^4|b-b'|.
$$
Indeed there are $6t(2N)^3$ plaquettes at time length $t$, with readings bounded in modulus by one. This bounds the log partition difference by $6t(2N)^3|b-b'|$. Dividing by $t$ and sending $t$ to infinity bounds the log Perron difference. At $t=N$ add the two bounds for the normalized trace. Consequently $u_{b'}=o(1)$ transfers if $N^4|b-b'|\to0$ along the required witnesses for each fixed reference. No such matching estimate is assumed to hold for a separately tuned trajectory.

In particular, under the posterior assumptions of §6, a fixed fractional saving or **any diverging subtraction** from $\log(N/L)$ in the [patch integral](WILSON_POSTERIOR_PATCHES.md#1-a-necessary-obstruction-if-the-trace-stays-above-one) at each such fixed period contradicts nontriviality. This leaves room for a finite additive saving with physical constants. A small positive trace allowance can still be a legitimate target.

## 2. The common finite estimate

For each displayed row, the following implication is finite. Write $\lambda_{1,\ell}$ for the first excited eigenvalue of $Q_\ell$ or zero if absent. For $N\ge2$,
$$
 \boxed{\displaystyle
   \ell\ge 2^{j+1}N,\quad u\le a
    \quad\Longrightarrow\quad
     U_\ell(\ell)\le (u/B)^{\ell/N},\qquad
     \lambda_{1,\ell}^D\le (u/B)^{D/N}.}                           \tag{2}
$$
The second conclusion follows from $\lambda_{1,\ell}^{\ell}\le U_\ell(\ell)$. Sections 4 and 5 prove the first. A finite energy upper witness $\lambda_{1,\ell}^D\ge e^{-E}$ immediately forces $u\ge\min(a,B e^{-E N/D})$ at the specified aspect ratio.

To deduce (1), if the double lower limit is less than $\min(a,B e^{-mR})$, choose a strictly intermediate positive $v$. At arbitrarily large retained $P$ there are arbitrarily late retained $D$ with $u<v$. On those witnesses the aspect condition holds eventually. Pick $r$ strictly between $m$ and $\log(B/v)/R$. By (2), for large $P$ and sufficiently late witnesses there,
$$
                 U_\ell(\ell)\le e^{-rP},\qquad
                 \lambda_{1,\ell}^D\le e^{-r}.
$$
These are admissible witnesses for [the continuum implication, §2](WILSON_CONTINUUM_ADVANCE.md#2-a-weaker-spectral-hypothesis), since thermal excited probability is at most $U_\ell(\ell)$. Consequently $m\ge r$, a contradiction. Repeat for each row. In particular the conclusion needs no previously known positive mass. An arbitrarily small $u$ in these quantifiers would allow every finite $r$.

## 3. A finite bound from a reflected correlation

Alternatively, choose any centered reflected pairing on the actual reference cube with slab insertion $F$ of width $w$, integer lag $t>0$, and $2(2w+t)+d<\ell$ for a free separation $d>0$. Use the normalization and centering of [the four-occurrence formula](WILSON_CONTINUUM_ADVANCE.md#3-the-four-occurrences-are-independent-tests). With $Q=Q_\ell$, $z=\operatorname{Tr}Q^\ell$,
$$
 F_c=F-z^{-1}\operatorname{Tr}(Q^{\ell-w}F)Q^w,\quad
 B_t=F_c^*Q^t F_c,\quad
 c_t=z^{-1}\operatorname{Tr}(B_t Q^{\ell-2w-t}),\quad
 M_t=z^{-1}\operatorname{Tr}(B_t Q^d B_t Q^{\ell-4w-2t-d}).
$$
For the same rows with $\ell\ge2^{j+1}N$,
$$
 \boxed{\displaystyle
   u\ge \min\left\{a,\ B
             \left(\frac{c_t}{c_0+\sqrt{2M_t}}\right)^{N/t}\right\}.} \tag{3}
$$
Use zero on a zero denominator. Indeed the [thermal column comparison](WILSON_THERMAL_COLUMNS.md#3-removing-excited-states-without-a-norm-bound) bounds $c_t$ by $\lambda_{1,\ell}^t c_0+\sqrt{U_\ell(\ell)(1+U_\ell(\ell))M_t}$. If $u\le a$, put $p=u/B\le1$. From (2),
$$
                  c_t\le p^{t/N}c_0+\sqrt{2M_t}\,p^{\ell/(2N)} .   \tag{4}
$$
Now $2t<\ell$ gives (3), and $u>a$ is immediate. For the first row the coefficient $\sqrt{2}$ in (3) and (4) can be replaced by $1/9$ using the stronger bound in §4.

For fixed smooth products in disjoint positive time bands take $t=nD$ with $n\ge1$ fixed, $d=D$, and the lattice smearing with independent tuples in each occurrence. Only the ordered limits of those tests are needed. Write $c_A(0),c_A(n)$ for the limiting centered values, and assume both are positive. Then (1) holds with $e^{-mR}$ replaced by $(c_A(n)/c_A(0))^{R/n}$. Indeed in a contradiction proof take $v$ strictly below both $a$ and $B(c_A(n)/c_A(0))^{R/n}$. On the witnesses $u<v$, the second term of (4) tends to zero by boundedness of $M_t$ and $v/B<1$. The first is at most $(v/B)^{nD/N}c_0$, contradicting the limiting values. By separated continuity the same limit bound holds for strict point words by mollifying only after this argument. No uniformity in the mollifier radius, independent lattice control at coordinate ties or prior identification of the physical Hilbert space is needed.

## 4. An elementary bound from ordinary tori alone

Let $n\ge2$ and grow one spatial side from $2n$ to any $b'\in[2n,4n]$ in ticks. Keep the others fixed. Use $v_-,v$ for the old and new excited traces at $n$ and $x$ for the new one at $2n$. The [axis comparison](WILSON_PROBE_SCALE.md#2-a-finite-comparison-using-only-one-cut-at-each-end) gives
$$
               \frac{(1+v)^2}{1+x}\le (1+v_-)^4 .
$$
Indeed the denominators in the corresponding unnormalized ratios coincide after exchanging axes. The leading terms compare by $Z(n,b')^{1/b'}\le Z(n,2n)^{1/(2n)}$ with the other sides fixed. On the old geometry the denominator in Perron units is at least one and $b'/n\le4$. Since $x\le\min(v,v^2)$,
$$
         v\le(1+v_-)^4-1,\qquad
           \frac{(1+v)^2}{1+v^2}\le(1+v_-)^4 .                     \tag{5}
$$
For $h=U_{2n}(n)\le1/86$, grow the three sides in turn. Successive bounds for the traces at $n$ are $A_i h$ with
$$
                   (A_0,A_1,A_2,A_3)=(1,2.038,4.24,9.25).
$$
For adjacent constants $a',b''$ on this list, the checker verifies $(1+a'/86)^4-1<1$, $b''/86<1$ and
$$
       \frac{(1+b''/86)^2}{1+(b''/86)^2}>(1+a'/86)^4.
$$
This last comparison persists for $0<h\le1/86$ after replacing $1/86$ by $h$. Subtract one and divide by $h$. The left becomes $2b''/(1+(b''h)^2)$, decreasing, and the right increases. The first part of (5) puts $v<1$, where its second left side increases with $v$. This proves the three bounds. The case $h=0$ follows directly from (5).

For any $l\in[2n,4n]$ this yields $U_l(n)\le 9.25h$. Doubling the clock at $l=4n$ gives $U_{4n}(2n)\le(9.25h)^2\le86h^2$. Iterate on $n=2^i N$ to get $U_{2n}(n)\le (86u)^{2^i}/86$. Choose $i$ with $2n\le\ell<4n$ and raise the excited weights to $\ell/n$:
$$
 U_\ell(\ell)\le U_\ell(n)^{\ell/n}
           \le (9.25/86)^{\ell/n}(86u)^{\ell/N}
           \le (86u)^{\ell/N}/86 .
$$
This proves the first row. The improved error constant in §3 follows from $\sqrt{87}/86<1/9$.

## 5. Stronger bounds using seven translations

The key additional step is to **divide the excited weights by their input amplitude before estimating the shift moments**. The Perron contribution must be kept separate. This makes the decay rate increase without bound as the original excited trace goes to zero.

### One full doubling with a variable amplitude

Use the [half-period identities](WILSON_HALF_SHIFT_AMPLIFICATION.md#2-the-half-shifts-and-their-absolute-bounds) at $s=2n$. Let $c_q$ have $q$ sides $2s$ and $3-q$ sides $s$. Put $0<\theta\le1$ and assume $U_{2n}(n)\le\theta h$. Define
$$
 V_q=U_{c_q}(n)/\theta,\quad X_q=U_{c_q}(2n)/\theta^2,\quad
 P_J=(\operatorname{Tr}(Q_{c_q}^n R_J)-1)/\theta ,
$$
where $R_J$ translates by $s$ on each doubled axis of $J$. The empty shift gives $V_q$. For the moment write $V,X$ for the current corner and $V_-,X_-$ for the preceding one. With $C$ the Perron ratio on doubling a side,
$$
 1\le C,\qquad C^2=\frac{1+\theta^2 X}{1+U_{c_{q-1}}(4n)},\qquad
 1+\theta V\le C(1+\theta V_-)^2,\qquad
 \theta|P_J|\le C(1+\theta^2 X_-)-1\quad(J\ne\varnothing).
$$
The last inequality follows by choosing an axis in $J$ and reading the shifted torus along it. The new time is $2n$ on the preceding geometry with a unitary closing translation. Its signed excited trace is bounded in modulus by $\theta^2 X_-$. Pressure monotonicity gives $C\ge1$ as needed for the constant term.

Use the chord inequality $\sqrt{1+\theta^2 X}\le1+\theta(\sqrt{1+X}-1)$ by convexity in $\theta$. Expand the previous products, subtract one and divide by $\theta$, using $\theta\le1$ on all remaining nonnegative terms. Thus
$$
      1+V\le (1+V_-)^2\sqrt{1+X},\qquad
       |P_J|\le(1+X_-)\sqrt{1+X}-1\quad(J\ne\varnothing).           \tag{6}
$$
If $V_-\le v_-$, the first bound in (5), applied before rescaling, gives $V\le(1+v_-)^4-1$ by the same polynomial argument. Start with this $v$ and $x=v^2$. The rescaled weights can exceed one, so $X\le V$ cannot be used here.

Let $b_A$ denote the sum of the rescaled excited weights in the sector odd on precisely the doubled axes of $A$. The reflection multiplicities $2^{|A|}$ apply because $s$ is even. Hence $X\le\sum_A2^{-|A|}b_A^2$ and $P_J=\sum_A(-1)^{|A\cap J|}b_A$. For $V\le v$ and $|P_J|\le p$ on nonempty $J$, $0\le p\le v$, one obtains
$$
 X\le B_q(v,p):=p^2+2^{1-q}p(v-p)+(3/8)^q(v-p)^2 .               \tag{7}
$$
Indeed in the inverted quadratic each coefficient is $4^{-q}\prod_i(1+(-1)^{\mathbf1_{i\in J\triangle K}}/2)>0$ for the ordered pair $P_J P_K$. Its maximum is bounded by setting $P_\varnothing=v$ and all other signs to $p$. This gives $b_A=p\mathbf1_{A=\varnothing}+(v-p)/2^q$ and (7). In particular the polynomial is increasing separately in the two bounds by its original positive coefficients.

Starting at $v_0=h,\ x_0=h^2$, process the three corners. With $v_-,x_-$ the preceding bounds, initialize as above, then repeat
$$
       c=\sqrt{1+x},\quad v\gets\min(v,c(1+v_-)^2-1),\quad
       p=\min(v,c(1+x_-)-1),\quad x\gets\min(x,B_q(v,p)).
$$
Each update is valid by (6) and (7). Stop after at most 110 updates, carrying forward $v,x$ and recording $x_q=x$. Thus $U_{4n}(2n)\le\theta^2 x_3$. Every operation in the checker rounds up in units of $10^{-26}$. The square root is checked on both sides by integer squares. No fixed point is assumed.

### Intermediate spatial sides and the infinite tail

For $s\le l\le2s$, [interpolation on each remaining spatial side](WILSON_FRACTIONAL_SHIFTS.md#4-propagation-on-integer-periods) gives
$$
               U_l(s)\le\max_{0\le q\le3}
                   \{(1+\theta^2 x_q)^{2^{3-q}}-1\}.                \tag{8}
$$
To see the one-side step let $Y_s(l)$ denote the log trace in Perron units with time $s$, one variable spatial side $l$ and two fixed spectators. Write $F(t,l)$ for log partition per site including these spectators. Replacing $F(\infty,l)$ by the smaller $F(\infty,2s)$ increases $Y_s(l)$ and makes it convex in $l$ by the transfer in that direction. At $2s$ the value is unchanged. At $s$ it is at most $Y_s(s)+Y_s(2s)/2$ since $F(\infty,s)\le F(2s,s)=F(s,2s)$. Interpolation now bounds $Y_s(l)$ by $\max(2Y_s(s),Y_s(2s))$. Apply in all three directions.

Set $h_*=10^{-5}$, $K=3.376$. At input $h_*$ the certificate gives
$$
             x_3\le K h_*^2,\qquad
     (1+x_q)^{2^{3-q}}-1\le9h_*^2\quad(0\le q\le3).
$$
By (8) and the binomial expansion the second inequality gains a factor $\theta^2$ on the rescaled input. In particular, for $w=U_{2n}(n)\le h_*$,
$$
                U_{4n}(2n)\le K w^2,\qquad
                U_l(2n)\le9 w^2\quad(2n\le l\le4n).                \tag{9}
$$
Here $\theta=w/h_*$. The zero case follows by arbitrarily small $\theta$. Since $K h_*<1$, (9) iterates indefinitely.

For a table row after the first, start at $h_0=a$ and take $h_{i+1}=x_3$ at input $h_i$. The checker proves
$$
                  h_j\le h_*,\qquad K h_j\le(a/B)^{2^j}.
$$
For $u>0$, taking $\theta=(u/a)^{2^i}$ at doubling $i$ gives $U_{2n}(n)\le h_i(u/a)^{2^i}$ at $n=2^iN$ through $i=j$. For $u=0$ the first row already gives zero. From there (9) implies $K U_{2n}(n)\le (u/B)^{2^i}$ for all $i\ge j$. Choose $2n\le\ell<4n$ and apply (9) again. Since $9<K^2$,
$$
 U_\ell(\ell)\le U_\ell(2n)^{\ell/(2n)}
       \le \left[(9/K^2)(u/B)^{2^{i+1}}\right]^{\ell/(2n)}
       \le(u/B)^{\ell/N}.
$$
This proves (2) for the additional rows. At a given mesh the inequalities are nonasymptotic and involve no independent estimate of a transfer rate.

## 6. An explicit finite lower bound for the patch integral

Use the [ordinary posterior](WILSON_POSTERIOR_PATCHES.md) with $4\mid N$, $8\le L\le N/4$, $\tau=L/N$, $\Phi=\Psi(X_L)$, starting strength $s_0\in[0,b]$, and the common posterior walls in that experiment. Put
$$
  \Delta=\log z_{2N}(N/2)-\log z_{2N}(N),\qquad C=\max(1,20\Delta),
  \qquad I=\int_{s_0}^{b} T_\tau(k_s)\,ds ,
$$
where $z_{2N}=1+U_{2N}$. For any finite lower bound $T\le u$ with $T\ge0$, for instance the maximum of (3) over eligible rows, one has
$$
 \boxed{\displaystyle
  I\ \ge\ \log(N/L)+
      \log\!\left(\frac{T/(1+T)-V_\Phi(s_0)}{C}\right)}              \tag{10}
$$
when the last numerator is positive. This holds for every allowed partition and also for the projection of the patch means on $(O_s,X_L)$.

Here are the constants. By convexity of the log trace, for a one-step pair the relative entropy and the defect integral $\int(1-J)dR$ in [the endpoint comparison](WILSON_POSTERIOR_RESPONSE.md#4-recovering-the-bounded-feature-under-the-ordinary-law) are each at most $2\Delta/N$. For the posterior loss $0\le W\le4$ of the predictor from that comparison, $\int W d\widehat R=\int(1-J)dR$. Use the entropy inequality at strength $1/2$ and $e^{W/2}\le1+(e^2-1)W/4$. Thus the optimal error for predicting $\Psi(X_0)$ from $O_b$ is at most $(3+e^2)\Delta/N$. For lag $L$ the [lag estimate](WILSON_POSTERIOR_PATCHES.md#3-lag-error-and-the-logarithm) gives $\mathbb E\|\Psi(X_L)-\Psi(X_0)\|^2\le4e\tau\Delta$. The triangle inequality in $L^2$ bounds the optimal error for $\Phi$ by
$$
 D(b)\le \tau\Delta\left(2\sqrt e+\sqrt{(3+e^2)/L}\right)^2
       \le20\tau\Delta .
$$
For the last comparison $e<11/4$ and $L\ge8$ suffice. The patch differential inequality gives $D(s_0)\le\max(D(b),\tau)e^I\le C\tau e^I$, while stationarity gives $D(s_0)\ge u/(1+u)-V_\Phi(s_0)$. These prove (10).

At $s_0=0$ the variance term vanishes exactly. At $s_0=\frac12N^{-.734}$ it vanishes in the limit under all the [window assumptions](WILSON_POSTERIOR_WINDOW.md#1-a-power-bound-on-the-response), including temporal plaquettes and the required divisibility. For the endpoint part alone a bounded $\Delta$ at each fixed reference suffices. In particular the rough $z_{2N}(N/4)=O(1)$ hypothesis suffices. The bound on $\Delta$ may depend on $P$. By (1) one can take any fixed $T$ strictly below its right side for all sufficiently large retained $P$, then all sufficiently late retained meshes there. Hence
$$
                         I\ge\log(N/L)-O_P(1).
$$
A diverging subtraction at each such fixed reference, even only along arbitrarily late meshes there, is impossible under the nontriviality hypothesis. If reference-dependent endpoint constants grow on a simultaneous diagonal, compare to the explicit $C$ in (10) instead. Neither this conclusion nor (1) supplies an upper bound on the Wilson patch integral or proves a positive mass.

## 7. Verification

~~~sh
python3 -B -W error scripts/check_wilson_patch_necessity.py | diff -u data/wilson_patch_necessity.json -
~~~

The certificate checks the three ordinary axis multipliers, 552 sign vertices, the small-input bounds and every finite doubling in the table. The transfer identities, posterior argument and continuum implications are mathematical proofs for review. Existence and nontriviality of the specified continuum theory remain external assumptions.
