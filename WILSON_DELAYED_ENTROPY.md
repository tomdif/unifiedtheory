# A finite Wilson gap criterion using three spatial entropies

[Integer comparison](WILSON_FINITE_ENTROPY.md) · [Binary and earlier-clock inequalities](WILSON_ENTROPY_SEED.md) · [Interval verifier](scripts/wilson_delayed_entropy.py) · [Record](data/wilson_delayed_entropy.json)

## 1. Conditional bounds

Use the ordinary periodic isotropic four-dimensional $SU(2)$ Wilson measure at **one** coefficient $b\ge0$ throughout each comparison. All lengths are in integer lattice ticks. Include all electric sectors. Let $Z$ be the raw partition integral, $p$ its log per site, $Z(n)=Z(n,n,n,n)$, and $f_\infty$ the bulk log per site. Put
$$
 \mathcal P_n=\frac{Z(2n)}{Z(n,2n,2n,2n)^2},\qquad
 d_k(n)=k^4\log Z(n)-\log Z(kn),\qquad
 F(n)=\log Z(n)-n^4 f_\infty .
$$
Write $K_L$ for the spatial-cube transfer of side $L$ divided by its top eigenvalue, $z_L(T)=\operatorname{Tr}K_L^T$ and $\gamma(L)=-\log\lambda_2(K_L)$, allowing infinite gap if there is no second positive eigenvalue.

Each row has **three alternative sufficient inputs**. The first size threshold applies to purity. The second applies to both cube tests.

| $n\ge n_*$ | $\mathcal P_n$ at least | $n\ge n_{\rm cube}$ | $d_2(n)$ at most | $F(n)$ at most | $c$ |
|---:|---:|---:|---:|---:|---:|
| 3,500 | 0.938 | 4,000 | 0.06425 | 0.0045535 | 0.019 |
| 3,500 | 0.93765 | 4,000 | 0.06464 | 0.0045779 | 0.0048 |
| 35,000 | 0.937 | 40,000 | 0.065427 | 0.0046291 | 0.0066 |
| 35,000 | 0.93694 | 40,000 | 0.065493 | 0.0046332 | 0.0021 |
| 350,000 | 0.93685 | 400,000 | 0.06560 | 0.0046402 | 0.0013 |

Either the purity or the $d_2$ input gives
$$
 \boxed{\displaystyle
 \gamma(L)\ge c/n,\qquad z_L(T)-1\le e^{-cT/n}
                    \quad(L\ge 2n,\ T\ge L/2).}                   \tag{1}
$$
For the $F$ input put $k=64$, $r=7/4$. The gap is at least $2c/(kn)$ for $L\ge kn$. The trace estimate with that rate holds for $L\ge 2kn/r$ and $T\ge L/2$. No divisibility condition on $n$ is used.

The key to the improvement is to consider the first spatial step that could fail. Such a failure would require a small **total** pressure drop across the three spatial changes. We use that restriction to bound the entropy in **each** of the three directions from below. A clock on a previously controlled cube supplies the other side of the estimate. This uses only finite boxes.

The last row permits slightly weaker inputs than [the asymptotic criterion](WILSON_ENTROPY_SEED.md#1-results), at a smaller guaranteed rate. The inputs themselves remain unproved at bounded physical sizes along a continuum sequence. Applying the result to physical fields requires the same matching and reconstruction hypotheses as [the earlier criterion](WILSON_FINITE_ENTROPY.md#7-covering-a-matched-coupling-interval).

## 2. Transfer comparisons

Use [integer-period positivity and permutation symmetry](WILSON_FINITE_ENTROPY.md#2-facts-at-integer-periods). For a fixed spatial triple write $\pi$ for the thermal probabilities at time $l$ and $H_\pi$ for their Shannon entropy. If time increases to $vl$ with $v>1$, and the starting four-volume is $W$, then
$$
 \frac{(v-1)H_{\pi^{[v]}}}{vW}
 \le p(l)-p(vl)=\frac{-\log\sum_i\pi_i^v}{vW}
 \le \frac{(1-1/v)H_\pi}{W}.                                     \tag{2}
$$
Here $\pi^{[v]}$ denotes normalized $v$-th powers. The two inequalities are Jensen at the later and earlier times respectively. For the lower bound use $\log\sum_i(\pi_i^{[v]})^{1/v}\ge(1-1/v)H_{\pi^{[v]}}$. In particular $p$ is nonincreasing in each length. The transfer is a positive operator by the single-link positive crossing kernel, commuting gauge average and equal half spatial weights. Axis exchanges use the raw partition function, including its scalar normalization.

Define
$$
 Y(x)=\log(1+e^{-x}),\qquad f(x)=1/(1+e^x),\qquad H(x)=Y(x)+xf(x),
 \qquad G_B(x)=B Y(x/B)-Y(x).
$$
Use $G=G_r$ and $A(x)=-G'(x)=f(x/r)-f(x)$. For a spatial cube of side $l$ write $q(l)=p(l,l,l,l)$,
$$
 R_B(l)=l^4[p(l/B,l,l,l)-q(l)].
$$
This is the negative log $B$-moment of the probabilities at $l/B$. The same identity uses the volume at time $l$ in place of $l^4$ for other spatial triples.

We use the [binary comparison and its tangent proof](WILSON_ENTROPY_SEED.md#2-limits-clocks-and-a-binary-comparison). If the cost at order $B$ is at most $G_B(x)$ for $x>0$, the entropy at the later time is at most $H(x)$, the sum of excited weights in Perron units at the earlier time is at most $e^{-x/B}$, and the moment cost ending at the same later time at order $1<k\le B$ is at most $G_k(x)$. In the reverse direction, if the cost is **greater** than $G_B(x)$, then $H_\pi\ge H(x/B)$ at the earlier time and for $0<w<1$
$$
                \log\sum_i\pi_i^w\ge Y(wx/B)-wY(x/B).              \tag{3}
$$
In the binary range apply the comparison at the actual parameter, which is smaller than $x$. The right side decreases with $x$. Above that range Jensen gives $H_\pi\ge\log 2$ and $\log\sum_i\pi_i^w\ge(1-w)\log 2$. These facts apply to countable positive weights, with zero eigenvalues omitted.

## 3. Integer steps and the comparison parameter

Index the following rows in the order of §1. Set $h=1.35$, $b_0=7.1$ and $\ell=x_c-\Delta$.

| $x_0$ | $x_c$ | $x_*$ | $p_0$ | $\Delta$ |
|---:|---:|---:|---:|---:|
| 6.817 | 6.799 | 6.828 | 1.62 | 0.038 |
| 6.805 | 6.769 | 6.828 | 1.62 | 0.006 |
| 6.783 | 6.748 | 6.807 | 1.59 | 0.009 |
| 6.781 | 6.743 | 6.807 | 1.59 | 0.002 |
| 6.7779 | 6.739 | 6.8055 | 1.565 | 0.001 |

Start at $L_0\ge2n_*$ with $R_B(L_0)\le G_B(x_0)$. For the purity test take $L_0=2n$, $B=2$. Indeed $R_2(2n)=-\log\mathcal P_n$ and the threshold exceeds $e^{-G_2(x_0)}$. The cube tests can start on a multiple of seven with $B=r$. After the initial side always use $B=r$. From a side $l$ advance to the next strictly larger multiple of seven, $s=vl$. Put
$$
 \epsilon=\frac7{2n_*},\qquad V=1+\epsilon,\qquad d=8\epsilon .
$$
Then $1<v\le V<r$ and the clocks $l/B,s/r$ are integers.

Let $L_1$ be the first multiple of seven at least $r(L_0+7)$. Let $L_2$ be the first multiple of seven at least $L_1[(b_0-\ell)/\Delta]^{1/h}$. In particular
$$
 L_1/L_0\le rV^2,\qquad L_2/L_0\le rV^3[(b_0-\ell)/\Delta]^{1/h}.
$$
Prove $R_B(l)\le G_B(x(l))$ along the steps, using
$$
 x(l)=
 \begin{cases}
 x_*-(x_*-x_0)(l/L_0)^{p_0} & l\le L_1,\\
 \ell+\Delta(l/L_1)^h & L_1\le l\le L_2,\\
 \ell+(b_0-\ell)l/L_2 & l\ge L_2 .
 \end{cases}                                                      \tag{4}
$$
At a join first prove the incoming bound, then decrease the parameter to the outgoing value. At $L_1$ this is allowed by $x_*-(x_*-x_0)(rV^2)^{p_0}>x_c$, and at $L_2$ by construction. Thus $x(l)\ge x_c$ throughout. The middle power accelerates growth after the initial decrease.

### The common step estimate

Write $x=x(l)$. For $j=0,1,2,3$ let $C_j$ be the triple with $j$ sides $s$ and $3-j$ sides $l$. Use [the intermediate-shape argument](WILSON_FINITE_ENTROPY.md#control-each-intermediate-shape). We give the details relevant to its use across many steps. The scalar bound
$$
 V^3 G_B(x)+(V^3-1)H(x-d)\le G_B(x-d)                              \tag{5}
$$
holds for all $x\ge x_c$, $B=2,r$. Indeed $-G'_B$ decreases above 6 and $x_c-d>6$. With $z=1-1/B$, the verifier checks
$$
 d[(1+e^{-x_c/B})^{-1}-e^{-zx_c}]
       >(V^3-1)[B+(1+x_c)e^{d-zx_c}].
$$
This suffices by $G_B(x)\le B e^{-x/B}$ and $H(x-d)\le(1+x)e^{d-x}$. The left bracket bounds $-G'_B(x)/e^{-x/B}$ from below.

Set $q_j=p(l,C_j)$ and $q_4=q(s)$. If the order $B$ cost on $C_j$ ending at time $l$ is at most $G_B(x-d)$, its final entropy is at most $H(x-d)$. Exchange equal short sides, or just increase time for $j=3$. Then (2) gives
$$
 q_j-q_{j+1}\le(1-1/v)H(x-d)/(v^j l^4).
$$
The hypothesis holds at $j=0$. Summing the drops through $q_i$ and using spatial monotonicity at $l/B$ bounds the next cost by $v^iG_B(x)+(v^i-1)H(x-d)$ for $i\le3$. This proves the induction through all four drops by (5), including
$$
           q(l)-q(s)\le(l^{-4}-s^{-4})H(x-d).                     \tag{6}
$$
In particular (6) is valid **before** establishing the next step. It can be summed from any earlier visited side $m$ through $s$ using $H(x_c-d)$ in every summand.

Put $t=s/r$ and let $D=s^4[p(t,C_0)-p(t,C_3)]\ge0$ be the total spatial pressure cost. On the old spatial cube $t=l/(r/v)$, with $1<r/v\le B$. The intermediate-order comparison and (6) give
$$
 R_r(s)+D\le v^4G_{r/v}(x)+(v^4-1)H(x-d)
    =v^3rY(vx/r)-v^4Y(x)+(v^4-1)H(x-d)=:J(v).                   \tag{7}
$$

### Derivative estimates

Use $1\le u'\le v$ only as a scalar argument in (7) and (4). We have
$$
 \frac{J'(u')}{(u')^2}\le
 P(x):=3rY(x/r)-Vx f(Vx/r)+4V[H(x-d)-Y(x)] .
$$
Here $z f(z/r)$ decreases for $z\ge x_c$. At $u'=1$ the two scalar functions $J(u')$ and $G(x(u'l))$ agree.

* In the first range of (4), the derivative of $G(x(u'l))$ divided by $(u')^2$ is at least $p_0 V^{p_0-3}(x_*-x)A(x)$ since $A$ decreases. The verifier bounds $P(x)$ by this expression on $[x_c,x_0]$.
* In the last range it suffices to check $P(x)+(x-\ell)A(x)<0$ on $[b_0,16]$. Beyond 16 use [the tail estimate (10)](WILSON_FINITE_ENTROPY.md#4-scalar-inequalities-on-the-entire-half-line) with $(v-1)(x-\ell)\le\epsilon(b_0-\ell)$. Explicitly, dividing the derivative of $J(u')-G(x(u'l))$ by $(u')^3 f(u'x/r)$ gives a negative term $-x$ and a last term at most $(x-\ell)e^{\ell(u'-1)/r}$. Convexity bounds the excess of that last term over $x-\ell$ by $(b_0-\ell)(e^{\ell\epsilon/r}-1)$. The check is
$$
 3r(1+e^{-16/r})+68 e^d[e^{-16}+e^{-16(1-V/r)}]
           +(b_0-\ell)(e^{\ell\epsilon/r}-1)<\ell .
$$
The majorants decrease since $16(1-V/r)>1$.

Thus these ranges follow directly from (7). For the middle range let $x'=x(s)$ before any decrease at the next join and put
$$
 X=x+(V^h-1)(x-\ell)\ge x',\qquad
 S=P(x)+h(x-\ell)A(x).
$$
The derivative of $J(u')-G(x(u'l))$ divided by $(u')^2$ is at most $S$ since $h<3$ and $A$ decreases. If the next bound fails then $R_r(s)>G(x')\ge G(X)$, so (7) forces $S>0$ and
$$
 0\le D < J(v)-G(x')\le(v-1)V^2 S,\qquad V^2 S<0.01 .             \tag{8}
$$
The last inequality is a scalar check on $[x_c,b_0]$. We now show that the same failure forces a larger $D$.

## 4. Bounding all three spatial entropies on the failing step

For any one of the three changes from $C_0$ to $C_3$, read the changing side as the clock. Its two other spatial lengths $b_1,b_2$ can be $l,l$ or $s,l$ or $s,s$. The new spatial triple in this orientation is $(t,b_1,b_2)$, and the clock increases from $l$ to $s=rt$. Let $\mathcal H$ denote the final entropy. By the **lower** inequality in (2), the contribution to $D$ is at least
$$
       \frac{s^4(v-1)}{st b_1 b_2}\mathcal H
                   \ge r(v-1)\mathcal H .                        \tag{9}
$$
Use a separate spectrum for each triple. On the triple under consideration write $Y_j$ for the log trace in Perron units at time $jt$, $E_j=e^{Y_j}-1$. The subscript here is a time multiplier, unrelated to the numbering of the spatial changes. For integer $jt$,
$$
 Y_j-(j/r)Y_r
   =jt^2 b_1 b_2[p(jt,t,b_1,b_2)-p(s,t,b_1,b_2)].               \tag{10}
$$

### An upper bound from a previous cube

Set $a=1/r$ and $\rho=0.00004$. First take $E_r<\rho$. Let $m$ be the largest previously visited multiple of seven with $m\le t$. Such a side exists since $l\ge L_1$ implies $t\ge L_0+7$, and $t<l$ since $v<r$. The side $m$ is strictly beyond the initial side, with $R_r(m)\le G(x_c)$, and $t/m\le V$. Put $a_0=m/(rt)\le a$. The first time $a_0t=m/r$ is integral.

In (10) at $j=a_0$, bound the first pressure above by $p(m/r,m,m,m)$ and the second below by $p(t,s,s,s)$. By (6) summed through the current step and the failure assumption, their difference is at most
$$
 \frac{G(x_c)}{m^4}+(m^{-4}-s^{-4})H(x_c-d)-\frac{G(X)}{s^4}.
$$
Since $a_0t^2 b_1 b_2\le s^4/r^3$ and $s/m\le rV$, this gives $E_a\le E_{a_0}\le C$, where
$$
 \log(1+C)=rV^4\!\left[G(x_c)+(1-\xi)H(x_c-d)-\xi G(X)\right]
                 +(a/r)\rho,\qquad \xi=(rV)^{-4}.                \tag{11}
$$
The step $Y_a\le Y_{a_0}$ uses ordinary spectral powers on the same triple, so it needs no notion of a fractional lattice rectangle.

### A lower bound from the new cube

Let $u=0.79$, $w=\lfloor ut\rfloor/t$ and $w_-=u-\epsilon/7$. Then $a<w_-\le w\le u<1$ since $t\ge L_0$. In (10) with $j=w$ bound the first pressure below by $p(wt,s,s,s)$, and the second above by $p(t,l,l,l)$. Split the resulting difference at $p(t,s,s,s)$. The first part contributes
$$
 \frac{b_1b_2}{rs^2}\log\sum_i\pi_i^w
    \ge \frac{Y(uX/r)-uY(X/r)}{rV^2},
$$
where $\pi$ is the thermal list of the new spatial cube at time $t$. Indeed $R_r(s)>G(X)$ permits (3), and decreasing $w$ increases the power sum. The subtracted part is $wt^2 b_1 b_2 D/s^4\le uD/r^2$. By (8) this proves $E_w\ge M$, where
$$
          \log(1+M)=\frac{Y(uX/r)-uY(X/r)}{rV^2}
                         -\frac{u\epsilon}{100r^2}.              \tag{12}
$$
This argument uses the **whole** cost in each of the three lower bounds. There is no assumption that the three costs or the three spectra coincide.

### The resulting entropy

Define
$$
 c_-=\frac{r}{u-a},\quad c_+=\frac{r}{w_--a},\qquad
 d_-=\frac{r-u}{u-a},\quad d_+=\frac{r-w_-}{w_--a}.
$$
The verifier checks $0<M<C$ and $c_-\log(C/M)>10$. We claim
$$
 \mathcal H\ge B(x):=
        \frac{M}{1+\rho}\left(\frac{M}{C}\right)^{d_+}
                     [1+c_-\log(C/M)].                            \tag{13}
$$
If $E_r\ge\rho$, the entropy is at least $H(-\log\rho)>B(x)$ by the scalar check. Indeed for $E_r\le1$ merge the excited probabilities, and for $E_r>1$ no atom exceeds $1/2$.

Otherwise use [the three-clock Jensen argument](WILSON_ENTROPY_SEED.md#convert-the-three-clocks-to-entropy). Write $e^{-\lambda_i}$ for the positive excited weights at time $rt$. Each $\lambda_i>10$ by $E_r<\rho$. Put $c'=r/(w-a)$, $d'=(r-w)/(w-a)$. Under weights $e^{-\lambda_i w/r}/E_w$, the mean of $z_i=e^{\lambda_i/c'}$ is $E_a/E_w\le C/E_w$. The function
$$
               \phi(z)=(1+c'\log z)z^{-d'}
$$
is positive, decreasing and convex on $c'\log z\ge10$ because $11d_->c_+$ and $11d_-(d_-+1)>(2d_++1)c_+$. Using $\log(1+E_r)\ge E_r/(1+E_r)$ gives
$$
 \mathcal H\ge\frac{1}{1+\rho}\sum_i(1+\lambda_i)e^{-\lambda_i}
   =\frac{E_w}{1+\rho}\mathbb E\phi(z_i)
   \ge\frac{M}{1+\rho}\phi(C/M).
$$
Here $C/M\ge C/E_w\ge\mathbb E z_i$ by (11)–(12). Bounding $c'$ below by $c_-$ and $d'$ above by $d_+$ proves (13) with the rounded time included.

On $[x_c,b_0]$ the interval check gives $3rB(x)>V^2 S$. Summing (9) now contradicts (8) since $v>1$. This proves the induction in all three ranges of (4).

## 5. Rate and all integer target sizes

Set $g_0=(b_0-\ell)/L_2$. Throughout the induction $x(l)\ge6.3+g_0 l$. Indeed up to $L_2$ it suffices to use $x_c-(b_0-\ell)>6.3$, and afterwards use the last line of (4). The size bound on $L_2$ gives
$$
       g_0\ge\frac{b_0-\ell}{L_0 r V^3[(b_0-\ell)/\Delta]^{1/h}}
                       >\frac{2c}{L_0}.                           \tag{14}
$$
The last inequality is checked separately in each row.

For any integer $L\ge L_0$ take the largest visited $l\le L$. The argument up to (6) works unchanged for the intermediate target $L$ in place of $s$, with $1\le L/l\le V$. It needs only the clock $l/B$. It gives $z_L(l/B)-1\le\exp[-(x(l)-d)/B]$, hence $\gamma(L)\ge g_0$ by retaining one second eigenvalue.

To reach $T\ge L/2$, suppose first that the starting clock is at most $\lfloor L/2\rfloor$. This holds automatically in the purity test. Choose the last visited $l$ with $\tau=l/B\le\lfloor L/2\rfloor$. Then $l\le L$ and $L/l<2V/r<1.15$ since the next clock is integral. Apply the [three spatial enlargements](WILSON_FINITE_ENTROPY.md#5-reaching-the-half-period) from side $l$ to $L$ at this fixed time. For each change the raw spatial power comparison at $\tau$ and exchange of time $l$ with the enlarged side bound the new log trace in Perron units by $[B L/((B-1)l)]$ times the old one. Thus
$$
 \log z_L(\tau)
 \le [1.15B/(B-1)]^3 e^{-6.3/B} e^{-g_0\tau}
             <(\log2)e^{-g_0\tau}
$$
for $B=2,r$. Convexity of $2^y$ on $0\le y\le1$ gives $z_L(\tau)-1\le e^{-g_0\tau}$. Powering the excited weights gives the corresponding bound at every $T\ge L/2$. This proves (1) from the purity input and the needed assertion for later restarts.

## 6. Passing from two cubes to a starting side

Use [the finite two-cube comparison](WILSON_FINITE_ENTROPY.md#6-two-cubes-at-a-finite-mesh) with the current $x_0$. For clarity $n_{\rm cube}=8n_*/7$, so $rn\ge2n_*$ in this application. We seek a multiple $l$ of seven in $(rn,kn]$ with $R_r(l)\le G(x_0)$. If none exists, list these multiples $l_1,\dots,l_m$ with $l_0=rn$ as a marker for the initial time $n$. Write $U_0=p(n,n,n,n)$, $U_i=p(l_i/r,l_i,l_i,l_i)$. At each step increase the spatial sides first. Comparison (2) using the entropy at the later time gives
$$
          U_{i-1}-U_i\ge
                 r(l_i/l_{i-1}-1)H(x_0/r)/l_i^4 .
$$
This also holds for the first step because $l_0/r=n$ and the new spatial sides are at least $n$. Since $l_i/l_{i-1}\le V$, put $C_0=H(x_0/r)/(r^3(1+V)(1+V^2))$. Factoring the difference of fourth powers and summing gives $U_0-U_m\ge C_0(n^{-4}-r^4/l_m^4)$. The failed test at $l_m$, monotonicity to the $kn$ cube and $l_m>kn-7$ then imply
$$
 d_k(n)> k^4 C_0+
         (1-7/(k n_{\rm cube}))^{-4}[G(x_0)-r^4 C_0].
$$
The bracket is negative in every row. The right side exceeds the displayed $d_2$ threshold for $k=2$ and exceeds $64^4$ times the displayed $F$ threshold for $k=64$. In the latter case use $d_k(n)\le k^4 F(n)$ since the cube pressure is above the bulk limit.

Restart (4) at the resulting side $L_0=l$ with $B=r$. By (14) the gap is at least $2c/(kn)$ for $L\ge kn$, and the trace estimate holds whenever $L\ge kn$ and $L\ge 2l/r$. For $k=2$ and $2n\le L<2l/r$ we also have $-\log\mathcal P_n\le d_2(n)<G_2(6.7)$ by spatial monotonicity. Thus $z_{2n}(n)-1\le e^{-3.35}$. Apply the three enlargements of §5 with $L/(2n)<2/r<1.15$ and $B=2$. They give
$$
         z_L(n)-1\le\exp(2.3^3 e^{-3.35})-1<e^{-c}.
$$
Powering to all $T\ge L/2$ completes (1).

## 7. Numerical and analytic scope

Run `python3 -B scripts/wilson_delayed_entropy.py` with python-flint for the [saved record](data/wilson_delayed_entropy.json). The verifier uses 160-bit Arb balls on 2,048, 4,096 and 8,192 closed cells per row in the first, middle and final bounded ranges respectively. It also checks the unbounded tail by the decreasing exponential majorants, the two clock roundings, and the row constants. In the middle range the formulas for $X,C,M,B,S$ are enclosed throughout each cell. The script evaluates no Wilson integral and the scalar checks do not formalize the transfer and entropy arguments. The spectral implications use (1) only after a qualifying input at the coefficient in question.
