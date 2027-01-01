# A stronger dyadic pressure test by averaging rectangular spectra

[Two-integral observable](WILSON_DYADIC_TEST.md) · [Larger logarithmic allowance and averages](WILSON_PRESSURE_WINDOWS.md) · [Ordered level transport](WILSON_SCALE_CLOSURE.md) · [Four-length theorem](../yang_mills_mass_gap/circle/plaquette_gap_20261211/physical/swarm/sign/thermal_four.md) · [Arithmetic checks](scripts/wilson_dyadic_transport.py) · [Record](data/wilson_dyadic_transport.json)

## 1. Two sufficient bounds

Use precisely the common bulk subtraction, symmetric rectangular extraction, reference bound and local field hypotheses of [the dyadic test](WILSON_DYADIC_TEST.md) and [D216–21](../yang_mills_mass_gap/circle/plaquette_gap_20261211/physical/thermo/plateau.md). Put $L_j=2^jL_0$. For positive integer clock multiples $m_j$ use
$$
 B_j=\frac1{m_j}\log Z(m_j L_j,L_j,L_j,L_j),\qquad
 \Delta_j=B_j-\frac{B_{j+1}}{16}.
$$
The difference can be measured on two ordinary raw integrals at the same coefficient using exact doublings before extraction. Only $B_j$ itself needs the bulk subtraction. Ordered upper limits of the differences suffice.

For the clocks $m_j=(j+1)^2$ of that test we obtain the following improvement over $3/8$.
$$
 \boxed{\displaystyle
  \limsup_{j\to\infty} j\Delta_j<
     \frac{135}{76(15-16\log 2)}=0.45434\ldots
   \quad\Longrightarrow\quad E_{\mathsf H}((0,\mu))=0\ \text{for some }\mu>0.}       \tag{1}
$$
Here $\mathsf H$ is the reconstructed Hamiltonian. In particular $\limsup j\Delta_j\le9/20$ suffices. Section 6 gives a second option with **different integrals**. With $m_j=j$ it suffices that $j\Delta_j$ be bounded by any fixed constant. Even a small multiple of $\log j$ is allowed there.

The thresholds refer to dimensionless differences. The proof does not establish either large-volume bound for the Wilson action. In particular it requires information on an unbounded sequence of physical sizes.

## 2. Selecting scales where the trace grows

Write $Z(t,X)=\sum_k e^{t\eta_k(X)}$ for the symmetric rectangular trace, $X=(x,y,z)$, $h(X)=\max_k\eta_k(X)\ge0$. Use
$$
  W(L)=Z(L,L,L,L),\quad W_j=W(L_j),\quad
  c(L)=Lh(L,L,L),\quad c_j=c(L_j).
$$
The argument will first prove that if
$$
       \limsup j c_j<\frac{3}{4I_*},
       \qquad I_*=\frac{95}{16}-\frac{19}3\log2,                   \tag{2}
$$
then $W$ is bounded. Choose $A>0$ and $0<\gamma<1$ with $c_j\le A/j$ eventually and $4 I_* A/3<\gamma$. Normalized monotonicity gives $c(L)\le16 c_j$ for $L_j\le L\le2L_j$. Thus $c(L)\to0$.

Suppose $W$ is unbounded. The [integer crossing estimate (6)](WILSON_SCALE_CLOSURE.md#2-an-integrality-obstruction-to-growth) gives arbitrarily late lengths $L$ with $W(L)(1-e^{-c(L)})>1/e$, by taking first upward crossings of integers plus $2/e$. On $[L_j,2L_j]$ this requires $W(L)\ge j/(16e A)$. The four-clock derivative bound $d\log W/d\log L\le 4c(L)$ gives $W(L)\le W_j e^{O(1/j)}$. In particular $W_j/j^\gamma$ is unbounded.

Take indices $N\to\infty$ at running maxima of $W_N/N^\gamma$, so that
$$
               W_j/W_N\le (j/N)^\gamma\qquad(1\le j\le N).
                                                                    \tag{3}
$$
Write $a_N=\lfloor\sqrt N\rfloor$, $b_N=N-a_N$ and sum over $a_N\le j\le b_N$. On positive lengths $\ell=(t,x,y,z)$ define
$$
 Z_j(\ell)=Z(L_j\ell),\qquad
 F_N(\ell)=\frac1{W_N}\sum_{j=a_N}^{b_N}\big[Z_j(\ell)-W_j\big].
                                                                    \tag{4}
$$
This sum uses ordinary traces. No logarithm of the deviations is taken.

### Local bounds

Work on a fixed compact box $[a,b]^4$ in the positive orthant. Take an integer $k$ with $2^{-k}<\min(a,1)$ and $2^k>\max(b,1)$. The derivative of $\log Z_j$ in a clock is bounded above by the largest scaled exponent $L_j h(L_j X)$. By monotonicity of $h(X)/(xyz)$ this is $O_{a,b}(1/j)$, comparing with $L_{j-k}$. Integrate one coordinate at a time from the smaller cube to the rectangle and then to the larger cube. Thus
$$
      e^{-C/j} W_{j+k}\le Z_j(\ell)\le e^{C/j}W_{j-k}.              \tag{5}
$$
In particular $Z_{a_N}(\ell)/W_N\to0$ by (3). At every $j=N-O(\sqrt N)$ below $N$, $W_j/W_N\to1$ uniformly, by (3) and the four-clock upper derivative bound integrated up to $N$. Thus $Z_{b_N+1}(\ell)/W_N\to1$. Since $Z_j(2\ell)=Z_{j+1}(\ell)$, every local limit of (4) satisfies
$$
                         F(2\ell)=F(\ell)+1 .                      \tag{6}
$$

For clarity, the following bounds are uniform on the compact box.
$$
  \frac1{W_N}\sum_j \frac{Z_j(\ell)}j\le C,\qquad
  \frac1{W_N}\sum_j |Z_j(\ell)-W_j|\le C.                           \tag{7}
$$
The first follows from (3), (5) and $\sum_{j\le N}(j/N)^\gamma/j\to1/\gamma$. For the second, the positive variation of the sequence $W_j$ on the summation interval enlarged by $k$ at both ends is $O(W_N)$ since $W_{j+1}\le e^{C/j}W_j$. Its negative variation is at most the positive variation plus its initial value. Sum (5) using these variation bounds, with each consecutive difference appearing only boundedly often.

Put $E_{jk}(X)=-L_j\eta_k(L_j X)$ for the ordered energies in the first clock, using $k$ now for the level label. On the compact box $E_{jk}\ge-C/j$. The pure first derivatives of $F_N$ are uniformly bounded by convexity and (7) on a larger compact box. Negative energies contribute at most $C\sum_j Z_j(\ell)/(jW_N)$ in absolute value to a first derivative. Consequently
$$
           \frac1{W_N}\sum_{j,k}|E_{jk}(X)| e^{-t E_{jk}(X)}
                           \le C .                                \tag{8}
$$
Every higher pure clock derivative is bounded by using (8) at an earlier clock. The same holds in all axes, since the subtraction in (4) is constant in $\ell$. These estimates give a subsequence converging smoothly on compact sets. Indeed, multiply by a smooth cutoff supported in a larger box. Repeated integration by parts in the largest Fourier coordinate gives uniform decay of any order for the Fourier transforms, hence uniform bounds on mixed derivatives by inversion. Apply compactness on successive boxes. This gives a smooth symmetric $F$ satisfying (6). For every axis its second derivative is nonnegative and log-convex in that axis, in the sense of the geometric interpolation inequality. This follows before the limit by Hölder on the sum of exponentials with nonnegative weights $E_{jk}^2/W_N$.

## 3. Transport of a clock derivative

Use $D_x=x\partial_x$, and likewise for the other variables. The limiting inequality for each pair of distinct axes is
$$
                 |D_x(F-t F_t)|\le t^2 F_{tt}.                     \tag{9}
$$
Indeed fix $\delta>0$ below half the smallest side of a compact box and use the [ordered-level estimate (7)](WILSON_SCALE_CLOSURE.md#3-transport-when-all-three-spatial-lengths-vary) with auxiliary physical length $\delta L_j$. The restored planar slope is at most $h(L_j X)/(L_j x)$. Both the scaled vacuum at $X$ and the scaled auxiliary vacuum at $(\delta,y,z)$ are $O_\delta(1/j)$ by the comparison used in (5). Thus almost everywhere along the $x$ segment,
$$
          |D_x E_{jk}|\le (1+C\delta)|E_{jk}|+C_\delta/j,
$$
with $C$ independent of $\delta$. The same ordered ranks occur along that segment. The derivative of $(1+tE)e^{-tE}$ with respect to $E$ is $-t^2 E e^{-tE}$. It follows that
$$
 |D_x(F_N-t\partial_t F_N)|
    \le (1+C\delta)t^2\partial_{tt}F_N
           +\frac{C_\delta t^2}{a_N W_N}
                    \sum_{j,k}|E_{jk}|e^{-tE_{jk}} .
$$
One can integrate the inequality on segments first. Local Lipschitz continuity of ordered levels and the earlier-clock bound justify the absolutely summable derivatives there, as in [the transport estimate](WILSON_SCALE_CLOSURE.md#4-a-bound-on-trace-growth-and-completion-of-the-test). Now use (8), pass to the smooth limit and then let $\delta\downarrow0$. This proves (9). The factor $E$ in the derivative removes the cost of having many near-zero levels.

Write
$$
        H(X)=\lim_{t\to\infty} F_t(t,X)
              =\lim_{t\to\infty} F(t,X)/t .
$$
The limit is finite. The derivative increases in $t$, and for every fixed $t>0$ we have
$$
 F_t(t,X)\le\limsup_N \frac1{W_N}\sum_j L_jh(L_jX) W_j .           \tag{10}
$$
Indeed the same bound holds before passage to the limit with $Z_j(t,X)$ in place of $W_j$. Their replacement costs $O_{t,X}(1/a_N)$ by (7). The right side of (10) is locally bounded by the above comparisons. In particular
$$
       H(1,1,1)\le A/\gamma,\quad
       H(x,y,z)\le C_{y,z}x\quad(x\ge1),\qquad H(2X)=H(X)/2.       \tag{11}
$$
The second bound follows by comparing the normalized vacuum with a fixed translated dyadic index below $\min(1,y,z)$. The last identity follows from (6).

For each $u>0$ integrate the total logarithmic scaling derivative of $F-tF_t$ along $(us,s,s,s)$, $1\le s\le2$. By (6) the increment is one. The time contribution is $-t^2 F_{tt}$, and each of the three spatial contributions is at most $t^2 F_{tt}$ by (9). Hence
$$
            1\le2\int_1^2 (us)^2 F_{tt}(us,s,s,s)\frac{ds}{s}.
$$
Integrate against $du/u^2$ on $[1,\infty)$, using Tonelli. This gives $1/2\le\int_1^2 [H(s,s,s)-F_t(s,s,s,s)]\,ds$. On the diagonal the integral of $F_t$ is $1/4$ by symmetry and (6). Thus
$$
                    \frac34\le\int_1^2 H(s,s,s)\,ds .              \tag{12}
$$

## 4. A stronger convexity for the limiting slope

In any one spatial variable $x$, $H$ is smooth and $H_{xx}$ is nonnegative and log-convex. To justify this extraction, $F(T,X)/T$ for $T\ge1$ is locally bounded in $X$ by (10), convexity and the values at time one. Also $(-1)^q\partial_x^q F\ge0$ for $q\ge2$. In taking the limit of (4), contributions from negative energies to a derivative of order $q$ have absolute value at most $C_q a_N^{1-q}$ by (7). Thus the pure derivatives of $F(T,X)/T$ are successively bounded on smaller compact boxes by secants, since each preceding derivative is convex or concave. As in §2 we get smooth local convergence, and log-convexity of the second derivative passes to the limit.

Interchange $x,t$ in (9) and divide by $t$. Taking $t\to\infty$ gives
$$
        |H-x H_x|\le x^2 H_{xx},\qquad D_x^2 H\ge H .              \tag{13}
$$
For the left side one may pass to the limit in the two signed inequalities against nonnegative compactly supported tests in $X$. Integrate the $x$ derivative by parts and use local boundedness and convergence of $F_t$. This avoids any exchange of limits in a mixed derivative.

Fix $y,z$ and put $f(x)=H(x,y,z)$, $B=f-xf'$. By (13), $-xB'\ge|B|$. If $B(x_0)<0$, then $B(x)/x\le B(x_0)/x_0<0$ for $x\ge x_0$, as follows by differentiating this quotient where $B$ is negative. Thus $(f/x)'=-B/x^2\ge c/x$ there, contradicting (11). Hence $B\ge0$. The function $H/(xyz)$ is nonincreasing in each variable. Since doubling all three divides it by sixteen, it must be nonnegative.

Write $\beta=\lim_{x\to\infty} f(x)/x\ge0$. Convexity gives $f'(x)\to\beta$ by secants. From $D_x^2f\ge f$ we obtain
$$
 \frac{d}{dx}\left(f'+\frac{f}{x}\right)\ge0,\qquad
 f'+\frac{f}{x}\le2\beta .
$$
Thus $r(x)=f(x)-\beta x\ge0$ has $xr(x)$ nonincreasing, so $r\to0$. Also $r$ obeys log-convex interpolation. Indeed $r''=f''$ has this property, and by integration using $r'(\infty)=r(\infty)=0$,
$$
                  r(x)=\int_0^\infty s f''(x+s)\,ds .
$$
Apply Hölder under this integral.

Finally $P=H/(xyz)$ is separately convex in the three variables $x^{-2},y^{-2},z^{-2}$. Writing $v=x^{-2}$ gives $D_x^2H-H=4xyz\,v^2\partial_{vv}P$. This is stronger than the reciprocal-length convexity used in the earlier chord estimate. It has been proved for the slope obtained by averaging at the record indices.

## 5. Integrating between consecutive samples

Let $a=H(1,1,1)$. Monotonicity of $P$ and (12) imply $a>0$. Put
$$
         B=H(2,1,1)/a,\qquad C=H(2,2,1)/a .
$$
Then $B\le2$, $C\le2B$, and $H(2,2,2)/a=1/2$. In the following one-variable calculation take $f(x)=H(x,1,1)/a$, so $f(1)=1$. Scaling gives $f(1/2)=2C$. At $1/4$ compare the normalized pressure with the $1/4$ cube to get $f(1/4)\le64$. With $\beta,r$ for this $f$ as in §4 we have
$$
 B\le2\beta+\tfrac12(1-\beta),\qquad
 2C\le\tfrac12\beta+16(1-\beta)^{1/3}.
$$
Indeed $r(2)\le r(1)/2$ and $r(1/2)\le r(1/4)^{2/3}r(1)^{1/3}$. Here $0\le\beta\le1$.

It follows that $C\le15/4$ and $B+C\le45/8$. For $B\le15/8$ use $C\le2B$. Otherwise $\beta>11/12$, and
$$
 C\le\tfrac14+8(1-\beta)^{1/3},\qquad
 B+C\le\tfrac34+\tfrac32\beta+8(1-\beta)^{1/3}.
$$
Both right sides decrease from $\beta=11/12$ to one, and $12^{-1/3}<7/16$.

Put $w=4(1-s^{-2})/3$. Apply the separate convexity of $P$ in §4 in all three variables. Integrating the chord bounds gives
$$
 \begin{aligned}
 a^{-1}\int_1^2 H(s,s,s)\,ds
   &\le I_0+I_1 B+I_2 C+I_3/2,\\
 I_k&=\int_1^2 s^3 {3\choose k}w^k(1-w)^{3-k}2^{-k}\,ds,\\
 (I_0,I_1,I_2,I_3)&=\left(\frac{17}{12}-\frac{16}9\log2,\quad
 -\frac72+\frac{16}3\log2,\ 3-4\log2,\ -\frac13+\frac89\log2\right).
 \end{aligned}
$$
Since $I_2>I_1>0$, use the bounds on $B+C$ and $C$. The right side is at most
$$
         I_0+\tfrac{15}8 I_1+\tfrac{15}4 I_2+I_3/2
                       = I_*=1.54756785\ldots .
$$
Equations (11) and (12) now give $3/4\le I_* A/\gamma$, contrary to the choice of $\gamma$. This proves boundedness of $W$ under (2).

For any nondecreasing sequence of positive integer clocks, [dyadic telescoping (3)](WILSON_DYADIC_TEST.md#1-recovering-a-bound-on-the-vacuum-term) gives $c_j\le B_j=\sum_{l\ge0}16^{-l}\Delta_{j+l}$. In particular $\limsup j c_j\le(16/15)\limsup j\Delta_j$. Thus (1) implies (2), since $45/(64I_*)=135/[76(15-16\log2)]$. We have shown $c(L)\to0$ and $\sup W<\infty$. The separation above a finite cluster is [K1345–46](../yang_mills_mass_gap/circle/plaquette_gap_20261211/physical/swarm/sign/thermal_four.md), with the reconstructed gap following under the field hypotheses in [D216–21](../yang_mills_mass_gap/circle/plaquette_gap_20261211/physical/thermo/plateau.md).

## 6. A shorter clock with a logarithmic allowance

Here is an independent argument using only convexity, monotonicity and the integer crossing obstruction before the four-length theorem. For any nondecreasing integer $m_j\to\infty$ with $m_{j+1}/m_j\to1$ it suffices that
$$
                 \limsup_j \frac{m_j\Delta_j}{\log m_j}
                                    \le\frac{45}{136}.             \tag{14}
$$
For instance $m_j=j$ permits $j\Delta_j=O(1)$ with no specified constant. The new test includes a different contribution from the excited trace. One cannot substitute the differences obtained using $(j+1)^2$ into the test for $j$.

Write $A_j=m_j B_j$. By telescoping and monotonicity of $(\log m)/m$ for large $m$, (14) gives
$$
          \limsup_j A_j/\log m_j\le 6/17,\qquad
          c_j=O((\log m_j)/m_j).
$$
Thus $c(L)\to0$. If $W$ is unbounded take the same first upward crossings as in §2 at $L=(1+u)L_j$ with $0\le u\le1$. Write $a=L_j$, $T=m_j a$ and $X=\log W(L)$. The crossing estimate and $c(L)\le16 c_j$ imply
$$
          X\ge\log m_j-\log\log m_j-O(1).
$$
On the other hand at the crossing the first clock derivative of $\log Z$ at the $L$ cube is nonnegative by symmetry. By clock convexity, $X\le\log Z(T,L,L,L)$ for large $j$.

Use the spatial chords of $\log Z$ from $a$ to $2a$, keeping $T$ fixed. At corners with $l=0,1,2$ doubled lengths, the upper bounds are $2^l A_j$ by normalized monotonicity. At the last corner interpolate the time between $2a$ and $2a m_{j+1}$. The upper bound there is
$$
           \lambda_j\log W(2a)+(1-\lambda_j)A_{j+1},\qquad
           \lambda_j=\frac{2m_{j+1}-m_j}{2m_{j+1}-2}\to\frac12 .
$$
The four-clock derivative bound gives $\log W(2a)\le X+o(1)$ uniformly. Consequently
$$
  (1-u^3\lambda_j)X
        \le [(1+u)^3-8u^3]A_j+u^3(1-\lambda_j)A_{j+1}+o(1).
$$
Now $\log m_{j+1}/\log m_j\to1$, so
$$
 \limsup \frac X{\log m_j}\le
       \frac6{17}\max_{0\le u\le1}
                 \frac{(1+u)^3-(15/2)u^3}{1-u^3/2}<1.
$$
Indeed the denominator times $17/6$ minus the numerator is
$$
       \frac1{162}-\frac29(u-2/3)
             +\left(\frac{61}{12}u+\frac{34}9\right)(u-2/3)^2>0,
$$
by completing the square after dropping $61u/12$ in the last coefficient. This contradicts the crossing lower bound. Hence $W$ is bounded, and the same four-length and field implication applies.

## 7. Checks and scope

Run the [Python replay](scripts/wilson_dyadic_transport.py) for the [arithmetic record](data/wilson_dyadic_transport.json). It integrates the inverse-square chord weights as rational combinations of $1,\log2$, encloses the resulting constant with rational bounds, and checks the small polynomial inequalities in §§5–6. It does not test the common rectangular extraction, ordered transport, limit arguments, or actual large-size Wilson integrals. The two estimates remain sufficient conditions under the hypotheses in §1.
