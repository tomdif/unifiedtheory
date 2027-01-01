# A logarithmic gap criterion when three periods grow

23 December 2026 AST · Conditional research proof for review · [Isolated branch](WILSON_ISOLATED_BRANCH.md) · [Real-period Wilson limit](WILSON_SYM27_TERMINAL_TEST.md) · [Thermal bounds](WILSON_BULK_TRACE.md) · [Two-axis exterior estimate](../yang_mills_mass_gap/circle/plaquette_gap_20261211/physical/gap/exterior.md)

## 1. A criterion with one fixed spatial period

Use the symmetric rectangular pressure family with a common bulk subtraction and the analytic comparisons of the linked notes. Lengths below are real after extraction. Increase $R\ge1$ so the full domain of the argument lies inside the available range. For $j=1,2,3,4$ let $p_j$ be the pressure above bulk with $j$ finite periods and $4-j$ infinite periods. The latter are commuting infima. Write $F$ for the bulk-subtracted log partition, so $F=(\prod L_i)p_4$. For each spatial triple $X$, let $h(X)$ be the largest exponent, equal to $(\prod X_i)p_3(X)$, and $\gamma(X)$ the first energy above it counting multiplicity, so a repeated top gives gap zero. Use
$$
            Y(t;X)=F(t,X)-t h(X),\qquad U(t;X)=e^{Y(t;X)}-1 .
$$

**Claim.** Fix $u\ge R$. There is a constant $G$ depending only on the reference pressure bound and $R$ such that the following input at all sufficiently large $L$ suffices:
$$
 \boxed{\qquad
     \gamma(u,L,s)\ \ge\ \frac{G u}{\log L}
        \quad\left(L/4\le s\le 4 L(\log L)^2\right).
        \qquad}                                                    \tag{1}
$$
Then there are $m_u>0,L_u<\infty$ such that
$$
 \begin{split}
      \gamma(u,x,y)&\ge m_u\qquad(x,y\ge L_u),\\
      0\le p_4(u,x,y,t)-p_1(u)&\le C_u e^{-c_u\min(x,y,t)}
                       \qquad(x,y,t\ge L_u).                         \tag{2}
 \end{split}
$$
This includes the limits sending one or two of $x,y,t$ to infinity. In particular an eventual uniform positive gap for this $u$ is equivalent to (1). The first implication can use only a finite range of large $L$ since a sufficiently small trace on one spatial rectangle propagates. We give the details below.

Thus if there is no uniform positive gap for this fixed $u$, there are arbitrarily large $L$ with a rectangle violating (1). This rules out an arbitrarily slow uniform closing of the gap on these rectangles. The result is about the table and also gives a transfer estimate along its extraction in §6. **It does not prove (1)** for the Wilson measure. Moreover the conclusion allows $m_u$ to vanish as $u$ grows. The full mass problem permits all four periods to grow.

## 2. What costs at most the spectator area

From (A76)–(A77) in the exterior estimate, with the same conclusions for infinite spectators by taking infima,
$$
       0\le p_j(s,X)-p_{j-1}(X)\le C/s^2\quad(1\le j\le3),          \tag{3}
$$
where $p_0=0$. Also $p_4(R,R,R,R)$ is bounded. Constants denoted $C$ may increase, with dependence only on the reference data above. In particular all the estimates below are uniform in $u$ except where shown.

For $r\ge R$, put
$$
          D_3(r)=F(u,r,r,r)-ur^3 p_1(u).
$$
By monotonicity $D_3\ge0$. A derivative in any one length of the log partition is bounded above by its limiting vacuum slope. The derivatives are continuous by the exponential sums and separate convexity. Hence
$$
 D_3'(r)\le 3u r^2[p_3(u,r,r)-p_1(u)]\le 6 C u,\qquad
                          D_3(r)\le C u r.                          \tag{4}
$$
For fixed $u,L$ subtract the planar density from the two other readings:
$$
 \begin{split}
   D(x,t)&=F(u,L,x,t)-uLxt\,p_2(u,L),\\
   H(x)&=uLx[p_3(u,L,x)-p_2(u,L)],\\
   D(x,t)&=tH(x)+Y(t;u,L,x),\qquad 0\le H(x)\le C uL/x .
 \end{split}                                                       \tag{5}
$$
The last bound is (3). We have $D(L,L)\le D_3(L)$, and $dD(r,r)/dr\le2H(r)$. Consequently
$$
              D(r,r)\le C u L[1+\log(r/L)]\qquad(r\ge L).           \tag{6}
$$
This bound is on a **log** trace. One cannot treat its right side as a bound on the number of levels.

## 3. Suppression at a long aspect and continuation to a square

Set $B=(\log L)^2$, $g=G u/\log L$. Use the gap assumption for the given $u,L$. If $BL\le s\le 2BL$, both $s,2s$ are in its range. By (6) and monotonicity of pressure,
$$
          Y(s/2;u,L,2s)\le D(2s,s/2)\le4D(s/2,s/2)
                          \le C u L[1+\log B].
$$
By the positive spectral sum,
$$
   U(s;u,L,2s)\le e^{-g s/2} U(s/2;u,L,2s)
                         \le e^{-g s/4}                             \tag{7}
$$
for $L$ sufficiently large. In the last comparison $gBL=GuL\log L$ beats the earlier log bound. Read $D(s,2s)$ in both directions. The nonincrease of $H$ follows from its convexity and $H(x)/x\to0$. Thus
$$
  0\le sH(s)\le s[2H(s)-H(2s)]
                =Y(s;u,L,2s)-Y(2s;u,L,s)\le e^{-g s/4}.             \tag{8}
$$
This extracts a bound on the planar vacuum correction itself.

Apply (3) of the isolated-branch estimate with $D$ there equal to $C u L$, and $\epsilon=e^{-gBL/4}$. This is one place where the ratio of the gap to the limiting exponent matters. The exponent $\theta$ in that estimate satisfies
$$
             \theta\ge c\,(\log L)^{-C'} L^{-C'/G}.
$$
Choose $G$ a fixed sufficiently large multiple of $C'$. Then $\theta\ge L^{-1/3}$ eventually. The prefactor there is at most $C''(1+u)$. We obtain
$$
       0\le u L s[p_3(u,L,s)-p_2(u,L)]\le e^{-\sqrt L}
                              \quad(L/2\le s\le2L) .                \tag{9}
$$
The thresholds here may be taken independent of $u\ge R$ whenever the full gap range is supplied, by the factor $u$ in the exponent of (8). At this step the original earlier log trace on the square could be of order $u L$. Inequality (7) alone need not be useful there.


## 4. A finite window and a genuinely short clock

Fix a large $N$. It suffices to have (1) for **every** $L$ in the window
$$
              r_0=N/2^j\le L\le N,\qquad
                  j=\lceil 2\log_2\log N\rceil .                    \tag{10}
$$
In particular $N/(2\log^2 N)\le r_0\le N/\log^2 N$. At every successive doubling $r\to 2r$ inside this window, apply (9) with fixed second period $2r$ and third period $r$. Monotonicity and the symmetry of $p_3$ give
$$
  0\le p_2(u,r)-p_2(u,2r)
       \le p_3(u,r,2r)-p_2(u,2r)
       \le \frac{e^{-\sqrt{2r}}}{2u r^2}.                            \tag{11}
$$
Subtract the **fixed** density $p_2(u,r_0)$ and write $A(r)=F(u,r,r,r)-ur^3 p_2(u,r_0)$. It can be negative. By (4) at the initial size and then (9) at the moving size,
$$
       A(r_0)\le C u r_0,\qquad
       A'(r)\le3u r^2[p_3(u,r,r)-p_2(u,r_0)]\le3 e^{-\sqrt r}.
$$
The derivative bound uses that $p_2(u,r)$ decreases in $r$. Thus $A(N/4)\le C u r_0+C$. Monotonicity of $p_4$ and $p_3(u,N,N)\ge p_2(u,N)$ give
$$
 \begin{split}
 Y(N/4;u,N,N)
   &\le16 A(N/4)+\tfrac14 u N^3[p_2(u,r_0)-p_2(u,N)]\\
   &\le C_4 u N/\log^2 N.                                          \tag{12}
 \end{split}
$$
In the last line sum (11) from $r_0$ up to $N$, so the extra term tends to zero. This is a comparison of pressures at the actual finite periods. It does not require any convergence rate for the limits of those pressures as a period tends to infinity. Apply the gap at $L=s=N$ once:
$$
                U(N/2;u,N,N)\le e^{-G u N/(8\log N)} .              \tag{13}
$$
Indeed subtract $G u N/(4\log N)$ from the upper log bound (12). The size threshold is uniform when $u\ge R$ and (1) holds as stated.

## 5. Propagation after a single small trace

For clarity a crude dyadic version suffices, avoiding optimized numerical constants. Keep $u$ as an untouched spectator. At clock $t$ change an active side $s=2t$ to any $k\in[s,2s]$. Use the exact permutation identity (2) in [the Wilson bridge](WILSON_SWARM_BRIDGE.md#2-changing-a-single-side), with $H_v=vY(t)-Y(vt)$ on the relevant spatial box. Monotonicity of $Y$ gives
$$
       Y(t;\mathrm{new})\le H_2(t;\mathrm{new})
                      \le H_{k/t}(t;\mathrm{old})
                      \le 4Y(t;\mathrm{old}).
$$
Two changes at this clock thus cost at most a factor 16 in $Y$. Start at $t_0=N/2$ with both active sides $N$, and target arbitrary $x,y\ge N$. At each stage double each active side, stopping it at its target, and then double time. Every side still growing starts at twice the current clock. Write $U_j$ for the excited trace just before stage $j$, at $t_j=2^j t_0$. If $U_j\le2^{-10}$, the excited trace after the spatial changes is at most $e^{16 U_j}-1\le32 U_j$. Doubling time squares each positive spectral weight, so
$$
                     U_{j+1}\le 2^{10} U_j^2 .
$$
Consequently any positive $a$ with $U_0\le 2^{-10} e^{-a t_0}$ gives $U_j\le 2^{-10} e^{-a t_j}$ for all $j$. Both targets are reached eventually. Letting the clock grow bounds the gap there by $\gamma(u,x,y)\ge a$. For (13) one may take $a=G u/(8\log N)$ for sufficiently large $N$. This proves the first line of (2), with a finite window as in (10). The whole comparison uses only positive ordinary traces and axis exchange, and is valid also with integer clocks and sides.

## 6. Exponential pressure and the lattice consequence

For fixed $u$, use this positive gap in §§2–3 at all sufficiently large lengths. Now take $g=m_u$ and a sufficiently large **constant** $B=B(u,m_u)$ in (7), so that $gB/4>C u(1+\log B)$. In the application of the isolated-branch bound $D/(g L)$ is then bounded independently of $L$, and $\theta$ is bounded below by a positive constant depending on $u,m_u$. This improves (9) to $C_u e^{-c_u L}$. Sum (11) to infinity to obtain exponential decay of $p_2(u,r)-p_1(u)$, and then (9) gives the same for $p_3(u,r,r)-p_1(u)$. In (4) the upper derivative bound is now integrable at infinity, so $0\le D_3(r)\le C_u$. Pressure monotonicity gives $Y(r/2;u,r,r)\le4D_3(r/2)$. The uniform positive gap yields $U(r;u,r,r)\le C_u e^{-m_u r/2}$, and hence the same type of exponential bound for $D_3(r)$ by restoring the vacuum contribution. Decrease the larger periods to the minimum using pressure monotonicity. This proves the second line of (2).

If the table is a mesh limit as in the [terminal test](WILSON_SYM27_TERMINAL_TEST.md), the input (1) is needed only on that limit. Use integer spatial sides $u_d/d\to u$, $N_d/d\to N$ with $N_d$ even on the original lattice with $d$ ticks per unit. The normalized traces converge at the shape of (13). Reserve a fixed factor in the exponent and apply §5 on the **original** lattice. In particular for all sufficiently fine cutoffs of that extraction and all integer $X,Y\ge N_d$ we get, for example,
$$
                d\,\gamma_B(u_d,X,Y)\ge G u/(16\log N).
$$
Only commensurability of the doubled clocks is needed. This statement keeps the same bare coupling across the entire comparison at each cutoff. It says nothing uniform in the first period unless the bounds are made uniform as that period also moves.

