# Uniform removal of a periodic wall and the bulk pressure limit

26 December 2026 · Proof for review · [Fixed shapes](WILSON_PERIODIC_TRACE_LIMIT.md) · [Axis exchange](WILSON_SWARM_BRIDGE.md#2-changing-a-single-side) · [Earlier pressure compactness](WILSON_SYM27_TERMINAL_TEST.md#3-a-compact-family-of-limiting-pressure-functions)

## 1. A lattice inequality with no smallness hypothesis

Write $f_B(L)=\log Z(L,B)/\prod_\mu L_\mu$ at integer lengths on the periodic four-dimensional Wilson system. Infinite lengths in $f_B$ denote monotone limits. At fixed $B$ these exist in any order by decrease of each power-sum norm and the elementary lower bound on the Wilson integrand. Put $f_B^\infty=f_B(\infty,\infty,\infty,\infty)$. Use the ordinary positive transfer for every axis. For a spatial triple $\mathbf M$ write $V_{\mathbf M}=\prod_i M_i$ and $z_B(T;\mathbf M)$ for the trace of its $T$-th power divided by the largest eigenvalue to that power. Fix an integer $a$ and define
$$
   C_B(a)=2\log Z(a,2a,2a,2a;B)-\log Z(2a,2a,2a,2a;B)\ge0.
$$
Use lengths in the range of the ordinary transfer (one may take $a\ge 2$). The following bounds require no gap estimate:
$$
 \boxed{\begin{aligned}
  0\le\log z_B(T;\mathbf M)
    &\le C_B(a)\prod_{i=1}^3 (M_i/a-1)
                     &&(T\ge a,\ M_i\ge2a),\\
  0\le f_B(L)-f_B(L^{J})
    &\le \frac{C_B(a)}{a^3}\sum_{\mu\in J}\frac1{L_\mu}
                     &&(\min_\mu L_\mu\ge2a).
 \end{aligned}}                                                       \tag{1}
$$
$L^{J}$ replaces the lengths indexed by $J$ by infinity. The bounds include all physical sectors. A single bounded sequence of these small-box ratios controls the error of removing **any subset** of the periodic walls at larger sizes, in pressure per site.

To verify the first line, put
$$
   H_{s/a}(a;\mathbf M)
       =(s/a)\log Z(a,\mathbf M;B)-\log Z(s,\mathbf M;B)
       =(s/a)\log z_B(a;\mathbf M)-\log z_B(s;\mathbf M).
$$
At $s=2a$ this is at least $\log z_B(a;\mathbf M)$, hence at least $\log z_B(T;\mathbf M)$. For one spatial side changing from $2a$ to $m\ge2a$, keep the other two implicit. Then
$$
      H_2(a;m)\le H_{m/a}(a;2a)
                            \le(m/a-1)H_2(a;2a).                    \tag{2}
$$
Indeed the first inequality is $2\log Z(a,m)\le(m/a)\log Z(a,2a)$ by norm monotonicity, with the same subtracted term by exchange of axes. The second follows since $H_{s/a}(a;2a)$ is concave in integer $s$ and zero at $s=a$. This includes $m$ between multiples of $a$. Applying (2) three times yields the product in (1). For the second line remove one period, using
$$
  f_B(T,\mathbf M)-f_B(\infty,\mathbf M)
                  =\frac{\log z_B(T;\mathbf M)}{T V_{\mathbf M}} .
$$
This identity follows by taking powers to infinity in the same transfer. Divide the first bound by $TV_{\mathbf M}$, use $M_i/a-1\le M_i/a$, and telescope. The single-axis bound persists when any spectator has already been sent to infinity by taking the monotone limit in both terms. This proves (1).

## 2. Removing the common normalization in the scaling limit

Assume the balanced refinement result, including its analytical dependencies. Let $d=2^n$ and $q(B_n+h_0)-n\to u$ as in [the limiting trace](WILSON_PERIODIC_TRACE_LIMIT.md). For $dx$ on the grid allow some coordinates to be infinity and set
$$
       P_n(x)=d^4\big(f_{B_n}(dx)- f_{B_n}^{\infty}\big).
$$
Write $H_u$ for the limit with subtraction of the unit cube, $\mathbf1=(1,1,1,1)$ and $v(x)=\prod x_\mu$ at finite $x$. The new conclusion is that **the whole sequence $P_n$ converges**, including at mixed infinite lengths. There is a unique scalar $c_u$ such that at finite lengths
$$
   P_u(x)=\lim P_n(x)=H_u(x)/v(x)+c_u,\qquad
   c_u=-\lim_{R\to\infty} H_u(R\mathbf1)/R^4 .                        \tag{3}
$$
The convergence holds for arbitrary grid shapes converging coordinatewise in $(0,\infty]^4$, uniformly down to any positive lower length and for $u$ in compact intervals in the sequential sense of [the fixed-shape proof §2](WILSON_PERIODIC_TRACE_LIMIT.md#2-from-dyadic-lengths-to-arbitrary-lengths). In particular the limit commutes with the thermodynamic limit in every subset of the axes. A quantitative version is, for $\ell>0$ and every $x_\mu\ge2\ell$,
$$
 \begin{aligned}
     0\le P_u(x)-P_u(x^{J})&
                  \le \frac{D_u(2\ell)}{\ell^3}
                                   \sum_{\mu\in J}\frac1{x_\mu},\\
      D_u(2\ell)&=2H_u(2\ell,2\ell,2\ell,\ell)
                                      -H_u(2\ell,2\ell,2\ell,2\ell).
 \end{aligned}                                                        \tag{4}
$$

Take first any small dyadic $\ell$ with $a=d\ell$ integral eventually. The lattice $C_{B_n}(a)$ converges to $D_u(2\ell)$ by the balanced limit. The scaled (1) gives the first line of (4) with these prelimit constants. At every fixed dyadic $R\ge 2\ell$,
$$
     P_n(R\mathbf1)=P_n(\mathbf1)+H_n(R\mathbf1)/R^4,\qquad
     0\le P_n(R\mathbf1)\le\frac{4C_{B_n}(a)}{\ell^3 R}.
$$
It follows that $P_n(\mathbf1)$ is Cauchy by taking a limsup over pairs and then $R\to\infty$. This proves (3) on finite shapes by the convergence of $H_n$, and the formula for $c_u$ also for general real $R$ by the same bound and rounding. For a diverging coordinate replace it by any sufficiently large fixed $R$ before taking the limit. The cost of comparing each of the two choices with infinity is at most a constant times $1/R$ uniformly, even when the other axes are unbounded. This proves convergence at arbitrary mixed shapes. Continuity there follows in just the same way by truncating the lengths at $R$. All finite-shape estimates are uniform on compact parameter intervals by the sequential argument for $H_u$. Compactness of $[r,\infty]^4$ in inverse-length coordinates for $r>0$ gives the asserted uniformity. Finally take $a=\lfloor d\ell\rfloor$ for any positive real $\ell$ and pass in (1), approximating boundary lengths from above if needed. This proves (4).

## 3. The cylinder, the thermal function and an obstruction

Use the bulk normalization $F_u(x)=v(x)P_u(x)$ at finite lengths. In [the ordered trace (2)](WILSON_PERIODIC_TRACE_LIMIT.md#1-consequences-of-the-balanced-limit) the shifted logarithmic entries are
$$
        \eta_j(X)=\log a_j(u,X)+V_X c_u,\qquad V_X=X_1 X_2 X_3 .
$$
For fixed $X$,
$$
 \begin{aligned}
  F_u(X,t)&=t\eta_0(X)+\log z_u(X,t),\\
  \eta_0(X)&=V_X P_u(X,\infty)\ge0,\\
  \frac{\log z_u(X,t)}{V_X}
                &=t\big(P_u(X,t)-P_u(X,\infty)\big).
 \end{aligned}                                                        \tag{5}
$$
Indeed the $t$-th root in the exponential representation gives the largest entry, or equivalently one can pass from the exact finite identity of §1. In particular the integrated vacuum contribution is fixed by the mixed limit rather than by an arbitrary subsequence of bulk subtractions.

With $S_u(t)=tP_u(\infty,\infty,\infty,t)$ we have for all positive $t$ and $\ell\le\frac12\min(t,\min_i X_i)$
$$
 \left|\frac{\log z_u(X,t)}{V_X}-S_u(t)\right|
        \le \frac{t D_u(2\ell)}{\ell^3}\sum_{i=1}^3 \frac1{X_i}.        \tag{6}
$$
Apply (4) to the spatial axes once to each pressure on the right of (5). Each of the two errors is nonnegative and bounded by the same number before subtraction. Thus $S_u$ is a nonnegative decreasing convex function, as a pointwise limit of the normalized log sums in (5). The thermal expression is unchanged if the largest eigenvalue is degenerate. No analyticity at a thermal transition in infinite spatial volume follows from finite-box analyticity.

The alternatives in [the fixed trace proof §5](WILSON_PERIODIC_TRACE_LIMIT.md#5-a-sharp-alternative-for-one-observable) imply the following concrete dichotomy. In the successful branch $D_u(m)$ eventually decays exponentially. Hence so do $F_u(L\mathbf1)$ and $S_u(L)$ by (4) with $\ell=L/2$. More explicitly,
$$
             F_u(L\mathbf1)\le 32 D_u(L),\qquad
                   S_u(L)\le 8D_u(L)/L^3 .                           \tag{7}
$$
In the other branch, for $c_*=2\log(1+e^{-6.785/2})-\log(1+e^{-6.785})$,
$$
  P_u(L\mathbf1)-P_u(2L\mathbf1)
       \ge \frac{D_u(2L)}{(2L)^4}\ge \frac{c_*}{(2L)^4}.
$$
The first bound uses separate monotonicity comparing $L\mathbf1$ with $(L,2L,2L,2L)$. Telescope over doublings to get
$$
                         F_u(L\mathbf1)\ge c_*/15
                              \qquad\text{for all }L>0 .             \tag{8}
$$
In particular $\liminf_{L\to\infty} F_u(L\mathbf1)=0$ suffices for the uniform lattice conclusion of the aspect test. One need not first know a rate. Conversely, (4) alone bounds the pressure error, and its $1/L$ scaling gives an $O(L^3)$ bound for the **total** log excess. Such a bound does not exclude (8).

The uniformity in §2 used the exact transfer in the original model. No inverse of a coarse transfer or control of a conditional gap in a large spatial box was assumed in taking the mixed limits.

