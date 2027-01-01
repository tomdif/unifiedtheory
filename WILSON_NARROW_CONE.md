# A narrow momentum cone leaves a positive energy gap

29 December 2026 · Proof for review · [Two reflection directions](WILSON_CROSS_CLOCK_SPECTRUM.md) · [Using one range of energies](WILSON_SPEED_ANNULUS.md)

## 1. An inequality for analytic tests

Take either row of [the clock table](WILSON_CROSS_CLOCK_SPECTRUM.md#2-two-choices-of-coordinates). Use $z=q_c e^{ip(u)}$ in the first clock and
$$
              X=q_d^h,\quad W=e^{ip'(w)},\qquad
                 x=1-X,\quad y=|1-W|                              \tag{1}
$$
in the second. A character is unitary so $0\le y\le2$. For a function $F$ analytic on the open unit disk and continuous on its closure, the spectral support of the first clock at finite energy satisfies
$$
     \boxed{\displaystyle
     2\Re F(z)\le\sup_{\text{second clock}}\{\Re F(X)+\Re F(\bar W)\}.} \tag{2}
$$
The reversed inequality with an infimum also holds. In this formula use the full joint spectrum in the second clock including any zero-transfer states. One can instead work throughout on the two complements of translation invariants or with a common spectator restriction.

Indeed take $P=\exp F$ in [the mixed moment identity (1)](WILSON_CROSS_CLOCK_SPECTRUM.md#2-two-choices-of-coordinates) and use powers $P^k$. For fixed $k$, radial contraction and Taylor polynomials justify the identity for this disk function. In the notation of that identity,
$$
    \int |P(z)|^{2k}\,d\mu
       =\int \big(P(X)\overline{P(\bar W)}\big)^k\,d\sigma .
$$
Take absolute values on the right, then $k$-th roots, and use density of local tests on the left. The damping on the first measure does not remove any finite energies. Taking logs proves (2) and $-F$ gives the lower inequality. In contrast to using separate suprema for the two arguments, the same spectral point is used in both evaluations on the right.

## 2. An explicit test for a gap

Suppose for some $0<l\le1$ that the second clock has
$$
                         x\le l\quad\Longrightarrow\quad y\le x/16. \tag{3}
$$
Then the first clock has **no** finite spectral point with
$$
                            0<|1-z|\le l/64.                         \tag{4}
$$
Here and throughout, support assertions can equivalently be tested with spectral projections of open violations when the inequalities are continuous. For (3) it suffices that its two regions, $x\le l,\ y\le x/16$ or $x\ge l$, cover the spectral support.

To prove this choose any $0<\epsilon\le l/64$ and set
$$
       H(v)=\frac{4v}{(1+v)^2},\qquad
       F(\zeta)=H((1-\zeta)/\epsilon)^{1/4}.
$$
Use the branch $4^{1/4}v^{1/4}/(1+v)^{1/2}$ for $\Re v\ge0$, continuous at zero. If $|1-z|=\epsilon$, $v=(1-z)/\epsilon=e^{i\theta}$ with $|\theta|\le\pi/2$. Then $H(v)=1/\cos^2(\theta/2)$ and $F(z)\ge1$ is real. We bound the right side of (2) by a fixed number strictly below two.

Write $t=x/\epsilon$, $s=y/\epsilon$. The two real parts are bounded above respectively by $A^{1/4},B^{1/4}$ where
$$
             A=\frac{4t}{(1+t)^2}\le1,\qquad
             B=\frac{4s}{1+s^2}\le2 .
$$
Indeed $|1+v|^2\ge1+|v|^2$ on the right half-plane. If $x\ge l$, then $t\ge64$, so $A\le1/16$ and $A^{1/4}+B^{1/4}\le1/2+2^{1/4}<2$.

Otherwise $s\le k t$ with $k=1/16$. We claim
$$
                    AB\le\frac{16k}{(1+k^{2/3})^3}<\frac23.        \tag{5}
$$
For $t\le1/k$ maximize $B$ at $s=kt$. Then the expression is $16k t^2/((1+t)^2(1+k^2t^2))$, increasing up to $t=k^{-2/3}$ and decreasing thereafter, by logarithmic differentiation. For $t\ge1/k$, $A$ decreases and $B\le2$, giving no larger value. The strict comparison follows from $k^{2/3}>3/20$.

Finally $A^{1/4}+B^{1/4}$ increases in each variable. At fixed positive product its maximum on the allowed interval is at an endpoint by convexity in the log of one variable. Thus the sum is at most
$$
          \max\{1+(2/3)^{1/4},\, 2^{1/4}+(1/3)^{1/4}\}<2.
$$
The zero product also satisfies the bound. For example $2^{1/4}<6/5$ and $(1/3)^{1/4}<4/5$. This contradicts (2) at the proposed point. Vary $\epsilon$ to prove (4). All tests used here are continuous at $z=1$.

## 3. The ordinary time axis

Use the first row $c=t$, $u=x_1$ a spatial axis, $d=t+x_1$, $w=t-x_1$. By [the unconditional dispersion bound](WILSON_CROSS_CLOCK_SPECTRUM.md#3-the-transfer-of-a-lower-bound), with $q=q_t$,
$$
                |1-z|^2=(1-q)^2+q|1-e^{ip_1}|^2\le2(1-q)^2 .
$$
Hence (3) implies a lower bound on **all** the positive energies of the ordinary time clock,
$$
                \gamma_t\ge-\log(1-l/128)\ \ge l/128.              \tag{6}
$$
No spatial momentum is excluded from this conclusion. If a state carried zero spatial momentum and a small positive energy, then $z=q$ and the same test would remove it. The invariant sector has $z=1$ and is unaffected.

