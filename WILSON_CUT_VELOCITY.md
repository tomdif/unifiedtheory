# The speed of one cut against an arbitrary exterior

27 December 2026 (New York) · Proof for review · [Earlier motion estimate](WILSON_BRIDGE_GRADIENT.md) · [Correction for the reversed step](WILSON_LONGER_RING.md) · [Time translation](WILSON_CLOCK_TRANSPORT.md)

## 1. Small tests cost less

Take full spatial cuts $X_i$ on an ordinary Wilson ring of length $s=P D$ ticks, with $D$ ticks per physical unit. Write $K_j$ for the kernel of the $j$-th power of the transfer in Perron units and $z(j)$ for its trace. As in [the earlier estimate](WILSON_BRIDGE_GRADIENT.md), use the positive continuous kernels and the spectral powers on the positive spectrum. We assume a trace budget
$$
         1+\log z(B)\le M,\qquad B=\lfloor bD\rfloor
$$
at one fixed positive physical time $b$. The one-reference pressure hypothesis A6 at a sufficiently small side gives $M\le C_b(1+P^3)$ as in [the time exterior proof](WILSON_TIME_EXTERIOR.md#2-one-common-observer-for-order-r-time-layers). It is enough to take $b$ sufficiently large. At fixed $P$ assume this budget eventually in the mesh.

Let $x=X_0,w=X_{a+c}$ be two cuts with $a,c\ge40B$ and $s-a-c\ge40B$. Let $Z$ be the **whole other arc** from $w$ to $x$, including these endpoints. For a real measurable $|f|\le1$ on one cut and $Z$, use
$$
         \|f\|_*=\max_{q=a,a+1}
                     \left(\mathbb E|f(X_q,Z)|^2\right)^{1/2}.
$$
Then for $B$ sufficiently large at fixed $M$,
$$
 \boxed{\displaystyle
        \left|\mathbb E[f(X_{a+1},Z)-f(X_a,Z)]\right|
             \le \frac{C\sqrt M}B\,\|f\|_*
                         +\frac{C_M}{B^{3/2}} .}                  \tag{1}
$$
The first constant is numerical and the second may grow arbitrarily fast with $M$. The leading term is proportional to the **actual norm** of the reading. This matters when an almost invariant function is replaced by a small residual. The threshold $B$ and remainder are harmless only because the mesh limit is taken at fixed spatial size first.

## 2. One averaged insertion

For $i,j\in\{8B,\ldots,10B-1\}$ put
$$
                A=a-i,\quad C'=c-1-j,\quad T=A+C'.
$$
For auxiliary cuts $y,z$ use the mean $V(y,z,Z)$ of $f$ with the variable cut on the bridge from $y$ to $z$, at distances $A,C'$ from them. Let $J_{l,h,r}$ integrate this same function with factors
$$
      K_l(x,y) K_r(y,z) K_h(z,w)
$$
and the original external arc from $w$ to $x$, dividing by $z(s)$, with $l+h+r=a+c$. We use the letter $z$ for a cut only inside these integrals. The difference on the left of (1), before absolute values, equals
$$
      (J_{i+1,j,T}-J_{i,j,T+1})
                      -(J_{i,j+1,T}-J_{i,j,T+1}).                   \tag{2}
$$
In the first parenthesis use the law $\alpha$ with factors
$$
           K_i(x,y') K_1(y',y) K_T(y,z) K_j(z,w)
$$
and unchanged exterior and normalization. The difference is $\mathbb E_\alpha G$ for $G=V(y,z,Z)-V(y',z,Z)$. Write $\alpha^*$ for the law with $y,y'$ exchanged.

Use the **longer ring** law $\beta$ on these same variables with factors
$$
       K_{i+1}(x,y)K_1(y,y')K_{T+1}(y',z)K_j(z,w)
$$
and normalization $z(s+2)$. Put $H_v=\mathbb E_s\log K_v(X_0,X_v)$ and $d_v=H_v-H_{v+1}$. By cancellation of the unchanged factors,
$$
          D_{\rm KL}(\alpha\Vert\beta)
                =d_i+d_T+\log z(s+2)-\log z(s)
                \le C M/B.                                       \tag{3}
$$
Indeed in the numerator under $\alpha$ the $i,T$ kernels occur at their own lags, and the $i+1,T+1$ kernels of the denominator are evaluated at those longer lags under $\alpha$. This last fact would fail with $\alpha^*$ instead of $\beta$.

To see the bound, the arc means are convex by the two-pin information identity [D251](../yang_mills_mass_gap/circle/plaquette_gap_20261211/physical/thermo/loss.md#1-exact-formulas-on-the-actual-ring), with $d_{s-1}\ge0$ by comparison to the one-step Perron transition as in [the finite strip identity](WILSON_RECORD_UPPER.md#1-a-finite-comparison-for-one-strip). Moreover $H_B-H_{s-B}\le\log z(2B)-\log z(s)\le M$ by Jensen on $K_B/K_{s-B}$ at lag $B$. Thus $0\le d_v\le M/B$ for $2B\le v\le s-2B$. These estimates are for Perron normalization, including $\log z(s+2)\le\log z(s)$.

The unscaled Hellinger distance of $\beta,\alpha^*$ is at most $C_M/B$. Change each long kernel by one tick in succession, keeping the old normalizer first. After integrating unchanged variables the squared distance for a change is the integral of
$$
                (\sqrt{K_{l+1}}-\sqrt{K_l})^2 K_{m'}/z(s)
$$
with $l,m'\ge 2B$. This is $O_M(B^{-2})$ by [the scalar root estimate](WILSON_BRIDGE_GRADIENT.md#4-error-from-the-one-step-change-of-a-conditional-mean). Its proof applies with $B$ as the scale. On an interval of radius $B/4$ about $l$ the first three derivatives of $K_v$ in Hilbert–Schmidt norm are bounded by $C_M B^{-j}$ for derivative order $j$, using $2v-B\ge B$. Integrating the next derivative gives the same bound on the norm of the pointwise suprema through order two. The kernel at $m'$ has bounded Hilbert–Schmidt norm. This supplies the required scalar integral bounds and uses positivity only at integer powers. Renormalizing costs at most the root distance already spent, by the norm triangle inequality.

Thus the root distance of $\alpha,\alpha^*$ is at most $C\sqrt{M/B}$ for $B$ sufficiently large at fixed $M$. By antisymmetry of $G$ and Cauchy–Schwarz with the two square roots as in [the earlier (5)](WILSON_BRIDGE_GRADIENT.md#2-the-two-reversals),
$$
               |\mathbb E_\alpha G|^2
                          \le (C M/B)\mathbb E_\alpha G^2 .         \tag{4}
$$

## 3. Retaining the norm in the telescoping sum

Fix $j$ and reveal the external arc, the cut $z$ at $a+c-j$, then successive cuts from $x$ toward $X_{a+1}$. With target $f(X_{a+1},Z)$ the conditional means at $i+1$ and $i$ are respectively $V(y,z,Z)$ and $V_+(y',z,Z)$ where $V_+$ uses $A+1,C'$. Their squared increments sum over $i$ to at most $\mathbb E|f(X_{a+1},Z)|^2$. The mean squared difference between $V_+$ and $V$ on the earlier data is at most $C_M/B^2$ by [the conditional root comparison](WILSON_BRIDGE_GRADIENT.md#4-error-from-the-one-step-change-of-a-conditional-mean). Indeed the two candidate bridge laws differ in one gap $A$ versus $A+1$. Both use the same bounded test at fixed exterior. Compare the two normalized square roots and integrate the unchanged arc variables, including all of $Z$. This leaves exactly the root calculation of §2 with the one changed gap. The square bound is against the true earlier-data marginal, corresponding to $A+1$.

The error on the earlier data is orthogonal to the martingale increment. Averaging (4) over $i$, followed by Cauchy–Schwarz, bounds the mean absolute value of the first parenthesis in (2) by
$$
          C\sqrt{M/B}\left(\frac{\|f\|_*^2}{2B}
                                  +\frac{C_M}{B^2}\right)^{1/2}.
$$
For fixed $i$ use the reverse reveals from $w$, with $y$ at time $i$, target $f(X_a,Z)$ and the extra tick in the gap $C'$. This gives the same estimate for the second parenthesis averaged over $j$. The left side of (2) does not depend on either auxiliary index. Taking the joint average proves (1).

In particular taking $\|f\|_*\le1$ in (1) gives vanishing TV for a one-tick change uniformly for every marginal of the cut and its distant exterior. We will also use (1) with $f$ a product of an exterior observation and the change of a function under a one-site conditional projection.

