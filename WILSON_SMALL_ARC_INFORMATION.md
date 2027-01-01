# Four cuts with exponentially small conditional information across the diameter

28 December 2026 · Proof for review · [Balanced thermal test](WILSON_LAG_BALANCE.md) · [Arc entropy](../yang_mills_mass_gap/circle/plaquette_gap_20261211/physical/transfer/../swarm/transfer/swap_arc.md) · [Update consequence](WILSON_CUT_UPDATE_SWAPS.md)

## 1. Statement

Use the ordinary positive symmetric transfer $Q$ in Perron units and the full periodic Wilson law at $s=P D_N$ ticks, $16\mid s$. Write $K_j$ for the kernel of $Q^j$, $z(j)$ for the trace, and $Y(j)=\log z(j)$. Time cuts $X_a$ are entire spatial fields. Only positivity, symmetry, composition and the trace series of [the bridge argument](WILSON_BRIDGE_GRADIENT.md) are needed here. Let $m=s/2$, $h=s/4$. Assume at the given bare coefficient
$$
       Y(s/4)\le B_0 P^2,\qquad
       Y(s/64)\le B_1 P^2,\qquad
       \sup_f\operatorname{Cov}\big(f(X_0,X_h),f(X_m,X_{m+h})\big)
                                      \le e^{-c_0 P},              \tag{1}
$$
with $B_1\ge B_0\ge1$, $0<c_0\le1$. Use spectral powers for the earliest trace, and symmetric real readings bounded by one, separately gauge invariant for Wilson. Take $P$ large and then the mesh sufficiently fine at fixed $P$. For the rough bounds one can use [the physical rectangle assumptions](WILSON_BULK_TRACE.md) at the same coefficient with slack.

There are constants $a_*>0,c>0$ independent of $P,N$ such that whenever $1\le u\le a_*D_N$, on the four cuts
$$
          A=X_0,\qquad B=X_u,\qquad C=X_m,\qquad D=X_{m+u}
$$
one has
$$
 \boxed{\displaystyle
        I(B;C\mid A,D)=I(A;D\mid B,C)
            = I(X_0;X_{m-u})-I(X_0;X_m)\ \le e^{-c P}.}           \tag{2}
$$
The other two cross informations $I(A;C\mid B,D)$ and $I(B;D\mid A,C)$ vanish exactly. In particular the assertion concerns the **effect of conditioning on the other two cuts**. We have yet to bound $I(X_0;X_m)$ itself. The positive width $a_*$ may have to be much smaller than a physical update radius.

## 2. Near equality of three normalized transfer kernels

Take $M=B_0P^2$ and the thermal probabilities $p_i=e^{-X_i^*}/z(s)$, with $X_i^*=-s\log\lambda_i$ for the positive eigenvalues of $Q$. By [the clipped comparison (3)](WILSON_LAG_BALANCE.md#3-an-absolute-moment-at-long-clocks), for some $0\le b\le1032M$ and $\alpha\ge1/(1024\sqrt M)$,
$$
        \mathbb E_p\min(1,\alpha^2(X^*-b)^2)
                      \le189 e^{-c_0P}.
$$
Indeed [the bridge motion estimate (2)](WILSON_BRIDGE_GRADIENT.md#1-a-square-root-in-the-speed-of-a-pair-law) ensures common mass at least $7/8$ for two lags differing by an even number of ticks of relative size between $1/(1024\sqrt M)$ and $1/(512\sqrt M)$. This is where the refinement at **fixed** $P$ is used. That lag difference is separate from $u$.

Let
$$
      L_v=e^{vb/s}K_{m+v}/\sqrt{z(s)},\qquad v=0,u,-u .
$$
These are Hilbert–Schmidt kernels, with $\|L_0\|_{\rm HS}=1$ and
$$
        \|L_v-L_0\|_{\rm HS}^2=
              \mathbb E_p\left|\exp[-(v/s)(X^*-b)]-1\right|^2.    \tag{3}
$$
For definiteness choose $0<a_*\le\min(1,c_0/(2^{16} B_0))$. On $X^*\le2048M$, $|(v/s)(X^*-b)|\le c_0P/32$. The square in (3) is bounded by
$$
        4 e^{c_0P/16}
          (1+1024^2 B_0 a_*^2)\min(1,\alpha^2(X^*-b)^2).
$$
Use the derivative for $\alpha|X^*-b|\le1$ and the two absolute values otherwise. For the remaining tail, $|v/s|\le1/16$ and $0\le b\le X^*$, so the square is at most $4e^{X^*/8}$. Since $\mathbb E_p e^{3X^*/4}=z(s/4)/z(s)\le e^M$, its integrated cost is at most $4 e^{M-1280 M}$. Hence
$$
          \|L_{\pm u}-L_0\|_{\rm HS}\le e^{-c_0 P/3}              \tag{4}
$$
at large $P$. We did not assume the centering energy $b$ to be small.

## 3. Conditional information

The joint law of two cuts at lag $m-u$ has density $L_{-u} L_u$ (pointwise product), and at lag $m$ it is $L_0^2$. Thus (4) bounds the $L^1$ difference by $3e^{-c_0P/3}$ by Cauchy–Schwarz. Both have the same one-cut marginal density $\rho(x)=K_s(x,x)/z(s)$.

Here are details ensuring that the entropy comparison does not depend on the number of links in a cut. Relative to $\rho\otimes\rho$ let the two densities be $p,q$. By positive semidefinite kernel Cauchy–Schwarz and monotonicity of the diagonal, each is at most $v(x)v(y)$ where $v(x)=K_{s/4}(x,x)/\rho(x)$ and $\mathbb E_\rho v=z(s/4)$. The factor $1/z(s)$ can be discarded. Hence the positive part of $\log p$ under its own law has second moment $O((1+M)^2)$ using $\Pr_\rho(\log v>r)\le\min(1,e^{M-r})$. The negative part has tail at most $e^{-r}$ at $r>0$. The same holds for $q$. On $p\ge q$ use
$$
     |p\log p-q\log q|\le(p-q)(1+|\log p|).
$$
Use the reversed inequality on the complement and apply Cauchy–Schwarz with $|p-q|\le p$ or $q$ on the respective regions. This bounds the difference of the mutual informations in (2) by
$C(1+M)e^{-c_0P/6}$.

Finally the four-cut density, up to $1/z(s)$, is
$$
          K_u(A,B) K_{m-u}(B,C) K_u(C,D) K_{m-u}(D,A).
$$
At fixed $A,D$ the conditional joint density of $B,C$ divided by the product of their conditional marginals is
$$
      \frac{K_{m-u}(B,C)K_{m+u}(A,D)}
           {K_m(B,D)K_m(A,C)} .
$$
This follows by integrating the two interior kernels in succession. Taking the expected log gives exactly the difference in (2), since the one-cut marginal terms and trace normalizations cancel. Translation through $m$ yields the other equality. For a diagonal pair the density already factors given the other two cuts. This proves all claims.

The [rank-one ring](WILSON_RANK_STEP_RING.md) illustrates why a comparison requiring fine time subdivisions cannot be replaced by a bound uniform in the number of ticks at one fixed discrete circumference.
