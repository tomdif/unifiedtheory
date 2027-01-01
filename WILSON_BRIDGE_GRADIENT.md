# Moving a time step on a periodic bridge

27 December 2026 (New York) · Proof for review · [Arc entropy GBR1153–55](../yang_mills_mass_gap/circle/plaquette_gap_20261211/physical/swarm/transfer/swap_arc.md) · [Previous overlap proof](WILSON_LAG_VARIANCE.md) · [Exact checks](WILSON_BRIDGE_GRADIENT_TESTS.md) · [Spectral test](WILSON_LAG_BALANCE.md)

## 1. A square root in the speed of a pair law

Let $Q$ be the transfer in Perron units as in [the one-lag calculation](WILSON_LAG_VARIANCE.md#1-a-single-thermal-law), $K_t$ the kernel of $Q^t$ at positive integer times and $z(t)=\operatorname{Tr}Q^t$. Use strictly positive continuous symmetric kernels over a compact cut space with a probability reference, or positive matrices. Write $\mu_l$ for the two-cut law at lag $l$ on the ordinary periodic ring of $s$ ticks. Its density is $K_l K_{s-l}/z(s)$, a pointwise product. Suppose
$$
       16\mid s,\qquad M\ge 1,\qquad
       \log z(s/4)\le M,\qquad \log z(s/64)\le B \quad (B\ge M) .
$$
The fractional time is a spectral power only. There is a constant $C_B$ independent of the mesh, the dimension and the other kernel data such that, for $s$ sufficiently large and $7s/32\le l\le s/4$ integral,
$$
  \sup_{|f|\le1} |\mu_l f-\mu_{l-1} f|
       \le \frac{2\sqrt{32M}}{s}\sqrt{\,64+C_B/s\,}.                \tag{1}
$$
In particular for $s$ sufficiently large **at fixed $B$** and $0\le u\le s/32$ integral,
$$
      \|\mu_{s/4}-\mu_{s/4-u}\|_{\rm TV}
                           \le 64\,u\sqrt{M}/s .                    \tag{2}
$$
Use TV equal to the supremum over events. We will allow $C_B$ exponential in $B$. In (2) the mesh is removed first at fixed physical geometry. There is no assertion of uniformity in $B$ of the mesh required.

The important change from interpolation between integer clocks is the square root on $M$. The mechanism is an entropy cost for reversing a single step, multiplied by the variance of **a single martingale increment**. An auxiliary estimate in §4 justifies using a common bridge function on both sides of the reversal.

## 2. The two reversals

Let $I$ be the integers between $5s/32$ and $3s/16$ inclusive, $|I|\ge s/32$ since $3s/16$ is integral. For any $i,j\in I$ put
$$
 a=l-i-1,\qquad b=s-l-j,\qquad T=a+b=s-i-j-1.
$$
All the lengths $a,b,i,j$ are at least $s/32-1$. Write $x$ for cut zero, and use the function
$$
 V(x,y,w)=\frac{1}{K_T(y,w)}
          \int K_a(y,z) f(x,z)K_b(z,w)\,dz .
$$
It has modulus at most one. Write $J_{r,t,v}$ for integration of this **same** function against
$$
       z(s)^{-1}K_r(x,y)K_t(x,w)K_v(y,w)\,dx\,dy\,dw
                  \quad(r+t+v=s).
$$
Then
$$
 \mu_l f-\mu_{l-1} f
    =(J_{i+1,j,T}-J_{i,j,T+1})
                 -(J_{i,j+1,T}-J_{i,j,T+1}).                      \tag{3}
$$
Indeed the first and third integrals locate the observed cut at $i+1+a=l$ and $i+a=l-1$. The other integral cancels exactly.

For the first difference on the right use the law
$$
   d\alpha=\frac{K_i(x,y')K_1(y',y)K_T(y,w)K_j(w,x)}{z(s)}
                                      \,dx\,dy'\,dy\,dw .
$$
The difference is $\mathbb E_\alpha[V(x,y,w)-V(x,y',w)]$. Call the increment $G$ and let $\alpha^*$ exchange $y,y'$. Define $F(v)=\mathbb E_{\mu_v}\log K_v$ and $d_v=F(v)-F(v+1)$. Use the following **longer-ring comparison**, with the order of $y,y'$ reversed:
$$
  d\beta=\frac{K_{i+1}(x,y)K_1(y,y')K_{T+1}(y',w)K_j(w,x)}
                   {z(s+2)}\,dx\,dy'\,dy\,dw .
$$
This is normalized. Put $Y(v)=\log z(v)$. The exact relative entropy is
$$
    D_{\rm KL}(\alpha\Vert\beta)
        = d_i+d_T+Y(s+2)-Y(s)\le34 M/s .                           \tag{4}
$$
Indeed, under $\alpha$ the four log kernels with indices $i,T,i+1,T+1$ are evaluated at precisely the corresponding lags. The two one-step terms cancel by symmetry. The normalization term is nonpositive in Perron units.

**Correction, 27 December.** The original version put $\alpha^*$ on the right of the divergence and omitted the normalization term. This was incorrect. For example, $\log K_i(x,y)$ under $\alpha$ is evaluated at lag $i+1$ and its mean need not be $F(i+1)$. The two extra ticks and the distance estimate below are needed. The earlier rational drift and variance tests did not test the entropy conversion. See the [regression and counterexample](WILSON_LONGER_RING.md).

By [GBR1153–55](../yang_mills_mass_gap/circle/plaquette_gap_20261211/physical/swarm/transfer/swap_arc.md#1-a-decreasing-convex-function-of-arc-length), $d_v$ is nonnegative and nonincreasing, and
$$
 F(s/8)-F(7s/8)\le \log z(s/4)-\log z(s)\le M .
$$
The switch from stationary to Perron kernels adds a constant to $F$ since every single cut has the same law. We have $d_i\le32M/s$ and $d_T\le2M/s$ because $i+1-s/8\ge s/32$, $T+1-s/8\ge s/2$ and both intervals end by $7s/8$. The endpoint estimate is Jensen applied to $K_{s/8}/K_{7s/8}$ under $\mu_{s/8}$. Monotonicity follows since, in stationary coordinates, each decrement is the sum of the conditional information $I(X_1;X_{v+1}\mid X_0)$ and a constant, by the bridge likelihood formula.

Write $H(p,q)=\|\sqrt p-\sqrt q\|_2$ for the root distance. We claim
$$
      H(\beta,\alpha^*)\le C_B/s .
$$
First use denominator $z(s)$ throughout. Increase the length $i$ in $\alpha^*$ by one, then increase $T$ by one. For each change the squared root difference factors into the squared root difference of the one changing kernel times the product of the other kernels, divided by $z(s)$. Integrating out the other points gives exactly
$$
    \frac1{z(s)}\int(\sqrt{K_{r+1}(a,b)}-\sqrt{K_r(a,b)})^2
                          K_m(a,b)\,da\,db ,
$$
where $(r,m)=(i,s-i)$ or $(T,s+1-T)$. This is $O_B(s^{-2})$ by the scalar argument in §4 applied to $g(v)=K_v K_m/z(s)$, a pointwise product. In (7) only two Hilbert–Schmidt factors are needed, both at long lengths. In particular no norm of the single **microscopic** step is needed. The two changes cost $O_B(1/s)$ by the triangle inequality. Renormalizing the resulting square root to unit norm costs at most that distance again by the reverse triangle inequality.

Since $H^2\le D_{\rm KL}$ for probability laws, for sufficiently large $s$ at fixed $B$,
$$
    H(\alpha,\alpha^*)\le \sqrt{34 M/s}+C_B/s\le\sqrt{40M/s}.
$$
Antisymmetry of $G$ and $(p-q)^2/(p+q)\le2(\sqrt p-\sqrt q)^2$ now give
$$
 \begin{aligned}
  |\mathbb E_\alpha G|^2
    &\le \tfrac14\!\int G^2(d\alpha+d\alpha^*)
                 \int\frac{(d\alpha-d\alpha^*)^2}{d\alpha+d\alpha^*}\\
    &\le \mathbb E_\alpha G^2\,H(\alpha,\alpha^*)^2
     \le (40M/s)\,\mathbb E_\alpha G^2 .
 \end{aligned}                                                     \tag{5}
$$
The second difference in (3) has the same bound with $w,w'$ exchanged on the other side of the ring and $d_j$ in place of $d_i$.

## 3. The increments telescope

Fix $j$. Under $\alpha$, $x,y',y,w$ are the cuts at $0,i,i+1,s-j$. For $f(X_0,X_l)$ expose the cuts from 0 through $i$, with $X_{s-j}$ already given. Let $M_i$ be its conditional mean. By the bridge law, $M_{i+1}=V(x,y,w)$, while $M_i=V_+(x,y',w)$ uses $a+1$ in place of $a$, including the changed normalizer. By orthogonality of the martingale increment,
$$
   \mathbb E_\alpha G^2
        =\mathbb E (M_{i+1}-M_i)^2+
          \mathbb E_\alpha |V_+(x,y',w)-V(x,y',w)|^2 .            \tag{6}
$$
The sum of the first terms over $i\in I$ is at most one. The second term is at most $C_B/s^2$ by §4. After averaging over $i$, the right side is at most $32/s+C_B/s^2$.

For the second difference in (3) fix $i$, expose cuts backwards from 0 with $X_i$ given, and take $f(X_0,X_{l-1})$ as target. At depth $j+1$ the conditional mean uses $V$ at $w=X_{s-j-1}$, since $(s-j-1)-(l-1)=b$. At depth $j$ it uses $b+1$ instead. Thus (6) and its averaged estimate hold in this direction too. Average (3) over both indices and apply (4)–(6) with Cauchy–Schwarz. Because $40\cdot32<32\cdot64$, this proves (1) with its original slack after increasing $C_B$, hence (2).

## 4. Error from the one-step change of a conditional mean

Here are details ensuring that this term is quadratic in the inverse mesh. With $a$ as above use the unnormalized densities on four cuts
$$
  g(v)=z(s)^{-1}K_i(x,y')K_v(y',z)K_b(z,w)K_j(w,x)
$$
at $v=a,a+1$. Their masses need not be equal. The law at $a+1$ has mass one. At nearby real $v$ use the Hilbert–Schmidt spectral series, allowing a signed kernel away from integers. On the interval $J=[a-s/100,a+s/100]$ we have
$$
 \int \sup_{v\in J}|g^{(k)}(v)|\le C_B s^{-k},
                                     \qquad k=0,1,2 .                \tag{7}
$$
The integral runs over all four cuts. To see this for the kernel factor at $v$, the $k$th derivative has squared Hilbert–Schmidt norm
$$
       \sum_{\lambda>0} |\log\lambda|^{2k}\lambda^{2v}
                        \le C_k s^{-2k} z(s/64)
$$
also for $k=3$, since $2v-s/64$ exceeds a fixed positive multiple of $s$. Its pointwise supremum has $L^2$ norm at most the norm at the left endpoint plus the integral of the norm of the next derivative. This follows by integrating in Hilbert–Schmidt norm and taking the resulting absolutely continuous representatives, with all integer values valid simultaneously almost everywhere. The other three kernels have bounded Hilbert–Schmidt norms by the earlier trace. Integrate their product against the supremum kernel by the trace bound by the product of the four Hilbert–Schmidt norms. This proves (7).

For a scalar function with the same integer positivity, write $p=g(a),q=g(a+1)$ and $H=\sup_J |g''|$. For every positive integer $m\le N=\lfloor s/100\rfloor$, evaluating at $a+m$ or $a-m$ in the decreasing direction gives
$$
           |g'(a)|\le p/m+mH/2 .
$$
If $H\ge p$ then $|q-p|\le 2H$, and $(q-p)^2/(q+p)\le 2H$. If $0\le H<p$ use $m=\lfloor\min(N,\sqrt{p/H})\rfloor$, with $m=N$ for $H=0$. This gives $|q-p|\le C(p/N+\sqrt{pH})$. Hence in both cases
$$
       \frac{(q-p)^2}{q+p}\le C(p/N^2+H).
$$
The zero case uses zero for the ratio. Thus $\int(\sqrt q-\sqrt p)^2\le C_B/s^2$ by (7), since the displayed ratio dominates the squared root difference.

For fixed $(x,y',w)$ let $p_*,q_*$ denote the two integrals in $z$. The absolute difference of conditional means of a function of modulus at most one is at most twice the $L^2(dz)$ distance between the normalized square roots. Multiplying that distance by $\sqrt{q_*}$ gives at most
$$
       \|\sqrt q-\sqrt p\|_2+|\sqrt{p_*}-\sqrt{q_*}|
                      \le 2\|\sqrt q-\sqrt p\|_2 .
$$
Squaring and integrating proves the estimate in (6). Interchange $a,b$ for the other direction. This proof only needs positivity at integer times. It does not use any estimate on the ratio of the one-step conditional densities uniformly in the endpoints.

## 5. Use and limitations

For the [Wilson cube application](WILSON_MEAN_CUBE_ENTROPY.md) choose the tested size above 64 times the rectangular reference scale. The bound at $s/64$ then follows on the common extraction at fixed size, allowing slack or rounding down. A direct test on one coarse lattice would require explicit control of $C_B/s$ in (1). When $B$ grows, the [earlier polynomial argument](WILSON_LAG_VARIANCE.md#2-the-two-pair-laws-overlap) may be preferable for that purpose. In neither argument has the covariance of a pair with its translate been bounded yet.
