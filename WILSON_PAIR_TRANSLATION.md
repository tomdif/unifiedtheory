# Time translation on an antipodal pair of cuts

27 December 2026 (New York) · Proof for review · [Companion GBR1424–29](../yang_mills_mass_gap/circle/plaquette_gap_20261211/physical/swarm/transfer/paired_closure.md) · [Grid generating function](WILSON_EXTERIOR_MEMORY.md) · [One reference](WILSON_UNIFORM_BULK_LIMIT.md)

## 1. Result

We supply a derivation of the translation estimate stated as GBR1425 in the companion note, with a fixed-spacing overlap estimate that avoids a small loss in the exponent. The copy comparison of that note is important. Use the ordinary four-dimensional $SU(2)$ Wilson cube, physical side $P$, $D$ ticks per unit, $PD$ divisible by four. Assume the one-reference and analytic displacement inputs of [the grid estimate §2](WILSON_EXTERIOR_MEMORY.md#2-a-weighted-four-dimensional-generating-function). No exterior area estimate is needed.

Let $X_s$ be the full cut of spatial links at physical time $s$. With $b=P/2$ write
$$
      Z_s=(X_s,X_{s+b}),\qquad
      Q_t f(Z_0)=\mathbb E[f(Z_t)\mid Z_0],\qquad v_F(Z_0)=\mathbb E[F\mid Z_0].
$$
Use an integer $t>0$. The operator $Q_t$ is a self-adjoint Markov contraction by reflection and stationarity. There is no assumed semigroup law on its whole space. For bounded fine readings supported strictly inside the positive half, reflection conditional on $Z_0$ gives
$$
          \langle v_F,v_G\rangle=\mathbb E[(\Theta F)G].            \tag{1}
$$
The interiors of the two halves are independent given both cuts, with reflected laws. The placement and the reflected adjoint refer to **the same** original field.

For $|F|\le1$ supported in a fixed box of space radius $w$ at times between zero and $w$, uniformly over readings that may depend on the cutoffs, we obtain
$$
   \boxed{\displaystyle
    \limsup_D\sup_F\|Q_t v_F-v_{\tau_t F}\|_2^2
                  \le C_{w,t} P^{-1/2}.}                          \tag{2}
$$
It suffices that $w$ is a fixed integer containing the box with slack. With the additional [rectangular comparison](WILSON_BULK_TRACE.md#1-normalization-and-main-estimate) the power improves to $P^{-1}$ on the corresponding extraction. Only convergence to zero is needed for the [frequency application](WILSON_PAIR_FREQUENCY_TEST.md).

## 2. A conditional overlap bound at fixed spatial spacing

Use $L$ sites on one layer of the grid of [the generating function](WILSON_EXTERIOR_MEMORY.md#2-a-weighted-four-dimensional-generating-function), $c_w P^3\le L\le C_w P^3$. Put $C=Z_0$. Let $V_i$ be bounded real readings, of absolute value at most one, in the indicated translated boxes, and $V_i'$ their reflections. Given $C$, the two vectors $V,V'$ are independent copies. Write $S_i=V_i V_i'$ and $S=\sum_i S_i$. For any other observation $W$ we have
$$
 \begin{split}
   &\limsup_D\frac1L\sum_i
       \mathbb E\big|\mathbb E[V_i\mid C,W]-\mathbb E[V_i\mid C]\big|^2\\
   &\qquad\le C_w\left(P^{-\beta/4}+
              \sqrt{\frac{1+\limsup_D I(V;W\mid C)}{P^3}}\right),
       \qquad \beta=8(31/32)^4>7 .                                 \tag{3}
 \end{split}
$$
Here $L$ can be chosen independent of the mesh at fixed $P$.

To prove this choose a fixed positive even physical step $a>2w+2$. Put
$$
          S^\pm=\sum_{j=1}^{8}(-1)^{j+1}{8\choose j}\tau_{\pm ja}S.
$$
For large $P$ these two sums lie in opposite open halves. For the two eighth differences $S-S^\pm$, the weighted grid proof gives, uniformly at small real $z$,
$$
    \log\mathbb E e^{z(S-S^\pm)}
          \le C_w L(z^2+|z|P^{-\beta/4})+o_D(1).                 \tag{4}
$$
Here are the parameter choices. Use the dyadic truncation $R$ between $P^{1/4}/2$ and $P^{1/4}$ and a sufficiently large fixed base spacing depending on $a,w$. The proof of the [singleton displacement estimate (4)](WILSON_VOLUME_PRODUCT_COUNTS.md#2-the-size-of-a-repeated-singleton) applies to step $a$ by replacing the fixed displacement and the fixed Cauchy constants, since the step is independent of the geometry. Equivalently expand $(1-\tau_a)^8=(1-\tau_2)^8(1+\tau_2+\cdots+\tau_{a-2})^8$ and apply the weighted estimate with Hölder to the finitely many translated sums. For negative steps translate a positive difference back by $8a$. The singleton cost beyond the power at scale $r\le R$ is bounded by $\exp(C_w(1+P^3)r^4/P^4)$, uniformly bounded for this choice. The number of cells on a side is comparable to $P$ and much larger than $R$, leaving the required empty rows. Every comparison with the fine spacing is made at fixed $P$ including its $R$. The connected tree sum in the grid proof has constants independent of $R,L$. This proves (4).

We include the copy argument to clarify which conditional law is being estimated. Take a second independent cube conditional on $C$, using tildes. Conditional Jensen bounds the exponential moment of $S-\mathbb E[S\mid C]$ by that of $S-\widetilde S$. Split the latter difference as
$$
         (S-S^+)+(S^+-\widetilde S^-)+(\widetilde S^--\widetilde S).
$$
The middle term has the law of $S^+-S^-$ by conditional independence. Hölder on the three terms and Cauchy–Schwarz on this middle difference of differences give (4) for $S-\mathbb E[S\mid C]$ with a changed constant and reduced fixed radius.

Change the joint law of $C,V,V'$ by retaining the law of $C,W$ and drawing both vectors independently given these, with the actual conditional law of $V\mid C,W$. Then discard $W$. The two marginals given $C$ are unchanged. The relative entropy cost is therefore the new conditional mutual information between the two vectors, at most the original $I(V;W\mid C)$ by data processing. The mean of $S-\mathbb E_{\rm original}[S\mid C]$ under the changed law is exactly the sum on the left of (3) before division and the limit. Apply relative entropy against the centered exponential bound with positive $z$, divide by $Lz$ and optimize, using the trivial bound if the optimizer exceeds the fixed radius. This proves (3).

## 3. How much conditioning can the other cut add?

Here use tick units, $s=PD$, and let $K$ be the ordinary transfer divided by its Perron root. Put $Y(u)=\log\operatorname{Tr}K^u$ at fixed spatial side and
$$
       H_j=\mathbb E\log K^j(X_0,X_{j/D}),\qquad 1\le j\le s .
$$
The densities are strictly positive, continuous and bounded above and below at fixed geometry. One has
$$
            0\le H_j-H_s\le Y(j)-Y(s).                            \tag{5}
$$
For the first inequality with $j<s$ use the two-cut density
$K^j(x,y)K^{s-j}(y,x)e^{-Y(s)}$ and compare to the subprobability $\sqrt{\pi(x)\pi(y)} K^{s-j}(y,x)$, where $\pi(x)=K^s(x,x)e^{-Y(s)}$. Its mass is at most one by contraction. Relative entropy gives the claimed difference. For the upper bound, kernel Cauchy–Schwarz for the positive operator bounds $K^j(x,y)$ by the geometric mean of its two diagonal values. Use relative entropy of $\pi$ against the normalized diagonal of $K^j$.

The sequence $H_j$ is convex by the [conditional information identity D251](../yang_mills_mass_gap/circle/plaquette_gap_20261211/physical/thermo/loss.md#1-exact-formulas-on-the-actual-ring), also at its last interior index. Thus it decreases to $H_s$. For $r$ near $s/2$ and $u,v>0$ with $r+u+v<s$, the information between two cuts at distance $r$ in a bridge with outer margins $v,u$ obeys
$$
 \begin{split}
    H_r-H_{r+u}-H_{r+v}+H_{r+u+v}
                 &\le H_r-H_{r+u}\\
                 &\le \frac{u}{r-m}\,(H_m-H_r)
                  \le \frac{u}{r-m}Y(m),\qquad m=\lfloor s/4\rfloor .
 \end{split}                                                       \tag{6}
$$
The convexity here concerns the means of the log kernels. It requires no sign condition on third differences.

Take $C=Z_t$ now and use the translated readings $V_i=\tau_t F_i$ in (3), with the origin of that estimate shifted to $t$. The extra conditioning $W=Z_0$ has one cut $X_0$ in the opposite half, which can be dropped given $C$, even in the presence of $X_b$. The conditional information about $V$ from $X_b$ is at most that about $X_{t+w}$ by the bridge Markov property. Apply (6) with
$$
          r=s/2-(t+w)D,\qquad u=tD,\qquad v=wD .
$$
The [one-reference inequality](WILSON_UNIFORM_BULK_LIMIT.md#1-a-lattice-inequality-with-no-smallness-hypothesis) gives $Y(m)=O(P^3)$ in upper mesh limit, or $O(P^2)$ under the additional rectangular hypotheses by [the thermal trace estimate](WILSON_BULK_TRACE.md#1-normalization-and-main-estimate). Thus $I(V;W\mid C)$ costs at most $C_{t,w}P^2$ or $C_{t,w}P$ respectively. Using actual spatial translates makes the summands in (3) identical. Finally
$$
  v_{\tau_t F}-Q_t v_F
   =\mathbb E\left[
         \mathbb E[\tau_t F\mid Z_t,Z_0]-\mathbb E[\tau_t F\mid Z_t]
                          \,\middle|\, Z_0\right].
$$
Conditional Jensen proves (2). Complex readings are covered by splitting into real and imaginary parts.

## 4. Consequence for polynomials

For each **fixed** $j\ge0$, telescoping (2) on the finitely many translated boxes gives
$$
    \limsup_P\limsup_D\sup_F
                \|Q_t^j v_F-v_{\tau_{jt} F}\|_2=0 .
$$
With (1), every fixed polynomial of the original physical translation in local reflected pairings can be replaced by the same polynomial of $Q_t$ in the cut space, in this ordered sense. The errors are uniform in the bounded readings. The statement allows a new polynomial after these limits. No bound uniform in polynomial degree, or closure on the entire cut Hilbert space, follows.

