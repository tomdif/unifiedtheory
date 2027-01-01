# Choosing a folded clock from the preceding pressure drop

28 December 2026 · Conditional argument · [Stationary bound](WILSON_STATIONARY_REFLECTION_FLOOR.md) · [Long-time thermal bound](WILSON_THERMAL_ROW_CONCENTRATION.md) · [Application](WILSON_INVARIANT_PRESSURE_RETURN.md)

## 1. A finite recursion

Use the symmetric real Wilson extraction, common planar subtraction and $h$ of [the two readings](WILSON_TWO_LENGTH_FOLD.md#2-two-readings-with-different-restrictions). Thus $K(t,s)$ here is the neutral **partition** at spatial aspect $s$ and clock $t$ closed by site reflection $R_y$, with bulk and planar subtraction. Its ordinary vacuum contributes $e^{t h(s)}$. Use simultaneous limits on further subsequences as needed. Let $G_I(s)$ be the liminf gap on neutral, translation-invariant states even under each coordinate site reflection and exchange of the short axes, above the ordinary Perron vector.

Take rational points $s_i=U+i\Delta$, $i=0,\ldots,N$, with $\Delta=U/N,\ N\ge2$. Use all dyadic clocks $t$ from $t_-$ to $t_+$ inclusive, both endpoints powers of two. Suppose $L\ge1$ and at each such clock
$$
  G_I(2t)\ge Q,\quad h(2t)\le Q/4,\qquad
  |\log K(t,s_i)-t h(s_i)|\le L\quad(0\le i\le N).                \tag{1}
$$
Let $d_i=h(s_i)-h(s_{i+1})\ge0$. Assume
$$
                 Q\Delta\ge 1024 L,\qquad
                 t_- d_0\le Q\Delta/32.                           \tag{2}
$$
Then
$$
   \boxed{\displaystyle h(2U)\le 2N
       \left(2^{1-N}d_0+8L/t_+\right).}                            \tag{3}
$$
No gap is imposed on the other exchange parity.

## 2. The step

Fix $1\le i<N$. By convexity $d_{i-1}\le d_0$. Take the largest available clock with $t d_{i-1}\le Q\Delta/32$. This choice uses only the stated finite list. For it use the [positive folded reading](WILSON_EXCHANGE_CLOCKS.md#3-keeping-a-single-additional-folded-level) in the variable $s$ at spatial length $2t$. Denote the parts even and odd under the short-axis exchange by $K_+, K_-$. We have
$$
       0\le K_-\le K_+,\qquad
       K_+(t,s)=a_t e^{s h(2t)/2}+E_+(t,s),\quad a_t,E_+\ge0.
$$
Indeed the projection to each exchange parity is a squared endpoint coefficient. Their difference is a mixed endpoint pairing of nonnegative measures with a nonnegative kernel, also after the center average. Only the even endpoints require an energy estimate. The folded endpoints there are neutral, translation invariant and even under the three site reflections. These facts use all the seam removals in the [two readings](WILSON_TWO_LENGTH_FOLD.md#2-two-readings-with-different-restrictions).

The even excited exponents in the $s$ reading are at most $-Q/4$, since they are $(h(2t)-E)/2$ and on fine lattices one can use a gap $>3Q/4$ with slack. Equivalently apply the estimate at finite mesh from $s_{i-1}$ to $s_i$ and take the limit with the real leading exponents. The leading coefficients are bounded by the full positive sum at the earlier point. Hence
$$
 \frac{E_+(t,s_i)}{K(t,s_i)}
    \le e^{-Q\Delta/4}\frac{K(t,s_{i-1})}{K(t,s_i)}
    \le e^{-Q\Delta/4+t d_{i-1}+2L}\le 1/6.
$$
In particular the even vacuum term at $s_i$ is at least $K(t,s_i)/3$. It increases weakly with $s$, and $K$ dominates that term at $s_{i+1}$. Therefore
$$
         K(t,s_i)\le3 K(t,s_{i+1}),\qquad t d_i\le2L+\log 3<4L.
$$
If the next clock is available then $2t d_{i-1}>Q\Delta/32$, so $d_i\le d_{i-1}/2$ by (2). At the last clock $d_i\le4L/t_+$. These imply $d_i\le d_{i-1}/2+4L/t_+$ in either case. Iterating bounds $d_{N-1}$ by the parentheses in (3). Finally $s h(s)$ is nonincreasing, so $(2U-\Delta)d_{N-1}\ge\Delta h(2U)$. This proves (3).

The step tolerates a large absolute error in log partition units, at the cost of a larger mesh $\Delta$ of spatial lengths. A constant error allows $N$ proportional to $QU$. There is no division by the possibly tiny vacuum coefficient of a folded endpoint.

