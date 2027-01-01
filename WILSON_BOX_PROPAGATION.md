# Exponential propagation from translated bounded cubes

27 December 2026 (New York) · Conditional proof for review · [Test](WILSON_LOCAL_CUBE_CRITERION.md) · [Weighted dissipation](WILSON_BOX_MULTIPLIERS.md) · [Removing the residual](WILSON_SMALL_BOX_TAIL.md)

## 1. The evolution on the original field

Assume (1) of [the local test](WILSON_LOCAL_CUBE_CRITERION.md) with $\gamma>\Gamma_n(s)$ for $s>0$ in [the multiplier estimate](WILSON_BOX_MULTIPLIERS.md#2-application-to-a-local-dissipation-inequality). Use $x=e^s$, $L$ the physical spacing, and $\lambda>0$ from its (5).

Take a real $|F|\le1$ in a fixed open cube of radius less than $L/40$ centered at positive time $L/4$ and zero spatial position. With $\Theta$ reflection at zero and any fixed $k\ge1$, use directly
$$
                    f=\Theta F,\qquad g=\tau_{kL}(F-\tau_{2L}F).
$$
Both are fine link readings. Their gradient supports are contained respectively in $\{|i|_\infty\le b\}$ and $\{|i-ke_0|_\infty\le b\}$ for an absolute $b$, for example $b=5$, for all sufficiently fine meshes. Include either link orientation after reflection. We use only first differences over an even integer physical displacement.

On the original measure let
$$
        I_M=\{-M,\ldots,M\}^4,\quad
        L_M=\sum_{i\in I_M}D_i,\quad
        S_t=\exp(-t L_M),\qquad T=\sqrt M .
$$
Keep all boxes in a grid extending $n+5$ index steps past $I_M$ and use only $M$ with this extended grid well inside the unwrapped torus. In particular $M\le P/(10L)$ suffices eventually. We will take $M$ to infinity sufficiently slowly in the ordered limits. No integer divisibility of $P$ by $L$ is needed.

If $v=f$ or $g$ and $|v|\le H$, write $h_t=S_t v$. It is the average of compositions of the $P_i$ at independent rate-one Poisson rings at active sites, in order of their occurrence. Thus $|h_t|\le H$. A single $P_i$ has no effect when its box misses the current link support. Otherwise the new link support lies inside the old support together with that box and its one-plaquette collar. A box meeting this enlarged part must be at maximum index distance at most one from $i$ for sufficiently fine meshes. Consequently $D_i h_t=0$ outside $J_M=\{-M-1,\ldots,M+1\}^4$.

At the inactive outer layer $J_M\setminus I_M$ one has, uniformly for $0\le t\le2T$,
$$
       \|D_i h_t\|_2\le H (2b+1)^4
                     \frac{(81 t)^m}{m!},\qquad m=M-k-b-1>0 .      \tag{1}
$$
Indeed reaching an outer box requires a succession of clock rings at adjacent or identical active sites, starting in the initial list, of length at least $m$. For $g$ use the full initial list around $ke_0$. Trace the rings that first enlarge the support backwards and then take the first $m$ steps of such a chronological path. There are at most $(2b+1)^4 81^m$ lists. Each prescribed list has expected count $t^m/m!$ by the Poisson factorial moments, even with repeated sites. The residual is zero if no path exists and has Hilbert norm at most $H$ for every realized composition. This proves (1).

## 2. Weight in both time directions

Put $E_s(h)=\sum_{i\in J_M}x^{2i_0}\|D_i h\|^2$. Differentiating gives
$$
       E_s'(h_t)=-2 Q_s(h_t)+
          2\sum_{i\in J_M,\ j\in J_M\setminus I_M}
                  x^{2i_0}\langle D_i h_t,D_j h_t\rangle ,
$$
where the prime denotes the time derivative along the evolution. The last term is smaller than any inverse power of $M$ by (1), since the number of pairs is polynomial, the largest weight at most $x^{2(M+1)}$ and $m! \ge (m/e)^m$.

In [the multiplier estimate (5)](WILSON_BOX_MULTIPLIERS.md#2-application-to-a-local-dissipation-inequality) the starts number $O_n((1+M)^4)$ with maximum weight at most $x^{2(M+n+1)}$. For the fixed $x,n,H$ take the larger error $\epsilon'$ for the two orientations there. Let $M$ increase slowly enough to have $\epsilon'\le e^{-(2s+2)M}$, as in [the time interval construction](WILSON_TILTED_DISSIPATION.md#3-finite-ends-and-the-order-of-limits). The resulting bound $E_s'(h_t)\le-2\lambda E_s(h_t)+O(M^{-4})$ also holds with $-s$ in place of $s$. Integration therefore gives
$$
 \begin{aligned}
       E_s(S_t f)+ E_{-s}(S_t f)&\le C_s e^{-2\lambda t}+O(M^{-4}),\\
       x^{2k} E_{-s}(S_t g)&\le C_s e^{-2\lambda t}+O_k(M^{-4})
                    \qquad(0\le t\le 2T).
 \end{aligned}
$$
The first constants are independent of $k$ because the initial spatial and temporal support sizes are bounded, and we offset the time weight for $g$.

The product of the two square-root weights in the right directions equals $x^k$ at every site. Hence
$$
 \begin{aligned}
   |\langle f-S_{2T}f,g\rangle|
      &\le 2\int_0^T \sum_{i\in I_M}
                     |\langle D_i S_t f,D_i S_t g\rangle|\,dt\\
      &\le C_s x^{-k}/\lambda + o_k(1) .                            \tag{2}
 \end{aligned}
$$
We used the self-adjoint heat on the same true fine law for both readings.

## 3. The remaining term

The reading $H_*=S_{2T}f$ is bounded by one. Both weights at $2T$ give $\sum_{i\in J_M}\|D_i H_*\|^2=o(1)$. Every physical cube of radius $L/8$ meeting the support of $H_*$ is contained in a box of $J_M$. Indeed round its center in all four coordinates to the nearest multiple of $L$. This costs at most $L/2$ in maximum distance, and the support is inside the active boxes enlarged by one plaquette. The rounded index lies in $J_M$ for fine meshes. For a cube missing the support the omission error is zero. For a cube contained in $B_i$, the best mean square prediction error using that cube's exterior is at most $\|D_i H_*\|^2$.

Consequently [the fixed-box theorem](WILSON_SMALL_BOX_TAIL.md) applies with radius $L/8$ and displacement $2L$. The support of $F$ was chosen smaller than $L/32$. It follows that $\overline{\lim}\,|\mathbb E H_* g|=0$ at each fixed $k$. Combining this with (2) gives the claimed local correlation difference estimate. No uniform rate for the fixed-box theorem enters this implication.
