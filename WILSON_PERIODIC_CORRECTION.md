# A finite Wilson step near the Hamiltonian logarithm

29 December 2026 · Proof for review · [Averaged generator](WILSON_AVERAGED_CLOCK.md) · [Spatial solution](WILSON_SPIN_RESOLVENT.md) · [Results and checks](WILSON_HAMILTONIAN_TRANSFER.md)

## 1. A norm test

Use the [unequal coupling transfer](WILSON_CLOCK_SPIN_FLOW.md#1-a-closed-scalar-test) on spatial cubes of period at least six. Put $s=d/b$ and use the averaged generator and bounds $A,\tau,\alpha,H,P,J$ of [the comparison](WILSON_AVERAGED_CLOCK.md#1-an-exact-semigroup-on-a-fixed-interval), on $0\le t\le\tau=1/b$. Use the Hamiltonian solution $f_0$ and its bounds $d_0,S,Z_0,Z_1$ in [§3 there](WILSON_AVERAGED_CLOCK.md#3-controlling-the-largest-spin-without-a-cutoff). Write
$$
              w=S+12d_0/b,\qquad
          R_0=\frac{Z_1+3Z_0}{8b}+\frac{Z_0S}{b}+\frac{12d_0 H}b .
$$
If $r>0$ satisfies
$$
 \boxed{\displaystyle
    P'(w+r)<\alpha,\qquad R_0+P(w+r)-H S^2/6<\alpha r,}             \tag{1}
$$
then for $0\le d\le d_0$ the actual gauge-invariant transfer gap satisfies
$$
               b\gamma\ge12(\alpha-P'(w+r)).                      \tag{2}
$$
Here and throughout $b\ge6$. No approximating time-step limit is taken to apply (1).

## 2. A periodic unknown after removing the jump

Use centered logarithms and the projection $Q$ removing the spatial Haar constant. Work in the complete space with time factor and norm $\widehat S$ of [the comparison §1](WILSON_AVERAGED_CLOCK.md#1-an-exact-semigroup-on-a-fixed-interval). Concretely there is a projective tensor norm in each labeling, including one scalar factor in $C([0,\tau])$ with the supremum norm. Sum with weight $W/M$. Restrict to the spatial symmetries of $V$. Define
$$
         y(t)=f_0+\sigma(t)V,\qquad \sigma(t)=d(\tau/2-t).
$$
The time endpoints satisfy $y(0)-y(\tau)=sV$ and $\widehat S(y)\le w$. Look for a periodic centered correction $z$ so that $f=y+z$ obeys $\dot f=-Af+QN(f)$. Its fixed point map is
$$
        z\ \longmapsto\ (\partial_t+A)_{\rm per}^{-1}
                       [-Ay+dV+QN(y+z)].                           \tag{3}
$$
The right side inside the brackets is centered. On a nonconstant list the inverse integrates against $e^{-A(\mathbf n)[t-v]_\tau}/(1-e^{-\tau A(\mathbf n)})$ where $[t-v]_\tau$ is elapsed forward time in $[0,\tau)$. Its integral is $1/A(\mathbf n)$, so its norm from $\widehat A/M$ to $\widehat S$ is at most $1/\alpha$ by (2) of the comparison. This uses the scalar time factor separately on each summand with fixed vertex tensors. The input need not agree at the two ends. The periodic output is continuous with one-sided derivatives there.

To estimate the bracket at $z=0$, (8) of the comparison contributes at most $(Z_1+3Z_0)/(8b)+Z_0 S/b+J(S)$ in $\widehat A/M$. The linear cost of $A\sigma V$ is at most $12d_0 H/b$ since each square has $C=12$ and $A_*(V)\le2M$. On the ball $\widehat S(z)\le r$, the change from $N(f_0)$ to $N(y+z)$ costs at most $P(w+r)-P(S)$ by the multilinear expansion with the correction separated. Adding gives exactly the second left side in (1) as an upper bound. Differences of map inputs cost at most $P'(w+r)$ times the $\widehat S$ difference in the bracket norm. Hence (1) makes (3) a contraction on its ball. It preserves reality and has a real fixed point there.

## 3. Identifying the exact Perron solution

The inverse in (3) also gives summability with weight $A(\mathbf n)$, using the same time norm calculation with bound one. For $f_0$ use (7) of the comparison. Thus $Af$ and $\dot f$ sum in $\widehat A$, up to the scalar component and with one-sided derivatives at the endpoints. In particular the equation holds for continuous functions of the field. Here are the domain details for exponentiating.

The averaged scalar rate is nonnegative, increasing and concave as a function of the single-link Casimir $c$, and zero at $c=0$. This follows from the derivative formula (4) of [the Bessel construction](WILSON_BESSEL_CLOCK.md#3-uniform-bounds-on-the-scalar-clock) at equal indices. Increasing the index increases the logarithmic derivative there and decreases the positive integral. For a product of $k$ networks, the output Casimir at each link is at most $k$ times the sum of the input Casimirs there. Concavity and subadditivity therefore bound the output rate by $k$ times the sum of input rates. With the ordinary network multiplication bound, this proves summability of the exponential with the extra rate, using its factorials. It also proves continuity of exponentiation in the joint norm with weights $1+A(\mathbf n)$ on bounded sets. Approximate $f$ by finite label sums in this norm, which also controls the $W$ cost. The smooth-input identity of [the comparison](WILSON_AVERAGED_CLOCK.md#1-an-exact-semigroup-on-a-fixed-interval) now extends by continuity. This avoids a smallness requirement on the unweighted logarithm of the whole spatial volume.

Subtracting a time-dependent constant was the only projection in the equation. Explicitly set $c(0)=0$ and $c'(t)=(I-Q)N(f(t))$. Then
$$
       \frac d{dt}\exp(f(t)+c(t))=-A\exp(f(t)+c(t)).
$$
Solving on each labeling gives the exact spatial transfer
$$
       K_b e^{f(0)}=e^{f(\tau)+c(\tau)},\qquad
              e^{sV}K_b e^{f(0)}=e^{c(\tau)} e^{f(0)} .
$$
The solution is strictly positive on a compact space, and is therefore the Perron vector for the positive kernel. Once identified it is smooth by the actual eigen-equation. No spectral convergence in the spatial volume was used.

## 4. Ratio of eigenvectors

For any positive eigenvalue below the Perron eigenvalue use [the ratio (5)](WILSON_CLOCK_SPIN_FLOW.md#2-the-exact-equations-and-the-norms) with $e^{-tA}$ throughout in place of $K_{1/t}$. The endpoints are unchanged by exact equality at $t=\tau$. The numerator and positive denominator are smooth in the field uniformly on this time interval at each fixed volume, by contraction of the spectral multipliers on every Sobolev order. The actual denominator has log $f(t)+c(t)$ by §3. Therefore the same coefficient estimate on $\dot v=-A v+N'(f)v$ gives
$$
   D^+ A_*(v)\le[-\alpha+P'(w+r)]\|v\|_W
                              \le-12(\alpha-P'(w+r))A_*(v).
$$
Integration gives (2) by cancellation of the nonconstant norm at the period boundary. The [separate square estimate](WILSON_HAMILTONIAN_TRANSFER.md#3-recovering-the-hamiltonian-lower-bounds) will improve the limiting constant.
