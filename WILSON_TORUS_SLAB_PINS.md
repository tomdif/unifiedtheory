# What near invariance leaves after revealing slab links

28 December 2026 · Conditional proof for review · [Periodic variance](WILSON_TORUS_RESAMPLING.md) · [Hidden record](WILSON_GUARD_RECOVERY.md) · [Applications](WILSON_SLAB_PATCH_CRITERION.md)

## 1. The probability space

Use the inputs of [the torus estimate](WILSON_TORUS_RESAMPLING.md), including the [actual forward kernels](../yang_mills_mass_gap/circle/plaquette_gap_20261211/physical/transfer/../history.md#2-how-the-four-observations-can-be-sampled). Fix a positive integer physical spacing $L$ and put
$$
   a=L/8,\qquad \delta=L/100,\qquad r=3L/4,\qquad
   B_i^+=Q_{r+2\delta}(Li),\qquad
   i\in\mathcal I=(\mathbb Z/(P/L)\mathbb Z)^4.
$$
Take $P$ a sufficiently large admissible multiple of $16L$. Fix a sufficiently high **constant** level $k$ and take $N>k$. Let $\mathcal Z_i$, $k\le i\le N$, denote the record consisting of $U_i$ and every output field and tag in its forward history down to and including $Y=U_k$. Thus $\mathcal Z_N$ has the original Wilson field and the entire retained history. No inverse variables are appended. Use starting points and coarse anchors as locations. We use these facts about this history.

1. Its density is the product of the Wilson terms and normalized local conditional factors against product reference measures. Site and edge tags, which may have zero weights, occur just once each. Every factor has physical diameter less than $\delta$. The record can also be generated from $U_N$ and independent, located uniforms with total forward read radius less than $\delta$. These facts follow from [the local factorization](WILSON_GUARD_RECOVERY.md#2-an-exact-separator-before-marginalization) since the sum of the step radii is bounded by $\sum_{i>k}C(1+\log b_i)^q/D_{i-1}$, tending to zero with $k$.
2. Given the input and tags of the step producing $Y$, the links of $Y$ have independent densities $p_j(v)$ bounded between $M^{-1}$ and $M$ against probability Haar, with $M$ independent of $P,N$. This is the [last noise bound C782](../yang_mills_mass_gap/circle/plaquette_gap_20261211/physical/transfer/../swarm/crossover/orbit_coarse.md#1-locality-in-an-averaged-sense) at fixed $k$. Each $p_j(v)$ reads only those input and tag variables within $\delta$ of $j$.

For a deterministic set $J$ of $Y$ links write
$$
 V_Z^J(S,f)=\mathbb E\operatorname{Var}(f\mid Z\text{ off }S,Y_J),
 \quad D_i f=f-\mathbb E[f\mid\mathcal Z_N\text{ off }B_i^+,Y_J],
 \quad K_J=\sum_{i\in\mathcal I}D_i.
$$
Thus $Y_J$ is always held fixed during changes, even on the inside. All energies average over its true distribution. The operators use the full joint record.

## 2. A bound for any subset

For any $\epsilon>0$, real $|f|\le1$ on $\mathcal Z_N$, and $t\ge1$, we claim
$$
 \boxed{\displaystyle
   \mathbb E\operatorname{Var}(f\mid Y_J)
       \le \exp[C(P^3+|J|+t)^{1+\epsilon}]\langle f,K_J f\rangle
                                            +e^{-t}.}             \tag{1}
$$
Neither a conditional posterior expansion for each fixed pin value nor a positive density lower bound on tag choices is needed.

First delete the last outputs indexed by $J$ and replace them by independent Haar variables $y$. Keep all other variables, including the tags used at those links. Write $\rho$ for the resulting law. The density of the true law against $\rho$ is exactly
$$
             \prod_{j\in J}p_j(y_j)\in[M^{-|J|},M^{|J|}].
$$
There are no factors from later uses of these outputs. Thus either law's averaged conditional variance, for any fixed observation, is at most $M^{|J|}$ times the other's. Use the infimum over measurable predictors of squared loss. The same argument works when predicting from $y$ alone.

Under $\rho$ pull $f$ back to $F_y(U_N,\omega)$ by the forward generator with independent uniforms $\omega$ (unused uniforms can be retained). For every $x\in G$ in the torus estimate choose a nearest $Li$, so
$$
 Q_{a+\delta}(x)\subset B_i^+,\qquad
                    a+\delta+L/2<r+2\delta .
$$
All record entries outside $B_i^+$ are computed from $y$ and inputs off $Q_a(x)$. The best predictor from these inputs has no greater squared loss than the one from the corresponding exterior record with $y$ known. This also holds when only one of the two input lists, field or uniforms, has its $Q_a(x)$ part hidden.

Write $H_y=\int F_y\,d\omega$. The $Q_a(x)$ energy of $H_y$ under the Wilson law, averaged over $y$, is at most the $\rho$ energy of $f$ on $B_i^+$ with $y$ known. Indeed conditionally average the preceding field predictor over all uniforms and use Jensen. The part with squared norm $\mathbb E_\rho |F_y-H_y|^2$ costs at most the sum over $x$ of the same bounds. To see this, partition the uniforms by nearest $x$ and apply product variance at fixed $U_N,y$ to these independent groups. The group at $x$ lies in $Q_a(x)$, so its energy is at most the energy hiding that whole sublist of uniforms.

Now apply [the torus estimate (1)](WILSON_TORUS_RESAMPLING.md) to each $H_y$ at $t'=t+|J|\log M$. The number of $x$ assigned to any one $Li$ has a constant bound. Add the two parts of the variance given $y$ and compare the laws in both directions. The error is at most $M^{|J|}e^{-t'}=e^{-t}$ and the coefficient, including $M^{2|J|}$, fits (1).

## 3. A residual usable at one period

If $J$ belongs to a slab of thickness $C_0\log(2P)$ at level $k$, then $|J|\le C_1P^3\log(2P)$. In particular for **every** fixed $\sigma>0$, for sufficiently large $P$, uniformly over all these sets,
$$
 \langle f,K_J f\rangle\le e^{-P^{3+\sigma}}
       \quad\Longrightarrow\quad
           \mathbb E\operatorname{Var}(f\mid Y_J)\le 2e^{-P}.
                                                                    \tag{2}
$$
Use $t=P$ and $0<\epsilon<\sigma/3$ in (1). The same argument allows $P$ in the two error exponents on the right and in $t$ to be replaced by $P^3$. The coefficient required to use (2) is still large. The next argument will run heat for a polynomial time to reach this energy, with an absolute error paid in the local hypothesis.
