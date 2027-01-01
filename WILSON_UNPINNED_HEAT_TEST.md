# A weak heat bath bound with a polynomial error on one physical cube

28 December 2026 · Conditional consequence for review · [Two pairings](WILSON_QUARTER_TURN_TEST.md) · [Heat propagation](WILSON_HEAT_PROPAGATION.md) · [Fixed resolution](WILSON_FIXED_LEVEL_HEAT.md)

## 1. Slabs or four-dimensional cubes

Assume the setting of [the quarter-turn criterion](WILSON_QUARTER_TURN_TEST.md#1-the-two-tests). In particular $s=P D_N$ is the fine period and the log trace at $s/4$ is at most $B_0P^2$. Use the **original** Wilson law on that period. Choose $d=1$ or $4$, counting the time coordinate first, and set
$$
    R=3^d-1,\quad \ell=\log(2P),\quad
    4096\sqrt R\,\ell\le q\le P,\quad
    w=P/q,\qquad C_q=\frac{q^2}{2^{23} R\,\ell^2}.                   \tag{1}
$$
Take $q$ integral and fixed as the fine mesh vanishes. Center regions $B_i$ at $wi$, $i\in(\mathbb Z/q\mathbb Z)^d$, using circular maximum distance in those $d$ directions and physical radius $.77w$. Include all other directions and all links whose starting sites are in the region. Thus $d=1$ gives full time slabs. For any law on links write
$$
       V(B,f)=\mathbb E\operatorname{Var}(f\mid\text{all links off } B).
$$
The following estimate on arbitrary real $|f|\le1$ suffices,
$$
       \boxed{\displaystyle
         \operatorname{Var}(f)\le C_q\sum_i V(B_i,f)+P^{-130}.}       \tag{2}
$$
With the prescribed common-coefficient family and ordered limits it implies a selected physical gap at least $1/(60P)$. This estimate is open. In particular for fixed physical width $w$ it asks for a coefficient of order $P^2/\log^2 P$ with the indicated small constant, allowing the coefficient to grow almost quadratically. At the lower end of the range of $q$ one may instead try a fixed coefficient with $O(\log P)$ long time slabs. Neither choice follows from a variance bound with a cost exponential in the spatial area.

## 2. Heat estimates

Let $D_i$ be one minus the conditional expectation for $B_i$, $K=\sum_iD_i$, $S_t=e^{-tK}$. Configuration heat time $t$ is auxiliary. The semigroup preserves constants, expectations and the unit ball of bounded readings by its Poisson expansion. Differentiating the variance and applying (2) gives
$$
            \operatorname{Var}(S_{t/2}f)
                  \le e^{-t/C_q}\operatorname{Var}(f)+P^{-130}.     \tag{3}
$$
Two indices at circular grid distance at least two have regions separated in at least one coordinate by $.46w$, more than a plaquette diameter for fine meshes. Their conditional projections commute by factorization given the common exterior. Each index thus has at most $R$ potentially noncommuting neighbors, within one step also in time.

Take $f,g$ a pair of unit-bounded readings for **either** pairing in the quarter-turn criterion and subtract their individual means after applying (3). Each initial norm after centering is at most one. The active sets of centers are at time distance at least $q/4-1.54\ge q/5$ from each other. This argument works for the two interlaced diameters, since support on an interval containing both cuts is unnecessary.

Apply [the finite propagation estimate (2)](WILSON_HEAT_PROPAGATION.md#1-only-the-norms-of-the-observations-enter) with circular time distance between the centers in grid steps. Use
$$
          \theta=1024\ell/q\le1,\quad
          A_\theta\le R(e^\theta-1)^2\le4R\theta^2,\quad
          t=q^2/(2^{15}R\ell).
$$
It gives a change of the centered inner product upon inserting $S_t$ bounded by
$$
                  4\exp(-1024\ell/5+64\ell)\le4e^{-140\ell}.
$$
The remaining centered inner product is bounded by $e^{-256\ell}+P^{-130}$ using (3) on both readings. This proves $|\operatorname{Cov}(f,g)|\le P^{-128}$ at large $P$. Both bounds in [the two tests (2)](WILSON_QUARTER_TURN_TEST.md#1-the-two-tests) follow.

## 3. Which slow modes matter?

An alternative to (2) is to require only that
$$
        \|\mathbf1_{(0,1/C_q)}(K)\bar f\|_2
        \|\mathbf1_{(0,1/C_q)}(K)\bar g\|_2 \le P^{-130}
$$
for the arc tests, with $\bar f,\bar g$ denoting centered readings. For the diameter tests one may use $1-2/P$ on the right, restricting to the stated signs. Indeed the kernel of $K$ consists of constants by positive density and coverage at finite volume, and the spectral theorem bounds the remaining inner product by the displayed product plus $e^{-256\ell}$. The small propagated error leaves the stated slack. In particular large projection onto quasi-static modes by a general reading of the whole torus does not alone rule this out.
