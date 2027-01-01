# What the regional variance estimate excludes at low rates

27 December 2026 (New York) · Conditional consequences for review · [Variance estimate](WILSON_REGIONAL_RESAMPLING.md) · [Mass criterion](WILSON_LOCAL_CUBE_CRITERION.md) · [Exterior estimate](WILSON_INTERIOR_PRESSURE.md)

## 1. Local invariance and positive but very small rates

Keep the hypotheses and notation of [the regional bound](WILSON_REGIONAL_RESAMPLING.md). Let
$$
      D_S=1-\mathbb E[\cdot\mid U_{S^c}],\quad
      K_R=\sum_{x\in G}D_{Q_a(x)},\quad D_R=D_{Q_R(0)}.
$$
Thus $E_U(S,f)=\|D_S f\|^2$ in the true probability norm. All estimates here allow **arbitrary bounded observables**, with no derivative norm. The first immediate consequence is
$$
 \left[\max_{x\in G} \|D_{Q_a(x)}f\|\longrightarrow0\right]
      \quad\Longrightarrow\quad \|D_R f\|\longrightarrow0          \tag{1}
$$
for every fixed $R$ and real $|f|\le1$. Take limits first at fixed error parameter $t$ in (1) there and send $t$ to infinity. There is no assumption on omissions outside the grid in this test. For a bound formulated in $L^1$, use $|D_S f|\le2$ and Schwarz to pass between the norms.

Here is a quantitative consequence on the original finite systems. Take any self-adjoint sum $K$ of finitely many exact conditional residuals containing $K_R$. Put $S_T=\exp(-T K)$. This is Markov, for instance by the Poisson series for a random single update. For $T\ge1$ the spectral theorem gives
$$
  \langle S_T f,K_R S_T f\rangle\le
        \langle S_T f,K S_T f\rangle \le (2e T)^{-1}.
$$
Use (1) of the regional estimate on $S_T f$, which is bounded by one. For each $0<\alpha<1$ there are $c,C>0$ depending on the history, $a$ and $\alpha$, such that
$$
       \boxed{\displaystyle
          \|D_R S_T f\|^2\le 2\exp[-c(\log T)^\alpha],
            \qquad \log T\ge C(1+R)^{4/\alpha}.}                  \tag{2}
$$
Indeed choose $\epsilon=1/\alpha-1$, and set $t=c(\log T)^\alpha$. With $C$ large and $c$ small the log cost in the bound is at most $(\log T)/2$ and $1\le t\le(\log T)/2$. This controls the part of a bounded heat evolution visible to a large interior update even when its outer pins are left completely unchanged.

For $g=D_R f$, one has $|g|\le2$ and $\|g\|\le1$. Since $D_R g=g$,
$$
    \|\mathbf1_{[0,1/T]}(K)g\|^2
        \le e\langle g,S_T g\rangle
        = e\langle g,D_R S_T g\rangle
        \le 2\sqrt{2}e\exp[-(c/2)(\log T)^\alpha].                 \tag{3}
$$
An interior change thus has vanishing spectral weight in shrinking rate intervals, uniformly in the cutoff. This is a statement about the artificial dynamics resampling boxes. These rates are not the energies of the Hamiltonian.

## 2. Bounded local time differences

Add the hypotheses of [the exterior information bound](WILSON_EXTERIOR_PREDICTION.md) and, for the sharper exponent, [the weighted pressure estimate](WILSON_INTERIOR_PRESSURE.md). Let $B=2^{-p}(1-\tau_\ell)^pF$ with $p\ge5$, positive even physical integer $\ell$ and real $|F|\le1$ in a fixed bounded physical cube. Allow any increasing system of generators containing all the above updates on each fixed grid eventually. With the original ordered upper limits one obtains
$$
     \overline{\lim}\,\|\mathbf1_{[0,1/T]}(K)B\|^2
               \le C_\alpha\,\frac{\log\log T}{(\log T)^{\alpha/4}}
                                \quad(T\text{ sufficiently large}). \tag{4}
$$
Take $R=c_0(\log T)^{\alpha/4}$ with $c_0>0$ sufficiently small for (2), fixed during the two limits. Apply (3) to $D_R B$ and bound the squared norm for the remaining term by $C\log(2R)/R$ using (4) of the weighted pressure proof. For $1\le p<5$, [the earlier estimate](WILSON_EXTERIOR_PREDICTION.md#1-a-bound-against-the-entire-fine-exterior) gives the same right side raised to the power $p/(p+2)$ with an adjusted constant.

In particular for any real $|H|\le1$ asymptotically invariant under the small updates in **each fixed** neighborhood of $B$, one has $\overline{\lim}|\langle H,B\rangle|=0$. Simply replace $H$ at fixed $R$ by its exterior predictor using (1), and then use the exterior estimate as $R\to\infty$. No approximation of $H$ by local tests is needed. The statement also applies to grids of larger boxes covering each of the local updates, by monotonicity. This handles the residual term in [the propagation proof](WILSON_BOX_PROPAGATION.md#3-the-remaining-term) using only local invariance.

## 3. Why a strict estimate is still needed

To see the limitation of (2)–(3), draw a static integer $n\ge1$ with probability $2^{-n}$. Given $n$, take two fair signs $X,Y$ with conditional correlation $1-e^{-n}$. Let $K$ be the sum of the two single-sign residuals keeping $n$ fixed, and take the large update to resample both signs. The generator on $X+Y$ is multiplication by $e^{-n}$, on $X-Y$ by $2-e^{-n}$, on $XY-\mathbb E[XY\mid n]$ by two, and on constants by zero. The three nonconstant readings span the centered space on each fiber. Every bounded reading has large-update energy at most
$$
              e^m\langle f,Kf\rangle+2^{-m}
$$
for every positive integer $m$, by treating $n\le m$ with the conditional gap and using the probability of the remaining fibers. This satisfies the local weak estimate with room to spare even for $\epsilon=0$. Still, every positive candidate $\gamma$ fails the inequality $\|K f\|^2\ge\gamma\langle f,Kf\rangle$ on a bounded reading supported on a single sufficiently large fixed $n$. The example has spectral weight at arbitrarily small positive rates. It explains why converting a qualitative omission result to a strict mass estimate needs more information about Wilson's dynamics.
