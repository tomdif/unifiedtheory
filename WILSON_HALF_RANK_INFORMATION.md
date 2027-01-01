# A Shannon-information version of the half-cylinder test

28 December 2026 · Probability proof for review · [Conditioned half cylinders](WILSON_WALL_CONDITIONING.md) · [Spectral conclusion](WILSON_WALL_RANK_TEST.md)

## 1. How well can two matches be assigned?

Let $p(a,c)$ be a joint density with respect to the product of its marginals $\mu,\nu$. Take independent pairs $(A,C),(B,D)$ of this law. Define
$$
    \Omega=\int\min\{p(a,c)p(b,d),p(a,d)p(b,c)\}\,
                         d\mu(a)d\mu(b)d\nu(c)d\nu(d).
$$
This is twice the minimum probability of error, with equal priors, in deciding whether the two final records have been interchanged. With natural logarithms and $I=\int p\log p$,
$$
                     \boxed{\quad \Omega\ge (4/e^2)e^{-2I} .\quad}   \tag{1}
$$
This uses ordinary information. No boundedness or second moment of the density ratio is required.

For a nonnegative random variable $X$ of mean one with $H=\mathbb E X\log X<\infty$, set $q(t)=\Pr\{X>t\}$. For an independent copy $X'$,
$$
   \mathbb E\min(X,X')=\int_0^\infty q(t)^2\,dt,\quad
   \int_0^\infty q(t)\log t\,dt=H-1.
$$
The second identity integrates $\log t$ from 0 to $X$. The negative part is integrable. Take $L=e^{1+H}$. Then
$$
   2\le \int_0^L q(t)\log(L/t)\,dt
       \le [2L\mathbb E\min(X,X')]^{1/2} .
$$
The first inequality drops the negative tail and uses $\int q=1$. Thus $\mathbb E\min(X,X')\ge(2/e)e^{-H}$.

At fixed $a$ apply this to $X=p(a,C')$ for $C'\sim\nu$. Integrate over $a$ and use Jensen. Finally the integrand of $\Omega$ is at least
$$
         \min(p(a,c),p(a,d))\min(p(b,c),p(b,d)).
$$
Independence of the two integrations in $a,b$ at fixed $c,d$ gives the integral of a square, bounded below by the square of the integral. This proves (1), including the immediate infinite-information case.

## 2. The sign and the Wilson rate

If $u(a,b)$ and $v(c,d)$ are skew functions bounded by one, then
$$
        \left|\mathbb E\overline{u(A,B)}\,v(C,D)\right|\le1-\Omega .
$$
Indeed exchange $C,D$ in the integral to reverse the sign, subtract and divide by two. One of the two skew assumptions suffices.

Use the conditional joint law on a single Wilson arm with the actual walls $W$ given and finite time padding $h$, from [§1 of the conditional law](WILSON_WALL_CONDITIONING.md#1-an-open-temporal-interval). Write $I_W$ for its mutual information and $\Omega_W$ for the overlap. The proof of [the odd gap bound](WILSON_ODD_CHANNEL_GAP.md#1-finite-cutoff-statement) therefore gives
$$
     (l+\Delta_+^{-1})\Delta_-
          \ge\limsup_{h\to\infty}\mathbb E_h\Omega_W
          \ge (4/e^2)\limsup_{h\to\infty}\mathbb E_h e^{-2 I_W}.      \tag{2}
$$
Uniformity in the wall values would be stronger than needed. A bound on the mean information gives the same conclusion by Jensen, and a bound on one event of small probability can suffice as well.

## 3. Why the exponent cannot generally be decreased

Take a prime $q$. A uniform input is a pair $(r,s)$ of residues and the output is $(x,r x+s)$ modulo $q$ with $x$ chosen uniformly. Both marginals are uniform on $q^2$ possibilities. The density ratio is $q$ on the incidence relation and zero elsewhere, so $I=\log q$. Two independent input lines coincide with probability $q^{-2}$. With probability $1-1/q$ they have different slopes, and the two outputs must then both be the unique intersection for the interchanged assignment to be possible. Distinct parallel lines do not contribute. Consequently
$$
                     \Omega=(2-1/q)q^{-2}.
$$
This rules out (1) with a positive universal prefactor and any exponent smaller than two, even by approximation with strictly positive laws. The example addresses assignment alone. It does not establish sharpness for correlations of skew functions, which are more restricted than general tests of the ordered pair of matches.

