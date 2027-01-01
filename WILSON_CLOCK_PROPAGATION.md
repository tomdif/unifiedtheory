# Propagating an increasing trace bound from one short clock

[Thin-clock test](WILSON_THIN_CLOCK.md) · [Two cuts and vacuum pressure](WILSON_TWO_CUT_SCALES.md) · [Finite checks](scripts/wilson_clock_propagation.py) · [Record](data/wilson_clock_propagation.json)

Here is a larger growth allowance for the short-clock trace. The gain comes from averaging the fractional part of a trace over one spectator length. The same partition has a positive spectrum in that direction. This makes a large curvature force a definite average loss at each extra tick. The proof changes the averaging interval only once.

The inequalities on finite Wilson transfers below are unconditional. The short- and ordinary-clock bounds along the refining physical sequence are open. The implication for the spectrum of the field theory uses the propagation and reconstruction hypotheses in §5.

## 1. The criterion

Use the ordinary isotropic periodic four-dimensional $SU(2)$ Wilson integral with all sectors, probability Haar and **one fixed coefficient** on all shapes. As in the [thin-clock test](WILSON_THIN_CLOCK.md#1-the-test), let $z_n(t)$ be the Perron-normalized transfer trace on the spatial cube $n^3$. Take $n$ divisible by four, $4\le s<n/2$, and set
$$
 N=n/2,\qquad R=\log(n/s),\qquad H=z_n(s).
$$
Write $p$ for log partition per site, $p_3(X)=\lim_{l\to\infty}p(l,X)$ at fixed spatial triple $X$, and $f$ for the infimum over all four periods. All these pressures refer to the same finite-cutoff coefficient. The limits exist by monotonicity and bounded action per site. Define the dimensionless correction
$$
 c_n=n^4[p_3(n,n,n)-f].
$$

For any fixed $0<\delta<1/4$, uniformly in the bare coefficient, the finite estimate proved below gives, for all sufficiently large $R$,
$$
 \boxed{\displaystyle
 H\le (1/4-\delta)R
 \quad\Longrightarrow\quad
 0\le c_n\le \frac{3584}{\delta}
                \frac{\log\log R}{\log R}.}                       \tag{1}
$$
The coefficient $1/4$ applies to the **trace** itself, with natural logarithms. No optimality is claimed. The more useful estimate at specified finite parameters is (7).

Thus a bounded $\log z_n(n)$ and $z_n(s)\le (1/4-\delta)\log(n/s)$ along arbitrarily thin clocks suffice under §5. The [earlier increasing-trace test](WILSON_THIN_CLOCK.md#4-direct-alternatives-and-a-slower-divergence-test) required $H\log H\log(2+\log H)=o(R)$ and a bounded half-clock cost. A bounded half-clock cost implies bounded $\log z_n(n)$ by (1) there. The allowance here includes, for instance, $H\le R/5$. When $H$ itself is bounded the earlier argument gives faster decay.

## 2. Two spectral readings of one rectangle

Set $p_*=p_3(n,n,n)$ and, on the grid $x\ge1$, $xn\in\mathbb Z$, write
$$
 Z_t(x)=Z(t,xn,n,n)\exp(-t x n^3 p_*).
$$
In particular $Z_t(1)=z_n(t)$. We use [transfer positivity and the pressure comparison in each direction](WILSON_THIN_CLOCK.md#2-increasing-the-aspect-after-squaring).

**Time.** On every such grid point, $Z_t(x)=\sum_i a_i(x)^t$ with $0\le a_i(x)\le1$, since the largest exponent per site for the spectators $(xn,n,n)$ is at most $p_*$. For $s\le t\le N$ this gives
$$
 1\le z_n(xn)=Z_n(x)\le Z_t(x),\qquad Z_t(1)\le H .
$$
Let $\{y\}$ denote the fractional part. A step of one tick obeys
$$
 Z_t(x)-Z_{t+1}(x)\ge\frac1t\,b_t(Z_t(x)),\qquad
 b_t(y)=t\big(\{y\}-\{y\}^{1+1/t}\big).                         \tag{2}
$$
Indeed among entries $u_i\in[0,1]$ of sum $u$, the sum of the $(1+1/t)$ powers is at most $\lfloor u\rfloor+\{u\}^{1+1/t}$. For a finite list move mass between two fractional entries toward the larger one until one is integral. Convexity increases the power sum. Pass to partial sums for a summable list by continuity of the bound at integers. Apply this to $u_i=a_i(x)^t$. This retains the fractional part at each step of the [packing estimate](WILSON_THIN_CLOCK.md#2-increasing-the-aspect-after-squaring).

The continuous periodic function $b_t$ takes values between zero and one. On a unit interval it is a single concave bump, bounded by $-v\log v$ at fractional part $v$, by $1-e^{-a}\le a$. Its variation on a period is at most two and its mean is
$$
 \mu_t=\int_0^1 b_t(y)\,dy=\frac{t}{4t+2}.                      \tag{3}
$$

**Spectator.** At fixed integer $t$ the other transfer gives
$$
 Z_t(x)=\sum_b e^{\alpha_{tb}x},\qquad
 S_t=\max_b\alpha_{tb}=t n^3[p_3(t,n,n)-p_*].
$$
Omit zero eigenvalues. We use this expression to extend $Z_t$ as a scalar function of real $x\ge1$. It is continuous there, smooth and convex on the interior. Indeed the series at $x=1$ is summable, there are only finitely many positive exponents, and any fixed power of a negative exponent is absorbed by an additional positive length. For each $t$, $x^{-1}\log Z_t(x)\to S_t$ by retaining the largest term and bounding every factor $e^{\alpha_{tb}(x-1)}$ by $e^{S_t(x-1)}$. Taking this limit along grid points proves $S_t\ge S_N\ge0$ for $t\le N$, by the time reading. Also $S_t\le\log H$ for $s\le t\le N$.

We will use two lower bounds for the second derivative. For $x>1$ put
$$
 P_t=\sum_{\alpha_{tb}>0}\alpha_{tb}^2 e^{\alpha_{tb}},\qquad
 Z_t''(x)\ge P_t,\qquad Z_t''(x)\ge S_N^2 .                     \tag{4}
$$
The first keeps just the increasing terms and the second keeps a leading term. The time reading (2) is used only on the actual lattice grid.

## 3. Averaging across a curved trace

For $w>0$ define the grid average
$$
 M_w g=\int_0^1 g\left(\frac{\lfloor n(1+w v)\rfloor}{n}\right)\,dv .
$$
If $0\le Z_t\le B$ on $[1,1+w]$ and $Z_t''\ge Q>0$ on its interior, then
$$
 M_w(b_t\circ Z_t)\ge
    \mu_t-\frac{8}{w\sqrt Q}-\frac{4(B+1)}{nw}.                \tag{5}
$$

To prove this, first omit the grid rounding and let $g(v)=Z_t(1+w v)$. Its second derivative is at least $\lambda=w^2 Q$. The region $|g'|\le\sqrt\lambda$ has length at most $2/\sqrt\lambda$. On each of the at most two complementary intervals, use the periodic primitive $\Phi(y)=\int_0^y (b_t(u)-\mu_t)\,du$, with $|\Phi|\le1$. Integrating $\Phi(g)'/g'$ gives endpoint contributions bounded in sum by $2/\sqrt\lambda$, and a remaining integral bounded by the variation of $1/g'$, at most $1/\sqrt\lambda$ on that interval. One may first truncate away from the endpoints, then take limits. Since $|b_t-\mu_t|\le1$, the total error is at most $8/\sqrt\lambda$.

For grid rounding, $g$ has at most two monotone pieces and range in $[0,B]$. The composition $b_t\circ g$ has variation at most $4(B+1)$ by the period bound in §2. Each grid cell in $v$ has length at most $1/(nw)$ and uses its left endpoint. Summing cell length times variation proves (5).

## 4. A single enlargement and a finite inequality

Choose $0<w\le W$, $P\ge1$, and put
$$
 L=\max(1,\log P),\quad B=H^{1+W},\quad E=W e^{LW}\sqrt{HP}.
$$
The bound $Z_t(x)\le B$ on $[1,1+W]$ follows from $Z_t(1)\le H$ and $S_t\le\log H$. Use the short interval of width $w$ until the **first** $t_0\in[s,N-1]$ with $P_{t_0}\le P$. If it never occurs, use the short interval throughout. At a switch,
$$
                    M_W Z_{t_0}\le M_w Z_{t_0}+E .              \tag{6}
$$
Indeed $S_{t_0}\le L$, since if $S_{t_0}>1$ then $e^{S_{t_0}}\le S_{t_0}^2e^{S_{t_0}}\le P$. By Cauchy–Schwarz the sum of the increasing terms has derivative at $x=1$ at most $\sqrt{H P}$, so its derivative anywhere up to $1+W$ is at most $e^{LW}\sqrt{HP}$. Pair the two rounded grid points for the same $v$. Their distance is at most $W$, and the decreasing terms contribute no increase. This proves (6) without a bound on the negative exponents.

Assume $S_N>0$. The finite estimate is
$$
 \boxed{\displaystyle
 \sum_{t=s}^{N-1}\frac1{4t+2}
 \le H^{1+w}+E+
 \left[\max\left\{\frac8{w\sqrt P},\frac8{W S_N}\right\}
       +\frac{4(B+1)}{nw}\right]\sum_{t=s}^{N-1}\frac1t .}      \tag{7}
$$
Apply (2) and (5) on width $w$ with $Q=P$ before $t_0$, and on width $W$ with $Q=S_N^2$ from $t_0$ onward. Equation (4) justifies the latter choice even if $P_t$ subsequently increases. The sum of the averaged trace losses telescopes on each part. It is at most $M_w Z_s+E$ by (6) and nonnegativity of the final trace. If no switch occurs the cost $E$ is unnecessary. This proves (7).

To infer the desired vacuum estimate, the [three spatial secants](WILSON_TWO_CUT_SCALES.md#4-what-the-long-cut-measures) give
$$
                   0\le c_n\le14 S_N.                            \tag{8}
$$
In detail, $c_n\le14 C_n(m)/(m-1)$ for all integer $m\ge2$ at the same coefficient. The definition of $C_n(m)$ gives $C_n(m)=\log Z_N(m)-\tfrac12\log Z_n(m)\le\log Z_N(m)$. Divide by $m-1$ and send $m$ to infinity at this finite cutoff. In particular $S_N=0$ already settles (1).

## 5. Asymptotics and field implication

Let $A=\log R$ and, for $R$ sufficiently large, choose
$$
    w=A^{-3/2},\qquad W=\frac{A}{16\log A},\qquad P=A^4 .
$$
Then $L=4\log A$, $8/(w\sqrt P)=8/\sqrt A$ and $e^{LW}=R^{1/4}$. If $H\le R$, then $H^{1+w}\le H\exp(1/\sqrt A)$, $E\le W A^2 R^{3/4}=o(R)$, and $4(B+1)/(nw)=o(1)$ since $n\ge4e^R$ and $\log B\le(1+W)A$. The two sums in (7) are $R/4+O(1)$ and $R+O(1)$ respectively, uniformly for $4\le s<n/2$. Under the hypothesis of (1) it follows for sufficiently large $R$ that $8/(W S_N)\ge\delta/2$. Hence $S_N\le 256\log A/(\delta A)$, proving (1) by (8).

For application take the actual coefficient of each physical reference of side $P_{\rm ref}$ at resolution $D$ ticks per physical unit. Let $\mathcal U=\limsup_{P_{\rm ref}\to\infty}\limsup_{D\to\infty}$ on the chosen extraction, or the upper limit on a single sequence. At each fixed $j$ let $n_j/D$ tend to a fixed positive finite physical length and use $4\le s_j<n_j/2$. A sufficient test is
$$
 \sup_j\mathcal U\log z_{n_j}(n_j)<\infty,\qquad
 \mathcal U(s_j/n_j)\to0,\qquad
 \limsup_{j\to\infty}\mathcal U\frac{z_{n_j}(s_j)}{\log(n_j/s_j)}
                   <\frac14 .                                  \tag{9}
$$
A common subsequence suffices. For example one may bound $z_n(s)$ from above by the [ordinary partition ratio or the information bound](WILSON_THIN_CLOCK.md#1-the-test) on the time-$s$ ring. For even $s$ the [operator norm of the pointwise square-root kernel](WILSON_THIN_CLOCK.md#4-direct-alternatives-and-a-slower-divergence-test) is $z_n(s)^{-1/2}$. It is at least the affinity with the product of the two cut marginals, which in turn is at least $\max(1-\mathrm{TV},e^{-I/2})$ by [the affinity inequalities](WILSON_AVERAGE_CUT.md#1-what-to-measure). Thus either $1-\mathrm{TV}\ge\sqrt{5/R}$ or $I\le\log(R/5)$ suffices for the short-clock input. These comparisons use the complete opposite cuts on the time-$s$ ring.

Choose a strict margin $\delta$ inside the last inequality. The uniform estimate (1) gives $\mathcal U c_{n_j}\to0$ because the relative clocks tend to zero in the indicated order. The excess log on the cube is exactly $X_n=c_n+\log z_n(n)$. It stays bounded on a tail of the sequence. Apply the [equivalent pressure criterion](WILSON_TWO_CUT_SCALES.md#4-what-the-long-cut-measures), allowing its shift to side $2n$. This selects an A216 seed at one fixed bounded physical size before refinement. Under the [finite propagation and A199 field hypotheses specified there](WILSON_TWO_CUT_SCALES.md#3-choosing-the-reference-scale-before-refinement), A217 then gives finite spectral rank below a positive threshold and hence isolation of zero from the positive spectrum. The hypotheses include common cylinder and separated-copy limits, the translation and continuity assumptions, reconstruction with nonnegative Hamiltonian and the required density. The argument allows multiple vacua.

The [gapless symmetric control](WILSON_DYADIC_TEST.md#4-a-gapless-control-with-exactly-the-same-rectangular-symmetry) has a positive constant $c_n$ and bounded $\log z_n(n)$. Consequently (1) rules out a short trace below the stated threshold at large $R$ in that model. A constant multiplicity $Z(\ell)=k\exp[fV(\ell)]$ has $c_n=0$ and $H=k$ and passes (9). These observations check the scope of the test. No estimate here supplies (9) for weakly coupled Wilson fields.

Run `python3 -B scripts/wilson_clock_propagation.py` to reproduce the [record](data/wilson_clock_propagation.json). It checks 40,320 power-sum examples, three grid averages, 162 synthetic symmetric transfer examples and a finite comparison in (7) excluding $S_N\ge1/10$ for $H\le R/5$ and $2^{20}\le\log R\le 2^{20}+1$. The last range was chosen for an exact arithmetic check of a strict inequality. Its lengths are far too large for a Wilson integration.
