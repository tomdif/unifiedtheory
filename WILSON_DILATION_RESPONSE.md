# Subtracting the measured change of scale from the Wilson response

[Response window](WILSON_RESPONSE_WINDOW.md) · [Finite amplification](WILSON_FINITE_ENTROPY.md) · [Purity response](WILSON_PURITY_RESPONSE.md) · [Checks](scripts/wilson_dilation_response.py) · [Record](data/wilson_dilation_response.json)

On two successive Wilson boxes the change in the purity cost under a common dilation is an exact sum of four directional entropy differences. We can credit the **entire measured decrease** against the signed plaquette response, including its spatial part. Only the excess matters. One test uses derivatives on the smaller box. A second uses a short integral on the larger box, keeping all cancellations inside that integral. Neither needs a bound on the opposite-step covariance. The required upper bound on the actual Wilson sequence remains open.

## 1. The finite test

Use periodic isotropic four-dimensional $SU(2)$, all sectors, probability Haar and coefficient $\beta$ multiplying the real quaternion part of each plaquette. Set
$$
 A_n=(n,2n,2n,2n),\quad B_n=(2n,2n,2n,2n),\qquad
 R_n=2\log Z(A_n)-\log Z(B_n).
$$
This is nonnegative by the positive transfer expansion. The partition functions are evaluated at a common coefficient unless shown otherwise. Write $M_i$ for the temporal real plaquette sum on step $i$ plus half the spatial sums at each of its endpoints. The exact derivative is the difference of ordinary expectations
$$
 U_n=R'_n=2n\big(\mathbb E_{A_n}M_0-\mathbb E_{B_n}M_0\big).
$$
Translation invariance and differentiation under the finite integral prove this formula. At zero coupling $R_n=0$.

Use the schedule of the [response window](WILSON_RESPONSE_WINDOW.md#1-the-upper-bound-to-prove). All sizes in a sum are even. For $n_0\ge10000$, $m=n+2$, take
$$
 0<h_n=a(m)-a(n)\le c\log(m/n),\qquad c=0.373,
 \qquad a(n_0)\le u_0<u_1,\quad L=u_1-u_0.
$$
Fix $b\ge0$ and $N>n_0$ with $a(N)\ge b+u_1$. Write
$$
 D_n=R_n-R_m,\qquad I_n=[a(n)-u_1,a(m)-u_0]\cap[0,b].
$$
For $0<T\le0.05$ and $0<\ell\le L$, a sufficient test for $R_N(b)\le T$ is
$$
 \boxed{\displaystyle
 \sum_{n_0\le n<N}\int_{I_n}{\bf1}_{R_n<T}
        [h_n U_n-D_n]_+\,d\beta
 < T\left(L-\frac{\ell}{2}-
    \frac{c^2\exp(-(u_1-\ell-a(n_0))/c)}{(n_0-2)\ell}\right).}       \tag{1}
$$
The condition with the indicator omitted also suffices. In a unit window use $\ell=0.0014$. Here are sufficient **non-strict** upper bounds on the left side and the corresponding lattice rates from [finite amplification](WILSON_FINITE_ENTROPY.md#1-statement).

| $T$ | Upper bound | Purity exceeds | Rate $g$ |
|---:|---:|---:|---:|
| $0.05$ | $0.04993$ | $0.95$ | $0.175$ |
| $0.03$ | $0.02995$ | $0.97$ | $0.395$ |
| $0.01$ | $0.00998$ | $0.99$ | $0.785$ |

Thus the gap on every spatial cube of side $l\ge2N$ is at least $g/N$. For the corresponding centered real reading from a slab function of absolute value at most one and width $w$ with $2w<l$, the signed mass below $g/N$ is at most $4e^{-g(l-2w)/N}$.

## 2. The dilation in integer-clock entropies

Put $v=m/n$. Starting separately from $A_n$ and $B_n$, multiply their lengths by $v$ one at a time, in any fixed order. Let $F_i^X$ be the log partition after $i$ replacements on path $X=A,B$. For $i=0,1,2,3$ let $H^X_i$ be the order-$v$ Rényi entropy of the normalized thermal eigenvalue weights on the current shape with the next direction taken as time. Then
$$
 H^X_i=\frac{v F_i^X-F_{i+1}^X}{v-1},\qquad
 \boxed{\displaystyle D_n=(v-1)\sum_{i=0}^3 v^{3-i}
                   (2H^A_i-H^B_i-R_n).}                         \tag{2}
$$
Indeed the normalized list at length $l$ has entries $\lambda_j^l/Z_l$. Its $v$-power sum is $Z_{vl}/Z_l^v$, and $vl$ is an integer on both paths. Iterate the formula for $F_{i+1}^X$ and use $v^4-1=(v-1)\sum_{i=0}^3v^{3-i}$. This is independent of the order and of common normalizing factors exponential in four-volume. Taking time first distinguishes the actual temporal change from the three spatial changes. Alternatively just use $D_n=R_n-R_m$, which requires only the original and final shapes. If only plaquette means are available, $D_n(\beta)=\int_0^\beta(U_n-U_m)\,dr$ with both means evaluated at $r$. That substitution requires data below the window.

### Monotonicity all the way to zero

We use the following finite fact at each common coefficient,
$$
 R_n\le0.05\quad\Longrightarrow\quad R_m\le R_n.              \tag{3}
$$
It matters that the interval starts at zero. There will be no overshoot cost at a positive lower threshold.

Here are details using the [binary entropy and intermediate clock inequalities](WILSON_FINITE_ENTROPY.md#2-facts-at-integer-periods). Put $Y(x)=\log(1+e^{-x})$, $f(x)=1/(1+e^x)$, $H(x)=Y(x)+xf(x)$ and $G(x)=2Y(x/2)-Y(x)$. For $x\ge x_*=29/4$, $G$ decreases to zero, and $G(x_*)>0.05$. Write $\epsilon=v-1\le1/5000$, $d=8\epsilon$. If $R_n\le G(x)$, the intermediate condition for [one enlargement](WILSON_FINITE_ENTROPY.md#3-a-single-enlargement) is
$$
 v^3G(x)+(v^3-1)H(x-d)\le G(x-d).
$$
Indeed $G(x-d)-G(x)\ge d[f(x/2)-f(x-d)]$, by integrating the derivative. Divide both increments by $\epsilon e^{-x/2}$. With $V=1+1/5000$, the excess of the left side over $G(x)$ is bounded above by $3V^2(2+(1+x_*)/37)$, while the right increment is at least $8(37/38-1/37)$, strictly larger. We used $e^{3.62}>37$ and, for $1\le u\le V$,
$$
 (1+x)e^{d-(1-u/2)x}\le (1+x_*)/37.
$$
The left side decreases in $x$ on this range, and $(1-V/2)x_*-8/5000>3.62$.

The cited enlargement with orders two thus gives $R_m\le F(v)$ where
$$
 F(u)=2u^3Y(ux/2)-u^4Y(x)+(u^4-1)H(x-d).
$$
For clarity, the intermediate condition bounds the time-$2n$ entropy on each triple with zero through three expanded spatial sides by $H(x-d)$. The four successive pressure losses are then bounded by the last term of $F$, and the intermediate time $m$ on the old spatial triple gives the first two terms. On $1\le u\le v$,
$$
 \frac{F'(u)}{u^2 e^{-ux/2}}
 \le 6-x_*\frac{37}{38}+4V(1+x_*)/37<0 .
$$
For $0<R_n\le0.05$ take the unique $x\ge x_*$ with $G(x)=R_n$, so $F(1)=R_n$. When $R_n=0$ send $x\to\infty$. This proves (3) with no uniform bound on the number of thermal levels.

## 3. Proof of the derivative test

Set $p_n=\min(T,R_n)$. By (3), $p_n\ge p_m$ everywhere. Its derivative is $\mathbf1_{R_n<T}U_n$ almost everywhere, including zero derivative almost everywhere on the level set $R_n=T$. Consequently
$$
  [h_n p'_n-(p_n-p_m)]_+
       ={\bf1}_{R_n<T}[h_nU_n-D_n]_+ .                           \tag{4}
$$
In particular a large positive derivative can cost zero.

Suppose $R_N(b)>T$. Then every $p_n(b)=T$ for $n_0\le n\le N$. Define $g(u)$ to be zero outside $[u_0,u_1]$, one on $[u_0,u_1-\ell]$, and $(u_1-u)/\ell$ from there to $u_1$. Define the cell average and its weighted sum
$$
 G_n(\beta)=h_n^{-1}\int_{a(n)}^{a(m)}g(x-\beta)\,dx,\qquad
 P(\beta)=\sum_{n_0\le n<N} h_n G_n(\beta) p_n(\beta).
$$
The weights $h_nG_n$ are absolutely continuous despite the jump at $u_0$. We have $P(0)=0$ and $P(b)=T(L-\ell/2)$, since the shifted interval is covered. The endpoint terms at $a(n_0)$ and $a(N)$ vanish almost everywhere. Differentiate and telescope to obtain
$$
 P'=\sum_n G_n[h_n p'_n-(p_n-p_m)]
      +\sum_n (G_n-g(a(m)-\beta))(p_n-p_m).                     \tag{5}
$$
The first sum is at most the integrand of (1), summed over cells, since $0\le G_n\le1$ and $G_n$ vanishes outside $I_n$.

In the second sum the positive part of the coefficient is at most $h_n/(2\ell)$ by averaging $g(x-\beta)-g(a(m)-\beta)\le(a(m)-x)/\ell$. It can only be positive if $a(m)-\beta\ge u_1-\ell$. On those cells the schedule yields
$$
 m\ge n_0 e^{(\beta+u_1-\ell-a(n_0))/c},\qquad
 h_n\le\frac{2c}{n}\le
 \frac{2c}{n_0-2}e^{-(\beta+u_1-\ell-a(n_0))/c}.
$$
Since the nonnegative drops sum to at most $T$, integrating the second sum costs at most $Tc^2 e^{-(u_1-\ell-a(n_0))/c}/((n_0-2)\ell)$, even on extending the exponential integral to infinity. This contradicts (1).

**Keeping signed cancellations.** The left side in (1) can even be replaced by
$$
 \sum_n\int_{I_n} G_n\,{\bf1}_{R_n<T}(h_nU_n-D_n)\,d\beta .
$$
Indeed the first sum in (5) agrees with this integrand on the indicated cells. Elsewhere the corresponding summand is $-G_n(T-p_m)\le0$ almost everywhere. The signed variant needs the weight $G_n$. For an infinite-size sufficient test with cancellation, bound the finite truncated expressions uniformly at the required endpoints. Extending each integral or sum by positivity is only valid for the nonnegative version.

## 4. An exact finite-step alternative

This version has no taper loss. It takes the positive part **after** integrating a signed plaquette difference in the coupling. For negative arguments extend both $R_j$ and $U_j$ by zero. Set
$$
 J_n=[a(n)-u_1,a(n)-u_0]\cap(-\infty,b],\qquad
 V_n(s)={\bf1}_{R_n(s)<T}
   \left[\max_{0\le t\le\min(h_n,b-s)}
             \int_s^{s+t}U_m(r)\,dr-D_n(s)\right]_+ .
$$
Then
$$
 \boxed{\displaystyle
         \sum_{n_0\le n<N}\int_{J_n} V_n(s)\,ds<TL
                \quad\Longrightarrow\quad R_N(b)\le T .}       \tag{6}
$$
The maximum permits a test independent of the cutoff $b$ on replacing the upper limit by $h_n$ and $J_n$ by the full offset interval. For a specified $b$ it is enough to use **just** $t=\min(h_n,b-s)$ in place of the maximum.

Indeed for each $u\in[u_0,u_1]$ telescope $p_n(\min(b,a(n)-u))$ from $n_0$ to $N$. At a failure the total change is $T$. If $s=a(n)-u\ge b$, the step is nonpositive by (3) after clipping. Otherwise its change is
$$
 p_m(s+t)-p_n(s),\qquad t=\min(h_n,b-s).
$$
When $R_n(s)\ge T$ this is nonpositive. Otherwise it is at most $R_m(s+t)-R_n(s)=\int_s^{s+t}U_m-D_n(s)$. The change of variable from $u$ to $s$ proves (6). The negative extension includes initial steps straddling zero without assuming any measured negative coupling.

For example, if throughout the relevant ranges $R_n(s)=F(a(n)-s)$ for one nonincreasing function $F$, a step contained in those ranges costs zero for every $t\le h_n$. In the derivative test a twice differentiable profile with $|F''|\le M$ costs at most $Mh_n^2/2$ per unit coefficient, by Taylor's inequality. These observations concern the cancellation on such steps. They do not assume scaling at the entrance from zero coupling.

## 5. Physical use and limitations

In (1) one may extend the sum to all $n\ge n_0$ and use the full positive-coupling windows. In (6) use the full intervals and the maximum up to $h_n$ as described above. Either bound on one fixed window suffices for the same physical passage as in the [response window](WILSON_RESPONSE_WINDOW.md#1-the-upper-bound-to-prove). Specifically assume $b_{\rm ref}(D)\le B+a(D)$ and $a(y)-a(x)\ge c_0\log(y/x)$ eventually for $y\ge x$, $c_0>0$. For fixed $K>1$ with $c_0\log K>B+u_1$, round $KD$ up to even $N$. Under the common-parameter, ordered-limit and field reconstruction hypotheses cited there, the physical floor is at least $g/K$.

This is a different sufficient test from bounding a covariance. It uses partition ratios as well as ordinary expectations, charges signed change above the measured dilation, and includes values of $R_n$ arbitrarily close to zero. For instance, a sufficient tail estimate in unit windows with $u_0$ sufficiently large is a uniform bound
$$
 {\bf1}_{R_n<T}\,[U_n-D_n/h_n]_+
      \le C (\log n)^{-1-\delta},\qquad \delta>0 ,
$$
there. Indeed $|I_n|\le1+h_n$, $h_n\le2c/n$, and the first nonempty size tends to infinity. The [finite controls](scripts/wilson_dilation_response.py) verify scalar inequalities and synthetic examples. They provide no such Wilson bound. Bulk pressure control per lattice site alone does not resolve the order-one cancellations in (2).
