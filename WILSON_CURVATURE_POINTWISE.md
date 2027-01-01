# Pointwise Wilson action curvature and nearby partition zeros

[Scalar cell estimate](WILSON_CELL_CURVATURE.md) · [Thermal pressure](WILSON_LARGE_VOLUME_THERMAL.md) · [Companion calculation for biased sums](external/yang_mills/FisherZerosOfBiasedWilsonCubeSums.txt)

The possible exceptions in the scalar cell estimate have a quantitative test at the **prescribed** bare coefficient. It uses the zeros of the single ordinary Wilson partition on the given torus. No continuation path from strong coupling is required. A real-variable version in §2 uses just three partition values. The [vacuum response calculation](WILSON_VACUUM_RESPONSE.md) supplies a zero exclusion on the prescribed reference cube under additional input from the pinned construction.

## 1. Setup and conclusions

Use an isotropic periodic $SU(2)$ Wilson lattice of even side $n\ge4$, $V=n^4$, probability Haar and
$$
 S=\sum_p(1-W_p),\qquad Z(\beta)=\int e^{-\beta S},\qquad
 p(\beta)=V^{-1}\log Z(\beta)\quad(\beta\text{ real}).
$$
Here $W_p$ is the fundamental half trace. Set
$$
       \chi=b^2 p''(b)=V^{-1}\operatorname{Var}_b(b S).
$$
This equals $b^2 f_n''(b)$ in [the cell estimate](WILSON_CELL_CURVATURE.md#1-the-scalar-estimate). For $a=P/n$ at fixed physical size $P$, a one-row sum $G$ with the weight condition of (2) there and a fixed $E_*$ satisfies
$$
            \frac{\nu_G((-\infty,a E_*])}{\mathbb E|G|^2}
                               \le C_{P,E_*}\,\frac{\chi}{n}.       \tag{1}
$$
The numerator includes the static part. We study $b\asymp\log n$. Write $\zeta_j$ for the zeros with multiplicity of the entire function $Z(b(1+z))$ in the **relative** variable $z$. Thus the distance from the actual coupling is $b|\zeta_j|$.

Use $\epsilon=1$ without a pressure hypothesis. Under the real pressure estimate in §4 one can instead take $\epsilon=b^{-1/2}\log^C(2+b)$ with a sufficiently large fixed $C$. For all $0<r\le1/4$,
$$
 \boxed{\displaystyle
  \frac{\chi}{n}=\frac1{n^5}\sum_{|\zeta_j|<r}
   \left(1-\frac{|\zeta_j|^4}{r^4}\right)
   \frac{(\operatorname{Im}\zeta_j)^2-(\operatorname{Re}\zeta_j)^2}
        {|\zeta_j|^4}
      +O\!\left(\frac{1+\epsilon/r}{n}\right).}                  \tag{2}
$$
The constant is independent of $r,n,b$ on the indicated family.

* Choose any $r$ with $nr/\epsilon\to\infty$. The signed sum divided by $n^5$ tends to zero exactly when $\chi/n\to0$. It suffices that $\sum |\zeta_j|^{-2}=o(n^5)$ over just the zeros in that disk with $|\operatorname{Im}\zeta_j|>|\operatorname{Re}\zeta_j|$. This allows, for example, boundedly many such zeros at distances $\gg n^{-5/2}$ in the sense $n^{5/2}|\zeta_j|\to\infty$.
* If the fraction on the left of (1) stays above a fixed $c>0$ on a subsequence, then on that subsequence there must be a zero in this open cone within actual distance $C_c b\epsilon/n$. In fact the sum of $|\zeta_j|^{-2}$ over the cone up to that distance must be at least $c' n^5$. Take $r=C_c\epsilon/n$ with the constant large enough to absorb the error in (2).
* A wider, fully zero-free disk yields a sharp heat-capacity conclusion. With the real pressure input of §4, $r/\epsilon\to\infty$ and no zeros in $|z|<r$ imply $\chi\to9/2$. Section 5 gives a rate.

The implications for (1) concern linear translates of one scalar mark. Even proving $\chi=O(1)$ would leave the problem of general collective readings and a positive physical mass gap.

## 2. A sharp real-axis bound from one pair of offsets

At $0<s\le1/4$ put
$$
 Q(s)=p(b(1+s))+p(b(1-s))-2p(b),\qquad
 R(s)=e^{V Q(s)}=\frac{Z(b(1+s)) Z(b(1-s))}{Z(b)^2}.
$$
Then at **every** finite regulator
$$
   \boxed{\displaystyle
       \chi\le\frac{\operatorname{arcosh}^2\sqrt{R(s)}}{V s^2}.} \tag{3}
$$
Indeed put $X=bS$ under the law at $b$, and choose $d$ so that the two means $\mathbb E e^{\pm s(X-d)}$ coincide. Both are $\sqrt{R(s)}$. Therefore
$$
 \sqrt{R(s)}=\mathbb E\cosh(s(X-d))
       \ge \cosh(s\sqrt{\mathbb E(X-d)^2})
       \ge \cosh(s\sqrt{V\chi}).
$$
The first inequality follows from the nonnegative power series for $u\mapsto\cosh(s\sqrt u)$ on $u\ge0$. This is sharp from the product of moments alone, as equality holds for a variable with two equiprobable values.

At the single offset $s=n^{-5/2}$ it follows that $R(s)=1+o(1)$ suffices for (1) to vanish. Equivalently the integral of the geometric mean of the two probability densities at $b(1\pm s)$ tends to one, since it is $R(s)^{-1/2}$. A fixed surviving fraction in (1) forces a fixed loss of this overlap. This use of two neighboring coefficients tests the central coefficient itself. It makes no identification of the continuum theories at those coefficients.

For a coarser estimate, the elementary inequality $\cosh t\ge e^t/2$ gives
$$
            \sqrt{\chi}\le
            \frac{V Q(s)/2+\log 2}{\sqrt V\,s}.
$$
With $Q(s)\le C(s^2+\epsilon s)$ from §4, taking $s=V^{-1/2}$ gives $\chi\le C(1+V\epsilon^2)$. This is much too large for (1). In particular a uniform small error in the pressure value alone cannot be differentiated twice.

## 3. Local formula for the curvature

Define the centered transform
$$
      M(z)=\mathbb E_b\exp[-z b(S-\mathbb E_b S)].
$$
It has the same zeros $\zeta_j$, $M(0)=1$ and $(\log M)''(0)=V\chi$. For any complex $|z|\le r$, positivity gives $|M(z)|\le M(\operatorname{Re}z)$. The real logarithm is convex, zero with derivative zero at the center, and the two endpoint logarithms sum to $V Q(r)$. Thus $\log |M|\le V Q(r)$ on this disk.

For each interior zero put
$$
 B_j(z)=\frac{|\zeta_j|}{r}\,
       \frac{1-z/\zeta_j}{1-z\overline{\zeta_j}/r^2}.
$$
It has modulus one on $|z|=r$. The quotient $M/\prod B_j$ is holomorphic, has no zeros in the open disk and is continuous up to the circle after removing the interior singularities. There are only finitely many interior zeros since $M$ is entire and nonzero at the center. Choose its analytic logarithm $H$ real at zero. By the maximum modulus principle,
$$
  \operatorname{Re}H\le V Q(r),\qquad
       H(0)=\sum_{|\zeta_j|<r}\log(r/|\zeta_j|)\ge0 .
$$
This works also with zeros on the boundary circle. The nonnegative harmonic function $V Q(r)-\operatorname{Re}H$ on the open disk has every angular Fourier coefficient bounded by its mean. Using the second coefficient on circles approaching radius $r$ gives
$$
              |H''(0)|\le\frac4{r^2}\big(V Q(r)-H(0)\big).
$$
Since $(\log B_j)''(0)=-1/\zeta_j^2+\overline{\zeta_j}^2/r^4$, taking real parts proves the finite version of (2), with absolute error at most
$$
               \frac4{nr^2}\left(Q(r)-\frac{H(0)}{V}\right).       \tag{4}
$$
This form uses only ordinary real partition values, the listed zeros and their multiplicities. In particular the high-curvature sign selects the cone around the **imaginary** axis in the centered coordinates. Ignoring the sign of every nearby zero can greatly overestimate the obstruction.

## 4. Wilson pressure bounds for the error

First, $Q(r)\le Cr$ along $b\asymp\log n$ without the large-volume thermal calculation. To see this, tree-gauge the real torus, leaving $3V+1$ independent Haar links before the action. Restricting each to distance at most $b^{-1/2}$ from the identity has probability at least $(c b^{-3/2})^{3V+1}$ and costs at most $C V$ in the exponent by the product triangle inequality. For an upper bound on $Z(b/2)$ drop the spatial prices and the last temporal seam. At fixed temporal links the three spatial-link chains per spatial site integrate with one factor at most $C b^{-3/2}$ for every remaining time bond, by Haar invariance and the spherical angular density. Hence
$$
  V^{-1}\log[Z(b/2)/Z(b)]\le C+C(n^{-1}+V^{-1})\log b .
$$
As $S\ge0$, this bounds $Q(1/2)$. Convexity and $Q(0)=0$ give the assertion. This is the elementary real-pressure comparison used also for [tilted Wilson tori](external/yang_mills/DiagonalWilsonReflectionsAndOrientationSusceptibilities.txt).

**Stronger real input.** The improved error uses only a uniform estimate
$$
       p(t)=c_0-\tfrac92\log t+O(\epsilon^2),
               \qquad b/2\le t\le 3b/2,\quad \epsilon=o(1).      \tag{5}
$$
For the indicated $n,b$, [the large-volume thermal estimate (1)](WILSON_LARGE_VOLUME_THERMAL.md#1-claims-for-review) gives (5) with $\epsilon=b^{-1/2}\log^C(2+b)$, conditional on the analytic inputs of that estimate. Indeed for temporal tick normalization $z_t$ of that note,
$$
       p(t)=3\log z_t+\frac1{n^3}\log\lambda_n+
                                   \frac1{n^4}\log H_n .
$$
Its last two terms are $-3 I+\widetilde O(1/t)$ and $\widetilde O(1/(n t^{3/4}))$. The normalized one-link integral has $z_t=c t^{-3/2}(1+O(1/t))$ by integrating the density proportional to $\sqrt{u(2-u)}$ of $u=1-\operatorname{Re}U$ on $[0,2]$ against $e^{-tu}$. The hypotheses on the side and clock hold uniformly throughout this interval.

For $\epsilon\le r\le1/4$, (5) gives $Q(r)\le C(r^2+\epsilon^2)$. For $r<\epsilon$ use $Q(r)\le (r/\epsilon)Q(\epsilon)\le C r\epsilon$. This proves
$$
                         Q(r)\le C(r^2+\epsilon r),
$$
which with (4) gives (2). All real estimates use the same lattice size at each of the neighboring coefficients.

## 5. Heat capacity on a wider zero-free disk

Assume (5) and that $Z(b(1+z))$ is nonvanishing for $|z|<r$, $\epsilon\le r\le1/4$. Then
$$
 \boxed{\displaystyle
  |\chi-9/2|\le C(\epsilon/r)^2\big(1+\log(r/\epsilon)\big)^2 .} \tag{6}
$$
Take the analytic logarithm agreeing with the real one and put
$$
      F(z)=V^{-1}\log Z(b(1+z))-c_0+\tfrac92\log(b(1+z)).
$$
On the real interval $|x|<r$ it is bounded in absolute value by $C\epsilon^2$. On the entire disk its **real part** is bounded above by $C(\epsilon^2+r^2)$, because $|Z(b(1+z))|\le Z(b(1+\operatorname{Re} z))$ and $\log(|1+z|/(1+\operatorname{Re}z))\le C r^2$. The Fourier coefficient argument of §3 now bounds each positive-order Taylor coefficient of $F$ by $C r^2 r^{-j}$ at order $j$. No bound on a chosen complex argument of the partition is needed.

Truncate to degree $d\ge2$ with $d=O(1+\log(r/\epsilon))$ large enough that $r^2 2^{-d}\le\epsilon^2$. On $|x|\le r/2$ the Taylor polynomial $P_d$ has magnitude at most $C\epsilon^2$. The trigonometric polynomial $T(u)=P_d((r/2)\cos u)$ therefore satisfies $|T(u+iv)|\le C\epsilon^2 e^{d|v|}$. Indeed multiply the Laurent polynomial in $e^{iu}$ by the $d$th power of that variable and apply the maximum principle inside the unit disk, then use the reciprocal variable outside. Cauchy's estimate at $u=\pi/2$ with radius $1/d$ gives $|T''(\pi/2)|\le C d^2\epsilon^2$. Since $T''(\pi/2)=(r^2/4)F''(0)$ and $F''(0)=\chi-9/2$, this proves (6).

The needed local zero information remains open for Wilson couplings on the target sequence. Zeros of a biased sum of partitions, as in the [companion Fisher-zero note](external/yang_mills/FisherZerosOfBiasedWilsonCubeSums.txt), and zeros of the single partition used here are separate conditions.

## 6. Sharpness of the local zero scale from the pressure input alone

We give a comparison **outside Wilson theory**. Even probability normalization, an action in $[0,12V]$ and the real asymptotic (5) allow $\chi$ of order $n$ with the first zeros at relative distances of order $\epsilon/n$. This also illustrates why small real pressure errors do not by themselves remove exceptional coefficients.

Let $A=9/2$, $b\asymp\log n$, $\epsilon\to0$ with $\log(1/\epsilon)=o(n)$ and $n^3\epsilon^2\to\infty$. Put $m=\lfloor n^3\epsilon^2\rfloor$, $d=V/m$ and take $m$ independent copies of the following finite action variable. Choose the two numbers $q_-<1<q_+$ satisfying
$$
           I(q)=q-1-\log q=\epsilon^2 .
$$
They obey $q_\pm=1\pm\sqrt2\,\epsilon+O(\epsilon^2)$. Supplement them by an $\epsilon$-net on $[1/2,1-5\epsilon]\cup[1+5\epsilon,2]$ of cardinality $O(1/\epsilon)$ contained in that union. Give the value $d A q/b$ the reference probability
$$
          \exp\{d[c_0-A\log b+A(1+\log q)]\}
$$
for each chosen $q$. For large $n$ the sum is less than one. Assign the remaining probability to the value $12d$. The reference law at each size is held fixed when varying the coupling.

At coefficient $bt$, $1/2\le t\le3/2$, the log weight of the term $q$ divided by $d$ is
$$
               c_0-A\log(bt)-A I(qt).
$$
Some $q$ is within $O(\epsilon)$ of $1/t$, hence $I(qt)=O(\epsilon^2)$ there. The maximum term bounds the log sum divided by $d$ up to $O(\log(1/\epsilon)/d)=o(\epsilon^2)$, and the $12d$ term is negligible. This proves (5) for this family. At $t=1$ the two distinguished terms are equal. For the net, $I(q)\ge(q-1)^2/8\ge25\epsilon^2/8$ on the stated range by the second derivative of $I$. Its relative contribution is exponentially small in $d\epsilon^2\sim n$. Consequently
$$
         \chi\sim d A^2(q_+-q_-)^2/4\sim 2A^2 n .
$$

In the relative disk $|z|\le 2\pi/[d A(q_+-q_-)]$ the remainder stays exponentially small relative to the $q_-$ term. Indeed for a net point the real exponent difference divided by $d A$ is at most
$$
        -I(q)+\epsilon^2+|q-q_-|\,|z|\le -c(q-1)^2,
$$
since $|z|=O(\epsilon/n)$ and $|q-1|\ge5\epsilon$. The remaining atom is again negligible. After dividing by the $q_-$ term the one-copy function thus equals $1+e^{-u}+O(e^{-c n})$ for $|u|\le2\pi$, where $u=d A(q_+-q_-)z$. On the circles $|u|=\pi/2$ and $|u\mp i\pi|=\pi/4$ the two-term function is bounded away from zero. By Rouché's theorem there are no zeros inside the first circle and one simple zero inside each of the other circles. The $m$th power gives zeros of multiplicity $m$ in the open cone at scale $\epsilon/n$. Their combined inverse-square weight has order $n^5$. Thus both the forced scale and the power in (2) can occur with the same real pressure accuracy. This example has no local gauge action or Wilson transfer structure.

## 7. Finite checks

Run `python3 -B scripts/wilson_curvature_pointwise.py` to reproduce [the record](data/wilson_curvature_pointwise.json). The [script](scripts/wilson_curvature_pointwise.py) checks (3)–(4) in 45 two-value comparisons, including nine equality cases for (3). It evaluates the construction in §6 at three sizes with 65 real coefficients each and tests the bound on the omitted weights near the first pair of zeros. These high-precision checks concern the comparison laws. They do not locate any zeros of the Wilson partition.
