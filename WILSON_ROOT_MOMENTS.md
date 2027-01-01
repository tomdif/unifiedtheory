# Odd divided differences of the isolated transfer level

24 December 2026 AST · Conditional proof for review · [Sector estimate](WILSON_ROOT_SECTOR.md) · [Root band](WILSON_ROOT_BAND.md) · [Consequence](WILSON_TUBE_POWER.md)

## 1. Transition estimate

Under (1) of the [sector estimate](WILSON_ROOT_SECTOR.md), for every $\nu>0$ one may fix $\epsilon>0$ sufficiently small so that
$$
      \boxed{\displaystyle A\le C_\nu M^{13/20+\nu}
                       \qquad (T\ge A,\ A\ge A_\nu).}               \tag{1}
$$
This strengthens the power one obtained from the two secants in the root band argument, with a larger required tail range. Here the exponent $13/20$ comes from two comparisons at different lengths. The first continues the pressure through a sector almost reaching the negative real axis. The second uses positivity of a measure to cancel the smooth part of the secant coordinate to high order.

We give a scale-dependent estimate first. In it $R$ is the short length under study, in the same units as $A$, $L$ is a large auxiliary number, and $b=128RL$ is the right endpoint for the secant. Write
$$
 D(z)=u(b-z)\cot(u(b-z)),\qquad u=\frac{\pi}{2(A+b)},\qquad
 \Delta=\frac{M R b^2}{A^2},\qquad
 Z=\max_{0\le x\le128L}xH(Rx)=dH(Rd).
$$
Suppose $b\le T$, $b/A$ and $\Delta L$ are sufficiently small, and $0<d\le1/10$. For every fixed odd $n\ge3$ we will show
$$
 \boxed{\displaystyle
      Z\le C_n\left[ H(R)+\Delta^{3/2}+\Delta L^{1-n}\right].}       \tag{2}
$$
We require only a sufficiently small numerical upper bound on $\epsilon$ here. The constants can depend on this fixed $\epsilon$. The point of the power $3/2$ is that direct comparison of two slopes would leave a term of order $\Delta$.

## 2. Extension on a deformed half-disc

Use the notation of §3 of [the root band proof](WILSON_ROOT_BAND.md), with $a=-A$ in that proof. Subtract a **real constant** to form
$$
       \widetilde W(z,\lambda)=W(z,\lambda)-bm(D(0)-1),
                  \qquad m=\frac{H(-A)-H(b)}{A+b}.
$$
In the upper half-strip this still has nonnegative imaginary part for every reciprocal root. On $0\le x\le 4L$ at real argument $R x$ the limiting top value as $\tau,\rho\downarrow0$ is
$$
  F(x)=B(x)-K(x)[H(Rx)-H(b)],\qquad
  B(x)=bm[D(Rx)-D(0)],\qquad K(x)=\frac{bD(Rx)}{b-Rx}.              \tag{3}
$$
Here $1/2\le K\le 2$, and $|B(x)|\le C\Delta |x|$ even for **complex** $|x|\le 8L$. Indeed $(v\cot v)'=O(|v|)$ near zero. This gives $|D'(z)|\le C b/A^2$ for $|z|\le8RL$ and the claim follows from $m\le M$. The other real transformed values exceed $1/3$, by the gap, (3) at $H-1$, and monotonicity as in (3) of the sector proof.

Set $a_0=Z/\epsilon\le d$. By maximality
$$
      H(Rx)\le\epsilon\min(1,a_0/x)\quad(0<x\le128L).
$$
Take $\tau,\rho$ so small that the uniform error in (3) on $[0,4L]$ is at most $\epsilon a_0/(100L)$. This is a choice after the table and $R,L$ are fixed. For $w=r e^{i\theta}$, $0<r<L$, $0\le\theta<\pi$, use principal powers and put
$$
 \begin{split}
      \Phi(w)&=w+\sqrt{a_0 w}-k\sqrt{\Delta}\,w^{3/2},\\
      \sigma&=\max(r,\sqrt{a_0 r}),\qquad z=R\Phi(w),\\
      I_r&=R[r/4,4\sigma],\qquad
      h_r=C_0[\epsilon\min(1,a_0/r)+\Delta\sigma].
 \end{split}                                                        \tag{4}
$$
Take $C_0$ a large numerical constant so the real top has $|\widetilde W|\le h_r$ on $I_r$ by the preceding bounds. All other values are at least $1/3$. The purpose of the last term in $\Phi$ is to provide room even when $\Delta\sigma$ dominates the size of the top.

Fix $k$ sufficiently large and take $k\sqrt{\Delta L}\le1/100$. Then $|z|\le3R\sigma$ and $z$ is in the open upper half-plane for $0<\theta<\pi$. For $\theta\le\pi/3$ we have $\Re\Phi\ge0.4\sigma$, and the negative contribution to the imaginary part is bounded by $2k\sqrt{\Delta L}\,r\sin\theta$. Otherwise
$$
        \Im\Phi\ \ge c\big[\sqrt{a_0r}+k\sqrt\Delta\, r^{3/2}\big].
$$
Indeed for $\pi/3\le\theta\le5\pi/6$ we can use $r\sin\theta\ge r/2$, and after that $\sin(3\theta/2)\le-1/\sqrt2$.

In the upper half-disc of radius $12 R\sigma$ centered at zero the harmonic measure at $z$ satisfies
$$
     \omega(z,I_r)\ge c_0\min(1,\sqrt{a_0/r}+k\sqrt{\Delta r}).
$$
The disc is inside the strip. In the bottom Poisson kernel the reflected fraction relative to the first term is at most $144\cdot49/(144-12)^2<1/2$. For $\theta\le\pi/3$ the projection has a neighborhood of radius $R\sigma/10$ inside $I_r$. Otherwise integration gives at least $c\Im z/(R\sigma)$. This proves the estimate, including $r<a_0$.

The lower bound exceeds $C_1\sqrt{h_r}$ in the exclusion test (7) of the root band proof. For $r\ge a_0$ use $\sigma=r$, choose $\epsilon$ sufficiently small and $k$ sufficiently large, and take $\Delta L$ sufficiently small. For $r<a_0$ the lower bound is constant and $\sigma\le L$. Consequently no transformed value has modulus $\sqrt{h_r}$ throughout the arc with parameter $r$. The auxiliary value at $\lambda=0$ stays uniformly outside by taking $\tau$ small, since $|u\cot(u(b-z))|\ge c/b$ for $|z|\le 3RL$. At the positive endpoint the top is alone inside. The same root count as in §5 of the root band proof, with the continuous radius $\sqrt{h_r}$, gives a single simple inside root on the whole upper half-disc in $w$. Denote its transformed value by $g(w)$. It has nonnegative imaginary part, is real analytic across $(0,L)$ and has real limiting values $F(\Phi(w))$ there as $\tau,\rho\downarrow0$. No uniform approximation to lower real levels by the small-clock limit is required.

## 3. A positive kernel for comparing two divided differences

The coordinate
$$
             t=J(w)=w/(1+(w/L)^2)
$$
maps the upper half-disc conformally onto the upper half-plane. Indeed $-L/J(w)=-L/w-w/L$ has that property by the two reciprocal inverse roots in $w/L$. The positive real radius maps increasingly onto $(0,L/2)$. Put $f=g\circ J^{-1}$. Its imaginary part is nonnegative and its real continuation on this interval has real values. The half-plane Herglotz formula used in §2 of [the secant proof](WILSON_SECTOR_SECANT.md) has positive measure supported in
$$
                    (-\infty,0]\ \cup\ [L/2,\infty).
$$
For odd $n\ge3$ and distinct points $t_i\in(0,L/2)$ the divided difference is
$$
  f[t_0,\ldots,t_n]=\sum_{i=0}^n\frac{f(t_i)}
                                    {\prod_{j\ne i}(t_i-t_j)}
     =\int\frac{d\mu(\xi)}{\prod_{i=0}^n(\xi-t_i)}\ \ge0.            \tag{5}
$$
Indeed affine terms vanish and the formula on $(\xi-t)^{-1}$ follows by partial fractions. The integral is absolutely convergent by the Herglotz integrability condition, and $n+1$ is even.

For each $x\in[d,3]$ let $w_x$ be the positive solution of $\Phi(w_x)=x$ in $(0,L)$ and set $t(x)=J(w_x)$. We have $x/4\le w_x\le2x$ by evaluating at those two points, using $a_0\le x$. The function $\Phi$ is increasing on $(0,L)$ and its derivative is between $1/2$ and $2$ on $[w_d,6]$. On the latter interval $J'$ is between $1/2$ and $1$ for large $L$. In particular $t(d)\ge d/8$. Choose
$$
   x_0=d,\qquad x_j=1+\frac{j-1}{n-1}\ (1\le j\le n),\qquad x_*=3,
                 \qquad t_j=t(x_j),\quad t_*=t(x_*).
$$
In either list with first entry $t_0$ or $t_*$ the spacings are bounded below by $c_n>0$. On the support of $\mu$,
$$
           0<\frac{\xi-t_*}{\xi-t_0}\le C/d .
$$
For $\xi\le0$ use $t_*/t_0$, and on the other ray the ratio is at most one. Therefore
$$
          0\le f[t_0,\ldots,t_n]\le (C/d) f[t_*,t_1,\ldots,t_n].
                                                                        \tag{6}
$$
The points and factor are independent of the auxiliary clock. Take its limit and that of the offset in this finite inequality. The limiting samples are precisely (3) evaluated at the corresponding $x_j$.

## 4. Cancellation of the analytic part

Let $w(t)$ be the inverse of $J$ at zero. It is analytic on $|t|<L/2$, with
$$
               w(t)=\frac{2t}{1+\sqrt{1-4(t/L)^2}} .
$$
On $|t|\le L/4$ it has modulus at most $L/2$. Therefore $B(w(t))$ is holomorphic and bounded by $C\Delta L$ there. Its Taylor polynomial of degree $n-1$ approximates it for $|t|\le6$ with error at most $C_n\Delta L^{1-n}$. The actual samples of the first term in (3) are $B(\Phi(w(t_j)))$. By the derivative estimate for $B$ their difference from $B(w(t_j))$ is at most $C\Delta(\sqrt{a_0}+\sqrt\Delta)$, also at $t_*$. Both divided differences annihilate the same polynomial. Hence in either list the analytic term contributes in absolute value at most
$$
                C_n\Delta(\sqrt Z+\sqrt\Delta+L^{1-n}).             \tag{7}
$$
The constant can depend on the chosen $\epsilon$.

The data term in (3) is $O(H(R))$ on the second list and at all but the first entry of the first list. At that first entry its coefficient in (5) is negative since $n$ is odd, and the absolute coefficient is bounded below by $6^{-n}$. Using $K(d)\ge1/2$ and $H(b)\le H(R)$, this contribution is at least $c_n H(Rd)-C_n H(R)$. Now (6)–(7), multiplied by $d$, yield
$$
      Z\le C_n\big[ H(R)+\Delta(\sqrt Z+\sqrt\Delta+L^{1-n})\big].
$$
Absorb $C_n\Delta\sqrt Z$ by $Z/2+C'_n\Delta^2$ and use $\Delta\le1$. This proves (2).

## 5. Choosing the lengths

It suffices to prove (1) for $0<\nu\le1/10$. Suppose there are examples with $A/M^{13/20+\nu}$ unbounded. Pass to an increasing sequence of such ratios. By the [root band estimate](WILSON_ROOT_BAND.md) we must have $M\to\infty$ after passage to a subsequence. In particular we can use $A\ge M^{13/20+\nu}$. Take
$$
          S=M^{1/10+\nu/2},\qquad R=M^{-1/10},\qquad L=M^{\nu/4}.
$$
First choose $p$ strictly between $1/2$ and $(1/10+\nu/2)/(1/5+\nu/2)$ and choose $\epsilon$ sufficiently small for §§1–2 and the sector estimate. This choice can be made before any table. We have $128S\le\min(A/2,T)$ eventually, and
$$
          M S^3/A^2\le M^{-\nu/2},\qquad
             S^{1-p}R^p=M^{(1/10+\nu/2)(1-p)-p/10}.
$$
The last exponent is positive. Thus (2) of the sector estimate gives $H(R/10)=o(M^{-j})$ for every fixed $j$. The short secant length $b=128RL$ obeys all required upper bounds. On the other hand convexity gives $H(y)\ge\epsilon-My$ for $y\ge0$. Testing the definition of $Z$ at $x=\epsilon/(2MR)$ gives
$$
                  Z\ge\epsilon^2/(4MR)=(\epsilon^2/4) M^{-9/10}.
$$
By monotonicity all $x\in[1/10,128L]$ give $xH(Rx)\le128L H(R/10)$, so $d<1/10$ eventually. Finally
$$
 \Delta=128^2 M R^3 L^2/A^2\le128^2 M^{-3/5-3\nu/2}.
$$
In particular $\Delta L\to0$ and $\Delta^{3/2}=o(M^{-9/10})$. Choose a fixed odd $n\ge3$ with $(n-1)\nu/4>1$. The last term in (2) is then also $o(M^{-9/10})$. This contradicts the lower bound for $Z$ and proves (1).

The comparison uses the analytic determinant, gap on the right and an exponentially small vacuum over the distant interval. Convexity alone only supplies the lower test for $Z$. The argument does not establish its input gap for the gauge theory.
