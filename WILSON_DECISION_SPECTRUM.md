# An operator estimate from the first two lags of binary decisions

27 December 2026 (New York) · Proof for review · [Application to the four cuts](WILSON_TWO_RESAMPLINGS.md) · [Constants and checks](WILSON_DECISION_BOUNDS.md)

## 1. A uniform bit assumption

Let $T$ be a reversible Markov transition on a probability space with nonnegative spectrum, varying along any sequence. Use the stationary pairing on real $L^2$. Define
$$
 \begin{aligned}
   D(f)&=\langle f,(1-T) f\rangle,\qquad
   m_k(f)=\langle f,T^k(1-T)f\rangle ,\\
   Q_N(f)&=\langle f,(T-T^{N+1})f\rangle=\sum_{k=1}^N m_k(f).
 \end{aligned}
$$
In particular $D=m_0$ and $m_k\ge m_{k+1}\ge0$. For every bit $u=\mathbf1_E$ assume
$$
                m_1(u)\le d D(u)+o(1)                             \tag{1}
$$
uniformly over the sets, with $d>0$ fixed. This concerns the excess of the two-step over the one-step disagreement. No assumption is made on the spectrum arbitrarily close to one. We obtain a bound on the supports of weak limits of spectral measures of **arbitrary sequences** of real readings bounded by one. Write $r$ for a number such that all these limits give zero mass to $(r,1)$. An atom at one is allowed.

Put
$$
        c=\frac{\pi}{\sqrt2}\sqrt{d(1+4d/3)} .
$$
Provided $c<1$, the following is a valid starting bound:
$$
        \alpha=\frac{2d}{1-c},\qquad b=\frac{\alpha}{1+\alpha},
                  \qquad r=2b(1+\log(1/b)).                       \tag{2}
$$
Whenever $r<1$ one can update it. With $k=2$ for (1) on bits only, or $k=1$ if (1) holds also on readings taking values in $\{-1,0,1\}$, another valid bound is
$$
        b'=\frac{d}{1-r+d},\qquad
                 r'=k b'\left(1+\log\frac{2}{k b'}\right).         \tag{3}
$$
The update can be repeated any fixed finite number of times. All claims remain valid for subspaces given by a sub-$\sigma$-algebra preserved by $T$. One works on that record throughout.

## 2. An estimate after one smoothing

Take $h=T u$ with $u$ a bit, so $0\le h\le1$. For $E_t=\{h>t\}$ put
$$
             A(h)=\int_0^1\sqrt{D(\mathbf1_{E_t})}\,dt .
$$
A useful estimate with the rough decision $u$ on the right is
$$
                \boxed{\quad A(h)^2\le c D(u)+o(1) .\quad}         \tag{4}
$$
The error is uniform in $u$. For a stationary pair $X,Y$ with transition $T$, let $a=h(X)$, $b_0=h(Y)$, and $W(t)=\int_0^t\sqrt{v(1-v)}\,dv$. Weighted Schwarz gives
$$
    A(h)^2\le
        \left(\int_0^1\frac{dt}{\sqrt{t(1-t)}}\right)
        \int_0^1 \sqrt{t(1-t)}D(\mathbf1_{E_t})\,dt
        =\tfrac\pi2\mathbb E|W(a)-W(b_0)|.
$$
Write $J$ for the average of $W'$ on the interval with these endpoints, using the derivative at equality. Then
$$
    J^2\le \frac{a(1-a)+b_0(1-b_0)}2+\frac{(a-b_0)^2}6 .
$$
Indeed square the average using Jensen and integrate the quadratic exactly. Now
$$
    \mathbb E (a-b_0)^2=2m_2(u),\qquad
                   \mathbb E a(1-a)=D(u)+m_1(u).
$$
The second identity uses $u^2=u$ and preservation of the integral. Apply Schwarz to $\mathbb E[|a-b_0|J]$ to obtain
$$
       A(h)^2\le \frac{\pi}{\sqrt2}
           \sqrt{m_2(u)\big(D(u)+m_1(u)+m_2(u)/3\big)} .
$$
Since $m_2\le m_1$, (1) proves (4) by uniform continuity on bounded intervals. This avoids dividing an absolute error by a small event probability.

## 3. Summing the losses on bits

For **each fixed** $N\ge0$ we claim
$$
               Q_N(u)\le\alpha D(u)+o_N(1)
                    \quad\text{for all bits }u,                   \tag{5}
$$
with the same $\alpha$ in (2). This holds for $N=0,1$. For the induction, positivity of $T-T^{N+1}$ gives the triangle inequality in its seminorm. Use the layer integral for $h=T u$, then (5) and (4):
$$
  \sqrt{Q_N(h)}
       \le\int_0^1\sqrt{Q_N(\mathbf1_{E_t})}\,dt
       \le\sqrt\alpha\,A(h)+o_N(1).
$$
One can use simple-function approximation or integrate the quadratic pairing and bound the off-diagonal entries by Schwarz. Since $m_i(h)=m_{i+2}(u)$, this implies
$$
     Q_{N+2}(u)=m_1(u)+m_2(u)+Q_N(h)
          \le (2d+\alpha c)D(u)+o_{N+2}(1).
$$
The identity $2d+\alpha c=\alpha$ proves (5). In addition $D(u)+Q_N(u)=\langle u,(1-T^{N+1})u\rangle\le\|u\|^2$, so
$$
               Q_N(u)\le b\|u\|^2+o_N(1)                           \tag{6}
$$
where $b=\alpha/(1+\alpha)$. No uniform limit in $N$ has been used.

## 4. From bits to the spectrum

Suppose (6) holds for each fixed $N$. For a real $|f|\le1$ use the signed layers
$$
      u_t=\mathbf1_{\{f>t\}}-\mathbf1_{\{f<-t\}},\qquad
         p(t)=\Pr(|f|>t),\quad f=\int_0^1 u_t\,dt .
$$
By the triangle inequality in the seminorm and Schwarz on the two disjoint bit masses,
$$
       Q_N(u_t)\le k b\,p(t)+o_N(1),\qquad k=2 .
$$
If (6) holds on three-valued readings one can use $k=1$ directly. For $K_N=T-T^{N+1}$ this gives
$$
 |\langle u_t,K_N u_s\rangle|\le k b\sqrt{p(t)p(s)}+o_N(1).
$$
There is a second bound, $2p(t)$, by the sup norm of $K_N u_s$. Both error assertions are uniform. For $R\ge1$ integrate the first bound on $1/R\le s/t\le R$. Put $g(v)=e^v\sqrt{p(e^v)}$, extended by zero for $v>0$. Its squared norm is $\|f\|^2/2$. The integral on this region is bounded by $k b\,2\log R\,\|g\|^2+o_N(1)$ by Schwarz on the translates in the log variable. On the two remaining regions use $2p(t)$ on $s<t/R$ and its transpose. This costs $4\int_0^1 t p(t)\,dt/R$. Thus
$$
       Q_N(f)\le (k b\log R+2/R)\|f\|^2+o_N(1).
$$
Taking $R=2/(k b)$ gives $r=k b(1+\log(2/(k b)))$. In particular (2) holds as a quadratic estimate on each fixed $N$.

To get support, fix a weak limit $\mu$ of spectral measures of bounded $f$ on $[0,1]$. Apply the last estimate to $p_0(T)f$ for each real polynomial $p_0$, scaling it to the unit sup bound by the sum of absolute coefficients. These are still bounded sequences of readings. Pass first to the subsequence limit and then let $N\to\infty$:
$$
              \int_{[0,1)} x\,|p_0(x)|^2\,d\mu(x)
                           \le r \int_{[0,1]} |p_0(x)|^2\,d\mu(x).
$$
Continuous functions supported inside $(r,1)$ are uniformly approximable by polynomials. This proves the support assertion. The measure at one need not be zero. Fixing $N$ before the limit in the quadratic estimate is essential.

## 5. Improving the bound

Given any such $r<1$, take spectral limits on a sequence of bits, or of three-valued readings if (1) holds for those. For the function $x(1-x)$ the atom at one again drops out. Thus
$$
       (1-r)\int_{[0,1)} x\,d\mu
           \le \int x(1-x)\,d\mu \le d\int (1-x)\,d\mu .
$$
Rearranging gives $\int_{[0,1)} x\,d\mu\le b'\mu([0,1))$ with $b'=d/(1-r+d)$. For every fixed $N$ the integral of the continuous function $x-x^{N+1}$ is no larger than this. Consequently (6) holds on the indicated class with $b'$ replacing $b$, by compactness of measures of mass at most one and passage to a violating sequence if necessary. Apply §4 with this new bound and the indicated $k$. This proves (3).

The proof tests the two actual lags in (1) only. Powers at arbitrary $N$ enter the analysis of that hypothesis, with no need to assume control at those later lags.
