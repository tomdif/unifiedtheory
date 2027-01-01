# Adding a pair to a single triangular convolution

28 December 2026 · Elementary inequality · [Earlier floor condition](WILSON_FOLDED_CONVOLUTION.md) · [Seven-copy argument](WILSON_SEVEN_FOLD_RIGIDITY.md)

## 1. Inequality

On a compact abelian group with probability Haar measure take bounded nonnegative functions $u,v,w,g$ and write $\tilde g(x)=g(-x)$, $\bar g=\int g$. For $H>0$ suppose $u,w\le H$. Then
$$
 \boxed{\displaystyle
 H^2\bar v\,(u*v*w*g*\tilde g)(0)
              \ \ge\ [\,\bar g\,(u*v*w)(0)\,]^2 .}                \tag{1}
$$
There is no lower bound on any of the functions. In particular $g$ can be supported in a different subgroup from all three of the first functions. This estimate requires a triangle of positive average weight at the closing of interest.

Write $P=u*v*w$. For group variables $x,y$ put
$$
             F_{a,b}(x)=u(x-a)w(b-x).
$$
Using the bound on $u,w$ gives
$$
 \begin{aligned}
 H^2 P(x-y)
   &=H^2\int u(x-a)v(a-b)w(b-y)\,da\,db\\
   &\ge\int F_{a,b}(x)F_{a,b}(y)v(a-b)\,da\,db .
 \end{aligned}
$$
Multiply by $g(x)g(y)$ and integrate both ends. The left becomes $H^2(P*g*\tilde g)(0)$ and the right becomes
$$
             \int v(a-b)\left[\int g(x)F_{a,b}(x)\,dx\right]^2da\,db .
$$
The weight has mass $\bar v$. The integral of the inner bracket with this weight is $\bar g P(0)$ by translation. Cauchy–Schwarz gives (1), also for $\bar v=0$.

## 2. An odd number of factors

For an even function $f\ge0$ with mean one, $f\le H$, choose $u=v=w=f$ and $g=f^{*k}$ with $k\ge1$. Then
$$
                   f^{*(2k+3)}(0)\ge H^{-2} f^{*3}(0)^2.          \tag{2}
$$
This is uniform in $k$. Iterating an estimate with a new loss for each pair is unnecessary. The same argument permits different functions on the added pair. In particular, with nonnegative even $m_I,m_J$ use $g=m_I*m_J$ to obtain
$$
    (P*m_I*m_J*m_I*m_J)(0)
          \ge \frac{P(0)^2}{H^2\bar v}(\bar m_I\bar m_J)^2         \tag{3}
$$
when $\bar v>0$. This is what allows the two-node moment test with an **odd** power of the reflected kernel. A positive mass for $f$ alone cannot replace the three-fold value. On a group with a quotient of order two, a density supported on its nonzero coset has all odd convolution values zero at the identity.
