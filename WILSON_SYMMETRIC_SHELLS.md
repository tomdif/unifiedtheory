# A symmetric matrix estimate on four-dimensional annuli

29 December 2026 · Analytic argument for review · [Wilson test](WILSON_MOVING_COLOR_TESTS.md) · [Charge estimate](WILSON_SYMMETRIC_COLOR_CHARGE.md)

## 1. The estimate

This is a deterministic convolution estimate on $\mathbb Z^4$. Indices $i=(x,\mu)$ and $j=(y,\nu)$ label sites and one of four positive axes. Use $h=y-x$, $r=|h|$, $n=h/r$ for $h\ne0$. For a finitely supported list $u_\mu(x)$ of three-vectors let $R(c)e=[e,c]=2 e\times c$. It is skew, with squared Hilbert–Schmidt norm $8|c|^2$. Choose an even nonnegative smooth function supported in $|z|<1/8$, positive near zero. Normalize its values at $z/r$, $z\in\mathbb Z^4$, to get a probability $p_r(z)$ for each real $r\ge1$. Write $u^r=p_r*u$.

Let $10\le d<D/4$ and let $\psi$ be smooth, zero off $[d,D]$, one on $[2d,D/2]$, between zero and one, with $|\psi^{(k)}(r)|\le C_k r^{-k}$ for $k=1,2$. Put $L=\int_0^\infty\psi(r)\,dr/r=\log(D/d)+O(1)$, assumed positive. Define
$$
 \begin{aligned}
    B_{\mu\nu\alpha}(n)&=\delta_{\mu\nu}n_\alpha
                         +n_\mu\delta_{\nu\alpha}-2n_\mu n_\nu n_\alpha,\\
    P_{\mu\nu}(n,U,V)&=n_\nu U_\mu
                     -\tfrac13\sum_\alpha B_{\mu\nu\alpha}(n)V_\alpha,\\
    K_{ij}&=\frac{\psi(r)}{Lr}
                   R\big(P_{\mu\nu}(n,u(x),u^r(x))\big)
                            \quad(h\ne0),\qquad K_{ij}=0\quad(h=0).
 \end{aligned}
$$
Use $\mathscr S K_{ij}=(K_{ij}+K_{ji}^{\top})/2$. Then
$$
 \boxed{\displaystyle
    \sum_{h\ne0}\sum_{x,\mu,\nu}\frac{\|\mathscr S K_{ij}\|_{\rm HS}^2}{r^2}
       \le \frac{8}{L^2}\left(\pi^2 L+O(1)\right)
                                \sum_{x,\mu}|u_\mu(x)|^2.}         \tag{1}
$$
In contrast, the unsymmetrized array from $n_\nu U_\mu$ alone has $2\pi^2 L+O(1)$ in the parenthesis, by the radial sum. We use the second term in $P$ only on spatial frequencies low compared with $1/r$. It is the angular derivative of a test which is zero at the root, so its coefficient is free in that application.

## 2. Frequency estimates

Use Fourier frequency $k\in[-\pi,\pi]^4$ and $q=|k|$. Write $m_r(k)$ for the multiplier of $p_r$. Uniformly for $q>0$,
$$
        |m_r(k)-1|\le C r q,\qquad |m_r(k)|\le C/(r q),
 \qquad |r\partial_r m_r(k)|\le C\min(r q,1/(r q)).                \tag{2}
$$
The coefficients $p_r$ and $r\partial_r p_r$ have size $O(r^{-4})$, support $|z|\le r/8$, and first spatial differences $O(r^{-5})$. Indeed the normalizing denominator is comparable to $r^4$ and its first two radial derivatives are $O(r^{4-k'})$ for order $k'=1,2$. Subtraction of the constant mode gives the bounds growing with $q$, since the derivative has zero sum. One summation by parts along a largest frequency component gives the other bounds. In particular
$$
  \sum_{h\ne0} r^{-4}\sum_x |r\partial_r u^r(x)|^2
                                           \le C\sum_x |u(x)|^2.   \tag{3}
$$
For this use Plancherel and sum (2) squared over dyadic shells. At zero frequency the derivative vanishes.

We will use two facts for any fixed smooth polynomial in $n$ denoted by $F(n)$. On $d\le r\le t\le D$ the sum of $r^{-4}F(n)$ equals
$$
      \log(t/d)\int_{S^3} F(n)\,dS(n)+O_F(1).
$$
This follows by comparing unit cells to the integral, as the first derivatives away from the origin are $O_F(r^{-5})$ and the boundary cells cost $O_F(1)$. Inserting $\psi^2$ only changes the answer by a bounded amount. On any dyadic subannulus $b\le r\le 2b$ cut by arbitrary lower and upper radii, the absolute value of the sum of $r^{-4}F(n)\psi^2 e^{ik\cdot h}$ is bounded by $C_F/(b q)$ for $q>0$. Indeed the first differences cost $O_F(b^{-5})$ per interior site, and the jump costs $O_F(b^{-4})$ at $O(b^3)$ sites. Apply the same frequency-direction summation by parts.

## 3. Two contributions with the same leading constant

Use Plancherel in $x$ for each $h$, suppressing the common factor $8/L^2$ and the weight $\psi^2/r^4$. Work in one of the three color components, with $c\in\mathbb C^4$ its Fourier vector. Transposition of $R$ and reversal of $n$ each produce a minus sign, so the squared norm to sum over $\mu,\nu$ is that of
$$
             \tfrac12(P(n,c,m_r c)+e^{ik\cdot h}P(n,c,m_r c)^\top).
$$
For $rq\le1$, replace $m_r$ and the phase by one. The error in squared norms is $O(rq)|c|^2$, summing to $O(|c|^2)$ after weighting. For $q=0$ this is exact on the whole range. To compute the angular integral replace $-1/3$ in $P$ by $t$. The symmetric matrix is
$$
          \frac{1+t}{2}(c n^\top+n c^\top)
                        +t(n\cdot c)(I-2nn^\top).
$$
For $c$ parallel to $n$ its squared norm is $(1+3t^2)|c|^2$, and for $c$ perpendicular to $n$ it is $(1+t)^2|c|^2/2$. These two outputs are orthogonal even for complex coefficients. The angular mean, by $\mathbb E_n|n\cdot c|^2=|c|^2/4$, is
$$
         \left(\tfrac58+\tfrac34t+\tfrac98 t^2\right)|c|^2
                 =\left(\tfrac12+\tfrac18(1+3t)^2\right)|c|^2 .
$$
The choice $t=-1/3$ gives $|c|^2/2$.

For $rq>1$ replace $m_r$ by zero at a total weighted error $O(|c|^2)$ by (2). The squared norm of $(cn^\top+e^{ik\cdot h} n c^\top)/2$ is
$$
             \tfrac12|c|^2+\tfrac12\cos(k\cdot h)|n\cdot c|^2 .
$$
The oscillatory term costs $O(|c|^2)$ after summation by the second annular estimate of §2 and the geometric sum from $b\gtrsim 1/q$. Thus both frequency ranges give the factor $1/2$ on their respective logarithmic lengths, uniformly in $k$. The total length is $L+O(1)$ and $|S^3|=2\pi^2$. Integrate over frequencies and sum over colors to obtain (1).

## 4. Realizing the matrix by vertex differences

Let $H(r)=\int_r^\infty\psi(t)\,dt/t$. Define a matrix at displacement $h$ by
$$
  A_{x\mu}(h)=
    \frac{H(r)}{L}R(u_\mu(x))
    +\frac{\psi(r)}{3L}\,n_\mu\sum_\alpha n_\alpha R(u_\alpha^r(x)).
                                                                    \tag{4}
$$
Take the angular part zero for $r<d$. The value at zero is $R(u_\mu(x))$. For the forward edge in direction $\nu$,
$$
 \sum_{x,\mu,\nu,h}\!
   \frac{\|A_{x\mu}(h)-A_{x\mu}(h+\hat\nu)-K_{ij}\|_{\rm HS}^2}
        {1+r^2}
                        \le \frac{C}{L^2}\sum_{x,\mu}|u_\mu(x)|^2 . \tag{5}
$$
Indeed minus the continuum derivative gives $K$ when the derivative lands on $H$ or on $n_\mu n_\alpha$, since $r\partial_\nu(n_\mu n_\alpha)=B_{\mu\nu\alpha}$. The derivative of $\psi$ costs $C/(Lr)$ in $\ell^2_x$ operator norm on two bounded-ratio annuli. The term differentiating $p_r$ is covered by (3). The Taylor error of replacing a derivative by a unit difference is at most $C/(Lr^2)$ in operator norm on $d-1\le r\le D+1$, by two differentiations including the normalizer of $p_r$. After squaring all these terms have the asserted summable costs. The angular part alone satisfies the corresponding difference estimate for the second term of $K$ by the same calculation.

In (1) and (5) replacing $r^{-2}$ on the annulus by inverse squared midpoint distance changes leading estimates by a factor $1+O(1/d)$, since tails differ from midpoints by half a unit. Restricting the lists to a cube and extending them by zero preserves the bounds. A common orthogonal frame for all vertices of the cube may be chosen separately for each configuration, since (1) is deterministic.

