# Turning a speed deficit in one band into a narrow cone

29 December 2026 · Proof for review · [Gap implication](WILSON_SPEED_ANNULUS.md) · [Analytic test inequality](WILSON_NARROW_CONE.md#1-an-inequality-for-analytic-tests)

## 1. Two scales and four tests

Use the second row of [the clock table](WILSON_CROSS_CLOCK_SPECTRUM.md#2-two-choices-of-coordinates), reading from the ordinary time clock $t$ into the diagonal clock $c=t+x_1$ with wall direction $u=t-x_1$. Put
$$
 \begin{aligned}
    X=e^{-2E_t},\quad W=e^{2i p_1},\quad x=1-X,\quad y=|1-W|,\\
    z=e^{-E_c+i p'(u)},\qquad x'=1-e^{-E_c},\quad
                         y'=|1-e^{ip'(u)}|.
 \end{aligned}
$$
Fix $0<\lambda<1$, choose any $0<\delta\le1/2$ with
$$
      c_\delta=\cos(\pi\delta/2)\ge\lambda^\delta,
        \qquad R=(512/\delta)^{1/\delta}.
$$
Such choices exist since the cosine has zero derivative at zero while $\log\lambda<0$. Choose $0<H\le1/2$ and set
$$
                   \epsilon=H/R,\qquad l=H/(2R^2).
$$
The hypothesis on the ordinary joint spectrum is
$$
                    l<x<H\quad\Longrightarrow\quad y\le\lambda x.  \tag{1}
$$
The conclusion for the diagonal joint spectrum is
$$
            \boxed{\displaystyle x'\le l\quad\Longrightarrow\quad
                                           y'\le x'/16.}           \tag{2}
$$

For $\alpha=4,8,16,32$ consider
$$
      F_\alpha(\zeta)=
          \left(\frac{v^\delta}{1+v^\delta}\right)^{\alpha/\delta},
                           \qquad v=(1-\zeta)/\epsilon .
$$
These functions are analytic in the open disk and continuous on its closure, with value zero at one. Use principal arguments on the right half-plane. For $s=v^\delta$ put $U=s/(1+s)$. If $s\ne0$, its argument and that of $U$ have the same sign with $|\arg U|\le|\arg s|\le\delta\pi/2$, and
$$
                |U|\le\frac{|s|}{|s|+c_\delta}.                    \tag{3}
$$
For the magnitude use the projection of $1+s$ onto the ray of $s$. The real argument $\zeta=X$ gives $s=(x/\epsilon)^\delta$ and $U$ nonnegative.

## 2. A sign on the entire ordinary spectrum

We claim for each of these functions that
$$
                  F_\alpha(X)+\Re F_\alpha(\bar W)\ge0.            \tag{4}
$$
For $l<x<H$ this follows at once from (1) and (3), since $(y/\epsilon)^\delta\le c_\delta(x/\epsilon)^\delta$. We check the two other regions without a speed hypothesis.

**High energies.** If $x\ge H$, then $(x/\epsilon)^\delta\ge512/\delta$. Suppose $\Re F_\alpha(\bar W)<0$. In (3) for $\zeta=\bar W$ one must have $|\arg U|\ge\pi\delta/(2\alpha)$. Thus
$$
        1/|s|\ \ge\ 1/|1+s|=|1-U|
                       \ \ge\ |\sin(\arg U)|\ \ge\ \delta/\alpha .
$$
It follows that $|U|\le (1+c_\delta\delta/\alpha)^{-1}\le(1+\delta/512)^{-1}$. This is bounded by $U$ at the real argument $X$. Taking powers proves (4).

**Low energies.** If $x\le l$, then $y\le2x$ by the one-component dispersion bound. Indeed writing $q=e^{-E_t}$ we have
$$
             y\le 2|1-e^{ip_1}|\le 2(1-q)/\sqrt q,\qquad
                      x=(1-q)(1+q).
$$
Here $q\ge\sqrt{1-l}>9/10$. For $y>0$, at $\zeta=\bar W$ the angle of $v$ in absolute value is $\pi/2-\arcsin(y/2)$. Moreover $|s|=(y/\epsilon)^\delta\le\delta/512$, so $|\arg(1+s)|\le|s|$ since $\Re s\ge0$. Thus
$$
            \left|\frac{|\arg U|}{\delta}-\frac\pi2\right|
                        \le\arcsin(y/2)+1/512<1/50 .
$$
For the last bound $l<1/1000$ suffices. The four $\alpha$ are multiples of four at most 32. The real part of $U^{\alpha/\delta}$ is nonnegative because its phase differs up to sign from a multiple of $2\pi$ by less than $32/50$. At $y=0$ the value is zero. This proves (4), also when both spectral variables come from the invariant sector.

## 3. Four angle restrictions in the diagonal spectrum

Use the lower version of [the analytic comparison (2)](WILSON_NARROW_CONE.md#1-an-inequality-for-analytic-tests) with (4). Then $\Re F_\alpha(z)\ge0$ at every diagonal spectral point of finite energy. By the same one-component dispersion bound there,
$$
       e^{-E_c/2} y'\le x',\qquad
       |\arg(1-z)|\le\pi/4,\qquad |1-z|\le\sqrt2\,x'.
$$
The middle assertion at $z\ne1$ follows from $|\Im z|\le e^{-E_c}y'\le x'$ and $\Re(1-z)\ge x'$. The last follows by squaring. At $z=1$ (2) already holds.

For $z\ne1$ put $\theta=|\arg U|/\delta$ using $\zeta=z$ in the filter. Then $0\le\theta\le\pi/4$. The four inequalities say $\cos(4\theta),\cos(8\theta),\cos(16\theta),\cos(32\theta)\ge0$. Each successively halves the possible interval starting at zero since the next argument ranges over $[0,\pi]$. Thus $\theta\le\pi/64$.

If $x'\le l$, then $|(1-z)/\epsilon|^\delta\le\delta/512$. Restoring the argument of $1+s$ as in §2 shows that
$$
            |\arg(1-z)|\le\pi/64+1/512 .
$$
To convert this to the desired chord bound, write $q'=1-x'$. For $0<x'\le l<1/1000$,
$$
          \tan|\arg(1-z)|
            = \frac{q' y'\sqrt{1-(y')^2/4}}{x'+q'(y')^2/2}
                       \ge \tfrac{49}{50}\frac{y'}{x'} .
$$
Use $q'(y')^2\le(x')^2$ and $q'\ge999/1000$. On the other hand $\tan(\pi/64+1/512)<11/200$ by $\pi<22/7$, $\sin t\le t$ and $\cos t\ge1-t^2/2$. Since $(50/49)(11/200)<1/16$, this proves (2).

