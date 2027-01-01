# A probability law comparing the two energy and momentum spectra

29 December 2026 · Proof for review · [Limit hypotheses](WILSON_CLOCK_CONE_LIMITS.md) · [Filling the mass shell](WILSON_SOFT_CONTINUUM_CONE.md)

## 1. A positive representation on a fixed spectator slice

Use the notation and assumptions of [the limiting comparison (3)](WILSON_CLOCK_CONE_LIMITS.md#2-an-inequality-on-the-actual-limiting-supports). Fix a point of $\mathcal S_c^+$ in either row of the comparison, and write
$$
       V=a+i b=\mathcal E_c-iP(u),\qquad
       X=h\mathcal E_d,\quad Y=P'(w),\qquad a>0 .
$$
Here $b$ denotes a signed imaginary part, unrelated to any coupling. Write $p_\perp$ for the two spectator momenta of the fixed point. For $r>0$ define the probability law
$$
        K_{r,s}(dt)=\frac{r\,dt}{\pi(r^2+(t-s)^2)}
$$
on the real line. There exists a probability law $\lambda$ on points $(X,Y)$ of the **positive** spectrum in clock $d$ with **exactly** the same spectator momenta and with
$$
  \boxed{\displaystyle
       2K_{a,b}(dt)=\int K_{X,0}(dt)\,d\lambda(X,Y)+\lambda_Y(dt).} \tag{1}
$$
Here $\lambda_Y$ is the signed-coordinate marginal, a positive measure on the full real line. The auxiliary law need not equal any mixed spectral measure. Both the restriction of its support and the equality of measures matter.

To prove this use the compactified line $\widehat{\mathbb R}=\mathbb R\cup\{\infty\}$ with one point at infinity. For $r=0,\infty$ define $K_{0,0}=\delta_0$ and $K_{\infty,0}=\delta_\infty$. Then $r\mapsto K_{r,0}$ is weakly continuous on $[0,\infty]$, as is seen by scaling a single standard Cauchy variable. The real parts of bounded analytic functions continuous on the compactified closed right half-plane give a uniformly dense set of continuous real boundary data $f(t)=\Re G(it)$. Indeed the map $(v-1)/(v+1)$ sends this boundary to the unit circle and real parts of polynomials give all real trigonometric polynomials. Their harmonic extensions are the Poisson averages against $K_{r,s}$ at $r+is$, by the disk Poisson formula or the change of variables in that formula.

Take the other clock with spectators in a ball of radius $1/n$ about $p_\perp$, positive energy only. Let $C_n$ be the closure of its $(X,Y)$ values in $[0,\infty]\times\widehat{\mathbb R}$. By [the localized comparison](WILSON_CLOCK_CONE_LIMITS.md#3-removing-the-zero-atom-and-fixing-spectators), for every real continuous $f$ on the compactified line,
$$
          2K_{a,b}(f)\ \le\
             \max_{(X,Y)\in C_n}\{K_{X,0}(f)+f(Y)\}.
$$
The sets are nonempty nested compacta, so the inequality holds with their intersection $C$. The image of the probabilities on $C$ under the right side of (1) is compact and convex in the weak topology of measures. If $2K_{a,b}$ were outside this image a continuous real $f$ would strictly separate them, contradicting the inequality. This proves the representation on $C$.

The left side has no atoms at zero or infinity. By positivity, $\lambda$ gives no weight to $X=0$ or $X=\infty$, or to $Y=0,\infty$. Every point of $C$ with $0<X<\infty$ comes from the other clock at exactly $p_\perp$ by taking a sequence with shrinking spectator error and using closedness at finite positive energy. In both rows the remaining variables are determined by $X,Y,p_\perp$. The bounds from [the limiting cones](WILSON_CLOCK_CONE_LIMITS.md#1-measures-and-assumptions) give $|Y|\le X$ and $|b|\le a$. Thus no compactification point is being used as a physical point.

## 2. An integrated bound on the mass

The **same** probability satisfies
$$
       \boxed{\displaystyle
          \int (X^2-Y^2)\,d\lambda\ \le\ 2(a^2-b^2).}                \tag{2}
$$
No finite second moment of $X$ or $Y$ separately is assumed. To prove this, for $1<\alpha<2$ choose $0<d\le1/2$ small enough that
$$
             c_d^{-\alpha/d}\,|\cos(\pi\alpha/2)|<1,
                         \qquad c_d=\cos(\pi d/2).
$$
This is possible since $d^{-1}\log c_d\to0$. Use principal powers in
$$
       T_M(v)=v(1+(v/M)^d)^{-1/d},\qquad
                         G_M(v)=T_M(v)^\alpha,\qquad M>0 .
$$
This function is analytic in the open right half-plane and continuous on its one-point compactified closure, with $G_M(\infty)=M^\alpha$. The argument of $T_M$ has the same sign as the argument of $v$ and no larger magnitude. Projection of $1+(v/M)^d$ onto the ray of $(v/M)^d$ gives
$$
                  |T_M(v)|\le c_d^{-1/d}T_M(|v|).
$$
Since $T_M$ is increasing on the nonnegative reals, for $|Y|\le X$ we have
$$
       G_M(X)+\Re G_M(iY)
            \ \ge\ (1-c_d^{-\alpha/d}|\cos(\pi\alpha/2)|)\,G_M(X)
            \ \ge\ 0 .
$$
Use the real boundary data of this function in (1). The integral of the displayed left side is exactly $2\Re G_M(V)$. By Fatou as $M\to\infty$,
$$
       \int (X^\alpha+\cos(\pi\alpha/2)|Y|^\alpha)\,d\lambda
                                \le 2\Re V^\alpha .
$$
All the integrands are again nonnegative. Fatou as $\alpha\uparrow2$ proves (2). This procedure avoids an indeterminate subtraction of divergent second moments.

## 3. A first moment and an odd part

We also have
$$
 \int X\,d\lambda=2a,\qquad \int Y\,d\lambda=2b,\qquad
 \int X^{3/2}\,d\lambda\ \le\
       \frac{2|V|^{3/2}}{1-1/\sqrt2}\ \le\ 12a^{3/2}.             \tag{3}
$$
The last estimate follows from the preceding argument at $\alpha=3/2$ and $|V|\le\sqrt2 a$. Apply (1) with the real parts of the functions $v/(1+v/M)$ and $-iv/(1+v/M)$. Their absolute values are at most $|v|$ in the closed right half-plane. Thus dominated convergence is available as $M\to\infty$, using $|Y|\le X$ and the last estimate. Taking limits of the harmonic values gives the two equalities. One must apply the Poisson formula before taking this limit.

Since $K_{X,0}$ is even, the odd part of (1) is especially simple. Writing the reflected marginal as the pushforward $\check\lambda_Y(B)=\lambda_Y(-B)$, one has
$$
       (\lambda_Y-\check\lambda_Y)(dt)
          =\frac{8abt}{\pi((t-b)^2+a^2)((t+b)^2+a^2)}\,dt .       \tag{4}
$$
In particular on any fixed closed interval $I\subset(0,\infty)$ of positive length and with $0<|b|\le a\le1$,
$$
          \lambda\{\operatorname{sgn}(b)Y\in I\}\ge c_I a|b|,
 \qquad c_I=\frac{8|I|\min I}{\pi((\max I+1)^2+1)^2}>0.          \tag{5}
$$
Use positivity on the opposite interval. In contrast, at $b=0$ the odd part gives no such bound. If $X\ge x_0>0$ holds $\lambda$-almost surely then (1) shows that $\lambda_Y$ has a real analytic density on the whole real line. Indeed subtract the Poisson average on the right from the left. The integral of the density extends holomorphically to $|\Im t|<x_0$ by the bound on $X$ and the partial fraction decomposition. The initial density has the corresponding extension for $|\Im t|<a$. This nonnegative real analytic density has integral one and cannot vanish on any nonempty interval. We will use this fact at a strictly positive lower edge.

The [mass-shell argument](WILSON_SOFT_CONTINUUM_CONE.md) uses (2) and (3) to compare infima and (4)–(5) to prevent a gapless spectrum from missing a light ray. The representation is a consequence of positivity and the comparison of clocks. It asserts no symmetry relating form factors on the resulting shell.

