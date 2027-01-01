# The small-size end of a limiting Wilson pressure family

23 December 2026 AST · Conditional proof for review · [Terminal pressure test](WILSON_SYM27_TERMINAL_TEST.md) · [Refined trace](WILSON_SYM27_REFINED_TRACE.md) · [Eight levels](WILSON_SYM27_EIGHT_STATES.md)

## 1. Running to an intermediate scale

Use the running and trace hypotheses of the linked notes, with $d=2^k$ ticks per length unit and $b_k$ in one fixed compact interval of sufficiently large parameters. Put
$$
                 \kappa=\frac{11\log2}{3\pi^2},\qquad
                 \beta_0=\kappa/\log2 .
$$
Here $\beta_0$ denotes a slope for the Wilson coefficient with these conventions. The compensated increments give, uniformly for $0\le q\le k$,
$$
             b_{k-q}= b_k+\kappa q+O(1+\log(1+q)).                    \tag{1}
$$
Indeed sum the errors $O(1/b_j)$ using $b_{k-r}\ge b_k+\sigma r-C$ and the fixed large threshold. Undo the bounded compensators only at the two ends. This argument also works with an unbounded $b_k$, with error $O(1+\log(1+q/b_k))$.

There is an immediate extension of the small-box results in terms of the *earlier* variables. At any earlier level with coefficient $b$ large one can choose the spatial side there to be $2^r m_0$ with $m_0$ a fixed sufficiently large integer. If the run continues $r$ steps to $b'$ still tending to infinity, the eight-level estimate uses $\sqrt{b'}$, even for exponentially large sides in earlier units. One has $b'=b-\kappa r+O(1+\log(1+r/b'))$. This follows just by using the result at the later level on the same original lattice, with no uniform extrapolation of the fixed-$m_0$ proof. It does **not** enter the region of bounded or decreasing $b'$ beyond the weak-coupling construction.

There is also an obstruction covering **all smaller possible seed cubes**. Fix $m_0$ and take the terminal interval sufficiently high for
$$
                      n'\gamma_B(n')<1/25,\qquad n'=2^k m_0          \tag{2}
$$
by [the eight-level estimate](WILSON_SYM27_EIGHT_STATES.md), uniformly in allowed $k$ (or just for large $k$). If the [aspect test](WILSON_ASPECT_SEED.md) held at any eligible even $n\le n'$ and any integer $a\le n/2$, it would give $\gamma_B(n')\ge1/(25n)$, contradicting (2). This rules out all such tests together, including at sides with no useful dyadic division. In bare units the obstructing side satisfies
$$
                   \log n'=(3\pi^2/11)B+O(1+\log B)
$$
at fixed terminal interval. This is an obstruction to a sufficient criterion, with no inference that the infinite-volume excitation energy is upper bounded by the finite-volume one.

## 2. Every fixed time aspect in the ultraviolet

Take any limiting rectangular table $F$ of (3) of the terminal test. Use $m>0$ for the real spatial side and define
$$
  h(m)=\eta_0(m,m,m),\quad E_j(m)=h(m)-\eta_j(m,m,m),\quad
  z_m(L)=\sum_j e^{-Lm E_j(m)},\quad b(m)=\beta_0\log(1/m).
$$
In this note the argument of $z_m$ is the *aspect* $L$. As $m\downarrow0$, uniformly on compact subintervals of $0<L<\infty$ and over these tables,
$$
 \begin{split}
 z_m(L)&=b(m)^{3/2}\log b(m)\ A(L)\,[1+O(1/\log b(m))],\\
 A(L)&=\frac{L^{-9/2}}{2^{9/2}\sqrt\pi}
      \prod_{p\in\mathbb Z^3\setminus\{0\}}(1-e^{-2\pi L|p|})^{-6}.
                                                                    \tag{3}
 \end{split}
$$
To prove this choose $q=q(m)$ so that $b(m)^\omega\le 2^q m<2 b(m)^\omega$, for $\omega$ of the refined trace proof. At fixed $m$ pass along the extraction with spatial side $n/d\to m$, time $s/d\to Lm$. For large $k$ we can stop at $k-q$. By (1),
$$
               b_{k-q}= b(m)+O(1+\log b(m)).
$$
Thus $n/2^{k-q}$ is within the range of (1) of the refined trace proof. Use its statement for general integer $n,s$. The uniform error there, replacement of $b_{k-q}$ by $b(m)$, and convergence of the normalized traces in §3 of the terminal test give (3). The same argument gives the factor $\log(b(m)/L^3)$ in place of $\log b(m)$ for $L_0\le L\le b(m)^{\omega/2}/2$.

For comparison, on dyadic sequences $m=m_0 2^{-q}$ with fixed $m_0$ sufficiently large, put $n=2^{k-q}m_0$ exactly before taking the extraction. The eight-level result at $k-q$ gives
$$
 \frac{-\log (m E_i(m))}{\sqrt{b(m)}}\longrightarrow S_\infty
      \quad(1\le i\le7),\qquad
 \limsup_{q\to\infty}\frac{-\log (m E_8(m))}{\sqrt{b(m)}}\le0 .         \tag{4}
$$
Here $S_\infty$ is the integral in [the flat potential calculation](WILSON_SYM27_FLAT_POTENTIAL.md), approximately $6.23186228$. Use (1) with this $q$, and first pass $k\to\infty$ at fixed $q$ using the uniform inequalities with an arbitrary tolerance. A missing eighth excitation satisfies the last upper bound by convention. Equations (3) and (4) resolve different scales of the spectrum. In particular the energies in (4) grow in absolute units as $m$ decreases even while their products with $m$ tend to zero.

## 3. Recovering the missing vacuum term by scale integration

The Perron normalization in (3) hides the finite-size correction to the vacuum pressure. Symmetry in the four axes determines this correction at small $m$. Put
$$
 G(m)=F(m,m,m,m),\qquad c(m)=m h(m),\qquad
 e(m)=-\partial_L\log z_m(L)|_{L=1},\qquad
 S(m)=\log z_m(1)+e(m).
$$
In particular $S$ is the Shannon entropy of the equal-side normalized transfer probabilities, counting multiplicities. The estimate (2) of the terminal test implies $G(m)/m^4\to0$ as $m\to\infty$, uniformly. Here are details of this last fact. In any one direction the grid function $x p_d(x,\ldots)$ is convex with limiting slope $p_d(\infty,\ldots)$. For a fixed grid value $r$ and $x\ge r$ the excess $p_d(x,\ldots)-p_d(\infty,\ldots)$ is thus bounded by $r p_d(r,\ldots)/x$. Use a fixed dyadic $r$, all spectators at least $r$, and sum the four bounds as the sides are sent to infinity successively. The joint decreasing limit at fixed cutoff is zero by the definition of the bulk subtraction. This gives an $O(1/m)$ upper bound, also after extraction.

As in [the rectangular scale identity](WILSON_SCALE_CLOSURE.md#2-an-integrality-obstruction-to-growth), derivatives in any one argument exist by the convergent exponential series at earlier clocks. They are continuous in all arguments by squeezing between neighboring secants using separate convexity. By permutation symmetry
$$
  \frac{dG(m)}{d\log m}=4(c(m)-e(m))=4(G(m)-S(m)).
$$
Integrating towards infinity now gives the exact formula
$$
                  G(m)=4 m^4\int_m^\infty S(r)\frac{dr}{r^5}.         \tag{5}
$$
Only a pressure table is needed for this identity. The derivative of a chosen eigenvalue branch at a crossing never occurs.

Define
$$
            e_*=\frac92+6\sum_{p\in\mathbb Z^3\setminus\{0\}}
                     \frac{2\pi|p|}{e^{2\pi|p|}-1}.
$$
The logarithm of (3) is convex in $L$ on the left. Secants at $1\pm1/\sqrt{\log b(m)}$ and the uniform remainder on the right give $e(m)=e_*+O(1/\sqrt{\log b(m)})$. For $m\le r\le\sqrt m$ the functions $b(m)$ and $b(r)$ differ by at most a factor of two. The change of $\tfrac32\log b+\log\log b$ there is at most $C\log(r/m)/b(m)$. Its integral against $4m^4 dr/r^5$ is $O(1/b(m))$. The remaining integral in (5) is $m^2 G(\sqrt m)$ by (5). To bound it, apply (5) from $\sqrt m$ to a small fixed $r_0$ using $S(r)=O(1+\log b(r))$ and bound the rest by $m^2 G(r_0)/r_0^4$ for $G(\sqrt m)$. The latter value at fixed $r_0$ is uniformly bounded by (2) of the terminal test. These estimates give
$$
 \begin{split}
             c(m)&= e_*+O(1/\sqrt{\log b(m)}),\\
  F(m,m,m,Lm)&=
     \tfrac32\log b(m)+\log\log b(m)
               +\log A(L)+L e_*+O_L(1/\sqrt{\log b(m)}).            \tag{6}
 \end{split}
$$
The second formula is uniform on compact positive aspect ranges. It uses the same bulk subtraction for all the rectangles. In particular $G(m)$ has constant term $\log A(1)+e_*$ after the two divergent logarithms are removed.

## 4. Identification of the constant

One can identify $e_*$ with three times the cube value of [the compact Maxwell comparison](WILSON_MAXWELL_OBSTRUCTION.md). Here is a derivation. Write $Z_j(s)=\sum_{p\in\mathbb Z^j\setminus\{0\}}|p|^{-2s}$ initially for $2\operatorname{Re}s>j$. Mellin integration of the Gaussian, splitting at one and applying Poisson summation to the lower part, gives
$$
  \pi^{-s}\Gamma(s)Z_j(s)=
     \frac1{s-j/2}-\frac1s+\int_1^\infty
     (u^{s-1}+u^{j/2-s-1})
              \sum_{p\ne0} e^{-\pi u|p|^2}\,du .
$$
In particular $Z_j(0)=-1$ and $Z_3(-1/2)=-Z_3(2)/(2\pi^3)$. Use
$$
             Z(s,L)=\sum_{(k,p)\ne0}
                        [(k/L)^2+|p|^2]^{-s},\quad p\in\mathbb Z^3 .
$$
By symmetry at $L=1$, $\partial_{\log L}Z(s,L)|_{1}=s Z_4(s)/2$. The continuation is differentiable in $L$ locally by the same Gaussian splitting with the diagonal quadratic form. Split off $p=0$ and sum over $k$ by Poisson for $p\ne0$. This gives
$$
 Z(s,L)=L^{2s} Z_1(s)+
     L\sqrt\pi\frac{\Gamma(s-1/2)}{\Gamma(s)} Z_3(s-1/2)
  +\frac{2L\sqrt\pi}{\Gamma(s)}\sum_{p\ne0,\,j\ge1}
     \int_0^\infty u^{s-3/2}e^{-u|p|^2-\pi^2 L^2 j^2/u}\,du .
$$
The last sum of integrals is locally normally convergent near zero by exponential decay in $L j|p|$, also after one $L$ derivative. At $s=0$ the integral equals $\sqrt\pi e^{-2\pi L j|p|}/(\pi L j)$ by Gaussian integration. Hence
$$
 \partial_s Z(0,L)=
       Z_1'(0)-2\log L+\frac{L}{\pi^2}Z_3(2)
                    -2\sum_{p\ne0}\log(1-e^{-2\pi L|p|}).
$$
Its log-$L$ derivative at one equals $-1/2$. Solving gives
$$
             e_*=\frac3{\pi^2}\sum_{p\ne0}|p|^{-4}
                   \simeq 5.02522146417649,\qquad
             e_*+\log A(1)\simeq1.41212021504691 .
$$
This is a small-size vacuum asymptotic. The scale identity (5) is compatible with very different infrared behaviors. In particular the calculation gives no estimate that $c(m)$ tends to zero at large $m$.

