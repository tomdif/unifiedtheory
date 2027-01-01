# Interval bounds on the three limiting center actions

23 December 2026 AST · [Diagonal paths](WILSON_SYM27_DIAGONAL_RUNS.md) · [Electric rates](WILSON_SYM27_ELECTRIC_RATES.md) · [Reproduction script](scripts/wilson_sym27_electric.py) · [Output](data/wilson_sym27_electric.json)

## 1. Results and scope

For $a=(1,\ldots,1,0,\ldots,0)$ with $d$ ones, take the explicit series
$$
 V(x)=\frac2{\pi^2}\sum_{p\in\mathbb Z^3\setminus\{0\}}
                 \frac{1-\cos(2x a\cdot p)}{|p|^4},\qquad
 S_{\infty,d}=2\sqrt{2d}\int_0^{\pi/2}\sqrt{V(x)}\,dx .
$$
These are pure scalar integrals. The following bounds use ball arithmetic with the tail proofs below. Each displayed center has absolute error less than $10^{-16}$.

| Signs changed | $S_{\infty,d}$ |
|---:|---:|
| 1 | 6.23186227741528186 |
| 2 | 9.86256447318081397 |
| 3 | 12.82489984532419031 |

The smallest excess $D_\infty(g)+D_\infty(h)-D_\infty(g+h)$ for two nonzero charges is $2S_{\infty,1}-S_{\infty,2}=2.60116008164974975$ within $10^{-16}$. For disjoint supports the other possibility is $S_{\infty,1}+S_{\infty,2}-S_{\infty,3}>3.26$. Overlap costs at least $S_{\infty,1}$. Thus for sufficiently large $n$ one may use $\Delta_0=2.60$ in (5) of the diagonal-path note by uniform convergence. No numerical value of that size threshold follows from these limiting integrals. For example the separate finite double-precision check gives only $2.59981$ at $n=32$.

Run `python3 -B scripts/wilson_sym27_electric.py --save` in the project root with python-flint, NumPy and SciPy. The bounds use python-flint 0.6 at 200 bits. The direct finite lattice quadrature, the second floating-point Ewald quadrature and the synthetic two-clock check in that program are controls. The spectral application to Wilson theory requires the hypotheses of the electric-rate argument.

## 2. Summation and shell tail

Write $q=|p|^2,\ s=a\cdot p,\ R=|\pi p-xa|$ on the real integration interval. With $f(r)=e^{-r^2/\pi}-r\,\mathrm{erfc}(r/\sqrt\pi)$, the Ewald formula is
$$
 V(x)=4\sum_{p\in\mathbb Z^3}[f(\pi\sqrt q)-f(R)]
  +\frac2{\pi^2}\sum_{p\ne0}
             \frac{(1+\pi q)e^{-\pi q}}{q^2}(1-\cos(2sx)).           \tag{1}
$$
Indeed represent $q^{-2}$ by $\int_0^\infty t e^{-t q}\,dt$. Split at $\pi$. In the lower interval use Gaussian Poisson summation including the cancelling zero mode. The two nonnegative Gaussian sums integrate separately since the resulting $t^{-1/2}$ singularity is integrable. The radial integral there is $\int_0^\pi t^{-1/2}e^{-R^2/t}\,dt=2\sqrt\pi f(R)$, also giving $0\le f(R)\le e^{-R^2/\pi}$. Equation (1) follows.

Retain $\|p\|_\infty\le L=5$ in both sums. On shell $l=\|p\|_\infty>L$ there are $24l^2+2\le26l^2$ points. Each contributes at most $10 e^{-\pi(l-1/2)^2}$ in absolute value since $R\ge\pi(l-1/2)$ and $q\ge l^2$. Successive bounds including $l^2$ have ratio below $1/2$. Thus the error in $V$ is at most
$$
                  E_s=520(L+1)^2 e^{-\pi(L+1/2)^2}.
$$

## 3. Uniform polynomial error

Let $V_L$ be the truncated sum. For any real $c\in[0,\pi/2]$ it extends analytically to $|z-c|\le1/2$ using
$$
 R(z)=\sqrt{\pi^2q-2\pi sz+dz^2}\quad(p\ne0),\qquad
 R(z)=\sqrt d\,z\quad(p=0).
$$
For nonzero $p$ the radicand has real part at least $(\pi/2-1/2)^2-3/4>0$. The origin term uses continuation from the right. On these discs $|V_L|<10^{10}$. Here are explicit loose bounds. For $\Re w\ge0$, horizontal integration gives $|\mathrm{erfc}(w)|\le e^{(\Im w)^2-(\Re w)^2}$. For $p\ne0$ this bounds $|\mathrm{erfc}(R/\sqrt\pi)|$ by one, while $|R|<32$. For $p=0$, $|\Re(R/\sqrt\pi)|$ on the negative side is below $1/2$ and $|\Im(R/\sqrt\pi)|<1/2$, so use reflection to bound the complementary error function by four. Thus the first sum is bounded by $4\cdot 11^3\cdot 70$. For the second, $|\cos(2sz)|\le e^{15}$ and $2(1+\pi q)e^{-\pi q}/(\pi^2 q^2)<1$ for $q\ge1$. These estimates suffice.

Use $h=\pi/32$, $c_j=2jh$ for $0\le j\le8$, and $z=c_j+ht$. Use $0\le t\le1$ at $j=0$, $-1\le t\le0$ at $j=8$, and $-1\le t\le1$ otherwise. Taylor polynomials to degree 68 in $t$ have uniform error at most
$$
              E_t=10^{10}(\pi/16)^{69}/(1-\pi/16)
$$
by Cauchy's bound on the preceding discs. At $j=0$ the constant term vanishes exactly. Factor out $t$ there. Write $P_j$ for the resulting polynomial, unchanged at the other eight centers.

## 4. The square root and the definite integral

With $\rho=3/2$ the coefficient balls for $P_j(t)=\sum_k c_k t^k$ verify at each center
$$
                       B_j=\sum_{k\ge1}|c_k|\rho^k<c_0 .
$$
The largest ratio in the run is below $0.739$. The bounds are verified before converting any diagnostic ratio to double precision. In particular the polynomials are positive on the real intervals and their principal square roots are analytic on the whole disc. Expand each square root to degree 126, using exact zero coefficients of the **polynomial** above its degree. The uniform error on $|t|\le1$ is at most
$$
               \sqrt{c_0+B_j}\,\rho^{-127}/(1-\rho^{-1}).
$$
Use twice this error for the integral in $t$. Integrate the series against $t^{1/2}$ at the first center, where the monomial moment is $2/(2k+3)$, and use ordinary moments elsewhere. Multiply the summed intervals by $2\sqrt{2d}\,h$. Finally the square roots of two nonnegative numbers differ by at most the square root of the absolute difference. The additional error on the action from replacing $V$ by the unfactored Taylor polynomials is at most $\pi\sqrt{2d(E_s+E_t)}$. This includes the endpoint at zero without assuming a positive lower bound on $V$ there.

The script groups the lattice points by $(q,s)$ only by integer counting. All analytic errors are added outward to ball arithmetic. This is a computer-assisted bound on the three explicit integrals, separate from formal verification in Lean.

