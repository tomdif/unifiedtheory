# Two real Legendre coefficients of Wilson purity

24 December 2026 AST · Proof for review · [One derivative per interval](WILSON_MOVING_DERIVATIVE.md) · [Pressure to spectrum](WILSON_SPARSE_PURITY.md) · [Strong-coupling input](WILSON_TANGENT_TRACES.md)

## 1. What would suffice

This version uses a bounded real observable of two ordinary partition functions on an interval of fixed width. It requires no measurements of derivatives of any order. Its hypothesis is a quantitative bound on oscillatory averages at two neighboring polynomial orders. Establishing it for the actual weak-coupling theory is open.

Use ordinary periodic four-dimensional $SU(2)$ Wilson theory, coefficient $b$ multiplying half the fundamental trace, even integer clock $t$, spatial cube of side $2t$. Set
$$
 \begin{split}
 h&=11/(6\pi),\qquad c=\pi/2,\qquad\kappa=c/h,\qquad
 \delta=9/55,\qquad \ell=\delta h=3/(10\pi),\\
 W(v)&=\operatorname{arsinh}(v/\delta),\qquad
 \rho=W(1),\qquad u=W'(1)=1/\sqrt{1+\delta^2},\\
 n&=\lfloor 5.7t\rfloor,\qquad Q(x)=n e^{-\kappa x},
             \qquad x_j=\kappa^{-1}\log(n/j).
 \end{split}
$$
Take an odd increasing smooth real coordinate $\psi$ as in [the finite derivative test, (1)](WILSON_FINITE_JETS.md#1-statement). For the conclusion at $X>2\ell$, it suffices that $|\psi|\le0.096$ on $[-\ell,\ell]$ and that the coordinate be smooth on the real axis. The identity works. Define
$$
 F(x)=1-\frac{Z(2t,2t,2t,2t;\psi(x))}{Z(t,2t,2t,2t;\psi(x))^2},
 \qquad
 a_j(x)=\frac12\int_{-1}^1 P_j(s) F(x+\ell s)\,ds,                 \tag{1}
$$
where $P_j$ is the Legendre polynomial with $P_j(1)=1$. Then $0\le F\le1$ by positive transfer powers, including negative arguments by the even-period center transformation. Equivalently, $F=1-e^{-R_t}$ in the notation of the [moving derivative proof](WILSON_MOVING_DERIVATIVE.md). One may measure the purity in place of the deficit for $j\ge1$ by orthogonality.

On any unbounded sequence of even $t$ suppose that
$$
 \boxed{\quad M_t=\max\left(1,\
  \max_{1\le m<n}\;\sup_{x_{m+1}\le x\le x_m}
   \max_{j\in\{m,m+1\}}e^{\rho j}|a_j(x)|\right)
                                      \le e^{o(t)} .\quad}          \tag{2}
$$
In (2) $e^\rho=(1+\sqrt{1+\delta^2})/\delta$ is about $12.30$. For orders $o(t)$ the bound costs nothing on the scale of $\log M_t/t$. Only the behavior for orders comparable with $t$ can violate the hypothesis.

Then for every fixed $X>0$,
$$
       \boxed{\quad
       \liminf_{L\to\infty}\gamma_L(\psi(X))
             \ge \frac{5.7u}{c}\,e^{-\kappa X}
             >3.581\,e^{-\kappa X} .\quad}                         \tag{3}
$$
This covers the full transfer, all integer spatial cubes in the limit, and the local spectral and clustering conclusions of [the sparse theorem](WILSON_SPARSE_PURITY.md). With the [power correction](WILSON_FINITE_JETS.md#6-power-correction-and-finite-crossover-region) the rate is on the indicated physical scale when volume is taken to infinity first. The length where the bound begins need not be uniform in $X$.

## 2. Reconstructing the lower moments

In the proof put $b_*=7/4$ and $p=e^{-\rho}$. The Legendre generating function is
$$
      \sum_{j\ge0}P_j(z)w^j=(1-2zw+w^2)^{-1/2}
$$
as in [DLMF 18.12.11](https://dlmf.nist.gov/18.12#E11). Comparing coefficients after differentiation gives
$P'_{j+1}-P'_{j-1}=(2j+1)P_j$ for $j\ge1$, with $P'_1=P_0$. Hence by integration by parts, with the endpoint terms cancelling,
$$
   \ell(a_{j-1}'-a_{j+1}')=(2j+1)a_j\qquad(j\ge1).                \tag{4}
$$
The moments are evaluated at fixed $t$ and the primes on $a$ refer to $x$. Here and below $|P_j|\le1$ on $[-1,1]$. For example, at $z=\cos\theta$ expand the two factors $(1-e^{\pm i\theta}w)^{-1/2}$ by the binomial series. Their coefficient majorant is the value at $\theta=0$.

Write $A_k(q)=e^{\rho k}|a_k(x_q)|$ for $1\le q\le n$. We claim
$$
        A_k(q)\le 2 M_t b_*^{q-k}
        \quad(0\le k\le n,\ \max(1,k-1)\le q\le n).              \tag{5}
$$
For $k-1\le q\le k+1$ within range this follows from (2) since $b_*<2$. At $k=0,q=1$ use $|a_0|\le1$. For $q\ge k+1$ when $k+2\le n$, integrate (4) with $j=k+1$ from $q_0=k+1$, using $|dx_q|=h\,dq/(cq)$. This gives
$$
 A_k(q)\le (1+p^2) M_t+p^2 A_{k+2}(q)
        +\frac{(2k+3)p}{\delta c}
                    \int_{k+1}^q A_{k+1}(s)\,\frac{ds}{s}.
$$
The two initial moments at $q_0$ are covered by the closed-interval tests, or by the bound at $k=0$. Use descending induction and $(2k+3)/(k+1)\le3$. After division by $2 M_t b_*^{q-k}$ the upper bound is
$$
 \frac{1+p^2}{2b_*}z+\frac{p^2}{b_*^2}
     +\frac{3p}{\delta c b_*\log b_*}(1-z),
                 \qquad z=b_*^{k+1-q}\in[0,1].
$$
At the two endpoints the upper bounds are less than $0.291$ and $0.971$, respectively in the order $z=1,0$. This proves (5).

## 3. The polynomial with two boundary terms removed

For $m\ge1$ put
$$
 \begin{split}
   B_m(x,s)&=\sum_{j=0}^m(2j+1)a_j(x)P_j(s),\\
   U_m(x,s)&=\sum_{j=1}^m(a_{j-1}(x)-a_{j+1}(x))P'_j(s)\\
           &=B_m(x,s)-a_m(x)P'_{m+1}(s)-a_{m+1}(x)P'_m(s).
 \end{split}
$$
Now $\ell\partial_x U_m=\partial_s B_m$ by (4). Consequently
$$
        (\ell\partial_x-\partial_s) U_m
                   =a_m P''_{m+1}+a_{m+1}P''_m .                  \tag{6}
$$
The right side involves exactly the two measured moments. Define $U(x,s)=U_m(x,s)$ when $m<Q(x)<m+1$. At an internal boundary $Q(x)=j$ the jump, up to sign, is
$$
                    (a_{j-1}-a_{j+1})P'_j(s).                    \tag{7}
$$
Both coefficients are covered by (2) on the two adjacent closed cells.

For imaginary arguments $s=i y/\ell$ put $v=|y|/h$. For $d=0,1,2$,
$$
  |P_j^{(d)}(i y/\ell)|\le C (1+j)^{2d} e^{j W(v)},\qquad
  |P_j^{(d)}(s)|\le C(1+j)^{2d}\quad(-1\le s\le1).                 \tag{8}
$$
For the first estimate at $d=0$ the generating function factors into powers $-1/2$ with linear coefficients of moduli $e^{W(v)}$ and $e^{-W(v)}$. Bound both by the larger modulus, giving the stated majorant. For either argument use the derivative identity of §2 successively, summing at most $j$ terms with coefficients at most $2j+1$ at each derivative.

## 4. A complex comparison for the real measurements

Use $w=x+iy$ in $0\le x\le x_1$, $|y|\le b_* h$ and put $q=Q(x)$. Set
$$
        V(w)=U(x,i y/\ell),\qquad
        J(w)=\exp\!\left(\frac{u n}{c}e^{-\kappa w}\right).
$$
This multiplier is holomorphic. The extension $V$ is defined by the real integrals (1), independently of any complex zeros of Wilson partition functions.

The scalar inequality is
$$
       L(v)=W(v)-\rho+\frac{u}{c}\cos(cv)\le0
                                   \qquad (0\le v\le b_*).        \tag{9}
$$
On $[0,1]$, $W'(v)\ge u$ so $L$ increases to zero. On $[1,b_*]$ the sign of $L'$ is that of $1-u\sqrt{\delta^2+v^2}\sin(cv)$. The subtracted function is strictly concave there. Indeed for $D=\sqrt{\delta^2+v^2}$ its second derivative divided by $u$ is $(D''-c^2D)\sin(cv)+2cD'\cos(cv)<0$, using $D''=\delta^2/D^3$. It starts at one with positive slope. The maximum of $L$ on this interval is at an endpoint, and $L(b_*)<-0.025$. We also have
$$
        W(b_*)-\rho>\log b_* -0.01 .
$$
In using (5) it is useful to keep the small difference here. In fact $W(b_*)-\rho<\log b_*$. We use the stricter horizontal estimate
$$
                  \log b_*+(u/c)\cos(cb_*)<-0.020 .              \tag{10}
$$

For the horizontal edges, (5) and (8) show $|V|\le C (1+n)^4 M_t b_*^q$. To see this on a term of degree $j$ in §3 use $b_*^{q-j}\exp[(W(b_*)-\rho)j]\le b_*^q$ and absorb the shifts of one index. Thus (10) bounds $|JV|$ there by a polynomial in $t$ times $M_t$. On the right boundary the degree is one and all terms are bounded. Inside a cell $2\ell\bar\partial V$ is exactly (6) at imaginary argument. By (2), (8) and (9) its product with $J$ is at most $C(1+n)^4 M_t$. Replacing $m$ by $q$ in the exponential costs a constant since the two differ by at most one and $W$ is bounded on this interval. The same reasoning applies to the jump (7) multiplied by $J$.

On the **left** edge use the actual strong-coupling input. Throughout $|x|\le\ell$,
$$
     0\le F(x)\le C t^3 e^{-c_0t},\qquad
               c_0=4\log(3.5/0.096)>14.384 .
$$
Indeed $|\psi(x)|\le0.096$, and [the tangent trace bound](WILSON_TANGENT_TRACES.md#1-a-finite-volume-bound) at time $t$ and side $2t$ bounds $z_{2t}(t)-1$. Use $1-e^{-R_t}\le R_t\le2\log z_{2t}(t)$ and evenness. Every moment centered at zero has that same bound in modulus. Hence $|JV|$ on the left is bounded by a polynomial times $\exp(-c_0t+\rho n)$ by (9). This decays since $5.7\rho<14.307$. No strong-coupling derivatives have to be estimated.

## 5. Recovering a positive local average at the full rate

Fix $X>2\ell$ and $I=[X-2\ell,X]$. For large $t$ this lies strictly in $(0,x_1)$ with fixed margins. We first show
$$
           \int_I |U(x,0)|\,dx\le
                 \exp\!\left(-\frac{u}{c} Q(X)+o_X(t)\right).      \tag{11}
$$
For almost every real evaluation point $a\in I$, apply the [Cauchy–Pompeiu formula](https://www.mat.univie.ac.at/~armin/lect/complex_analysis.pdf#page=52) to $JV$ in each subrectangle and add. This evaluates $J(a)U(a,0)$ with one area integral, the outer boundary integral and the jumps on the vertical internal lines. We bound the result in $L^1(da)$ on $I$. This matters at the jump lines, where an absolute pointwise kernel estimate could diverge. Each vertical line at $x_j$ costs at most a constant times its supremum bound from §4, since
$$
        \int_I\int_{-b_*h}^{b_*h}
               \frac{dy\,da}{\sqrt{(x_j-a)^2+y^2}}\le C_h .
$$
For instance integrate over a disk of fixed radius containing the shifted rectangle when the line is nearby, and use the distance when it is far. There are $O(n)$ lines. The area integral is bounded by the same estimate times $x_1=O(\log n)$ and its supremum bound. The other boundary terms have fixed separation from the evaluation interval. This bounds the integral of $|J(a)U(a,0)|$ by $M_t$ times a polynomial. Since $J(a)\ge e^{u Q(X)/c}$ there, (11) follows.

To recover the **actual** average of $F$, take $x_*=X-\ell$ and use $U(x_*,s)$ for $-1\le s\le1$. Either adjacent cell may be taken at a boundary. Along the straight real path from $(x_*,s)$ to $(x_*+\ell s,0)$ the differential of $U$ is controlled by (6). Every crossed boundary costs (7). On this entire path $Q(x)\ge Q(X)$, so by (2) and (8) the sum of integrated errors and at most $n$ jumps is bounded by
$$
         C(1+n)^6 M_t e^{-\rho Q(X)} .
$$
This bound holds also for the difference between $U_m$ and $B_m$ at the starting point by their exact relation. Thus $B_m(x_*,s)$ agrees with $U(x_*+\ell s,0)$ up to this bound, apart from immaterial choices at endpoints. Integrating in $s$ against $ds/2$ gives exactly $a_0(x_*)$ from $B_m$, since all positive Legendre orders integrate to zero. As $\rho>u/c$, (11) now gives
$$
            0\le\int_{X-2\ell}^X F(x)\,dx
              \le\exp\!\left(-\frac{u}{c}Q(X)+o_X(t)\right).       \tag{12}
$$
Using the interval to the **left** of $X$ has kept $Q(X)$ throughout. Taking the absolute value inside (11) did not require any sign of the polynomial approximation.

## 6. From the average to a prescribed real coupling

At every fixed positive integer $p$,
$$
                   \sup_I |F^{(p)}|\le C_{p,X}(1+t)^{4p}.         \tag{13}
$$
Each log derivative in the untransformed coupling is a cumulant of a total action bounded by six times the four-volume. Expanding a fixed-order cumulant into products of moments proves the bound for $R_t$ and its derivatives after the smooth composition. Use the chain rule for $e^{-R_t}$ and $0\le e^{-R_t}\le1$ on $I$. Neither factorial bounds as $p\to\infty$ nor a uniform radius of holomorphy are used.

Choose a polynomial $w_p$ on $[0,1]$ with $\int_0^1 s^j w_p(s)\,ds=\mathbf1_{j=0}$ for $0\le j<p$. The Gram matrix of these monomials is positive definite. For $\epsilon\le2\ell$ Taylor's formula and $F\ge0$ give
$$
       F(X)\le \|w_p\|_\infty\epsilon^{-1}\int_I F(x)\,dx
                  + C_{p,X}(1+t)^{4p}\epsilon^p .
$$
Set $\epsilon=\exp[-u Q(X)/(c(p+1))]$ for large $t$. First take $t\to\infty$ along (2), then increase $p$. This gives
$$
          \liminf_t -t^{-1}\log F(X)
                    \ge (5.7u/c)e^{-\kappa X}.
$$
The same rate holds for $R_t=-\log(1-F)$ since $R_t\le2F$ for $F\le1/2$. The [sparse propagation result](WILSON_SPARSE_PURITY.md#2-finite-cubes-including-odd-intermediate-sides) proves (3) for $X>2\ell$.

For $0<X\le2\ell$ with the identity or the explicit power correction (10) of the [previous note](WILSON_FINITE_JETS.md#6-power-correction-and-finite-crossover-region), the target is inside the small complex disk of radius $0.585$. For a general smooth coordinate (1) in that note also bounds this range by Schwarz, $|\psi(X)|\le(0.585/0.58)2\ell<0.193$. The germ of $d_{t,2t}$ has order at least $4t$ and is bounded on $|b|\le0.585$ as proved in [§2 there](WILSON_FINITE_JETS.md#2-a-common-small-disk-for-both-spatial-prescriptions). The direct exponent $4\log(0.585/0.193)>4.4$ suffices in (3). Only the larger-$X$ part of the theorem needs the two real moments. Alternatively one may state just that part with the weaker real assumption on $\psi$ after (1).

## 7. What is left to prove

In (2), all measurements at centers $x$ with $x\to\infty$ automatically satisfy the allowed exponential scale, from $|a_j|\le1$ and $j/t\to0$. More precisely the contribution of $x\ge A$ to $\limsup t^{-1}\log M_t$ is at most $5.7\rho e^{-\kappa A}$. It therefore suffices to prove a subexponential bound **on each fixed compact interval of centers**. The normalization $e^{\rho j}$ remains essential there. For centers with the whole integration window in the strong region one can also use the direct bound on $F$ whenever its rate exceeds $\rho j/t$. At the origin this holds with strict margin. A finite list of measured Legendre coefficients cannot establish the limit.

The argument uses bounded observations of the ordinary integrals, and any eventual bound must exploit more of the non-Abelian dynamics than the real absolute estimate $|F|\le1$. The recovery step (13) is only at fixed coefficient. When $t$ is of order $e^{\kappa X}$ with $X$ growing, its polynomial loss need not be affordable. Thus (3) is an infinite-volume-first result. Neither (2) in the remaining regime nor the continuum field hypotheses have been verified.


## 8. Checks and a stronger point estimate

The [shared verifier](scripts/wilson_moving_derivative.py) checks 322 polynomial transport examples in exact monomial coordinates, 528 reproduction moments and the 224-bit interval constants. Run the commands in [the verification section](WILSON_MOVING_DERIVATIVE.md#6-verification). The [record](data/wilson_moving_derivative.json) includes both endpoints of the recurrence bound.

The [single endpoint error](WILSON_ENDPOINT_PRESSURE.md) implies (2) under the corresponding subexponential hypothesis. With uniform bounds it also gives the onset at a bounded physical length. It uses a moving polynomial projection and an exact squared-error identity in place of (13).

