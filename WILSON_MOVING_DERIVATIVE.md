# One derivative order at a time for the Wilson gap

24 December 2026 AST · Proof for review · [Finite derivative argument](WILSON_FINITE_JETS.md) · [Sharp propagation](WILSON_SPARSE_PURITY.md) · [Transfer germ](WILSON_SINGLE_DOUBLING.md#2-strong-coupling-order-for-one-finite-difference)

## 1. The real inequality

Let $h>0$, $c=\pi/2$, $\kappa=c/h$. Fix an integer $r\ge1$ and $\lambda\ge0$. For an integer $n>r$, put
$$
          Q(x)=n e^{-\kappa x},\qquad
          x_j=\kappa^{-1}\log(n/j),\quad 0<j\le n .
$$
Let $F$ be a real or complex $C^n$ function on $[0,x_r]$ with $F^{(j)}(0)=0$ for $0\le j<n$. Write $D_k=h^k F^{(k)}/k!$ and set
$$
     \boxed{\quad M=\max_{r<k\le n}\;
          e^{-\lambda\sqrt k}
          \sup_{x_k\le x\le x_{k-1}} |D_k(x)| .\quad}             \tag{1}
$$
Only one order is tested on each open interval. No lower derivative or value at the far endpoint is an input.

For all sufficiently large $n$ and $2r\le Q(x)\le n$ we claim
$$
     \boxed{\quad |F(x)|\le C M
               \exp\!\left(-\frac{Q(x)}{c}+d\sqrt{Q(x)}\right),
      \qquad d=\frac{\lambda+1}{\cos(7\pi/16)} .\quad}             \tag{2}
$$
Here $C$ and the minimum $n$ depend only on $r,\lambda$, with $h$ removable by a change of units. In particular the exponential rate in $Q$ uses $c=\pi/2$. Below we preserve this value by using a complex extension of a finite polynomial that varies with $x$.

### Wilson application

Use ordinary periodic four-dimensional $SU(2)$ at lattice spacing one, including all electric sectors. For any integer $t\ge5$, take
$$
 \begin{split}
 R_t(b)&=2\log Z(t,2t,2t,2t;b)-\log Z(2t,2t,2t,2t;b),\\
 F(x)&=R_t(\psi(x)),\qquad n=4t,\qquad
 h=11/(6\pi),\quad \kappa=3\pi^2/11 .
 \end{split}                                                       \tag{3}
$$
Here $\psi$ is a smooth real increasing parameter with $\psi(0)=0$. The vacuum term cancels through degree $4t-1$ by the [transfer expansion](WILSON_SINGLE_DOUBLING.md#2-strong-coupling-order-for-one-finite-difference). Composition preserves this vanishing. The test uses the unscaled cost $R_t$, which equals $16t^4 d_{t,2t}$ of the preceding note. For the identity coordinate, at order $k$ it tests $h^k/k!$ times the difference of twice the $k$th cumulant of the total plaquette sum on the shorter ring and the $k$th cumulant on the longer one. For a change of parameter use [the exact composition rule](WILSON_FINITE_JETS.md#5-which-measurements-enter) without dividing by four-volume.

There are two consequences with different hypotheses.

* If $M=M_t\le e^{o(t)}$ on any unbounded sequence of even $t$, then for each fixed $X>0$
$$
             \liminf_{L\to\infty}\gamma_L(\psi(X))
                         \ \ge\ (8/\pi)e^{-\kappa X}.              \tag{4}
$$
Indeed $Q(X)=4t e^{-\kappa X}$ tends to infinity, so (2) gives the required exponential estimate on this sequence. Apply the [sparse theorem](WILSON_SPARSE_PURITY.md). The minimum lengths in this conclusion can depend on $X$ without restriction.
* If $M_t$ is **bounded** uniformly for all large even $t$, then there are $C_1,c_1>0$ independent of $X$ such that for all sufficiently large $X$,
$$
   \boxed{\quad L\ge C_1 e^{\kappa X}
       \ \Longrightarrow\
       \gamma_L(\psi(X))\ge c_1e^{-\kappa X},\quad
       z_L(T)-1\le \exp[-c_1 T e^{-\kappa X}]\quad(T\ge L/2).\quad} \tag{5}
$$
Here $L,T$ are integers and $z_L$ is the transfer power sum in Perron units. Choose a fixed $Q_*>2r$ large enough that the right side of (2) is at most $e^{-11}$ for all $Q\ge Q_*$. Round $Q_*e^{\kappa X}/4$ up to an even $t$. Then $R_t\le e^{-11}\le h_2(11)$ in the notation of [the propagation proof, §2](WILSON_SPARSE_PURITY.md#2-finite-cubes-including-odd-intermediate-sides). That proof gives rate $7.99/t$ on every cube $L\ge2t$. One can take $C_1=Q_*/2+4$, $c_1=7.99/(Q_*/4+2)$. A tested sequence with bounded successive ratios merely enlarges the constants.

For $\psi$ as in [the power correction](WILSON_FINITE_JETS.md#6-power-correction-and-finite-crossover-region), with $\rho=17/(11\pi^2)$, $e^{-\kappa X}\asymp B^{51/121}e^{-\kappa B}$ at $B=\psi(X)$. Thus the onset in (5) is at a **bounded physical length** for that mesh scaling. This strengthens the order of limits available from (4). These are conditional Wilson conclusions. In particular there is no proof here that the measured derivatives satisfy (1) with the required size of $M_t$.

## 2. Integrating toward smaller couplings

We prove (2). Temporarily allow an unknown
$$
      B_0=\max_{0\le k\le r}|D_k(x_r)|,\qquad H=M+B_0 .
$$
Write $D_k(q)$ in this section for $D_k(x_q)$, $q\in[r,n]$. Differentiation gives the exact relation
$$
       \frac{d}{dq}D_k(q)=-\frac{k+1}{c q}D_{k+1}(q).             \tag{6}
$$
Set $b=7/4$ in the proof of the real inequality. This constant is unrelated to the Wilson coefficient. For $r+1\le k\le n$ and $k-1\le q\le n$,
$$
                 |D_k(q)|\le b\,M e^{\lambda\sqrt{q+1}} b^{q-k}.   \tag{7}
$$
On $k-1\le q\le k$ this follows from (1). For $q\ge k$ integrate (6) from $k$ and use descending induction. The right side of (7) for index $k+1$, multiplied by $(k+1)/(cq)$, is at most the derivative of the right side at index $k$, since
$$
              \frac{k+1}{c q b}\le\frac{3}{2cb}<\log b
                         \qquad(q\ge k\ge2).
$$
The top $k=n$ uses only its tested interval. For the remaining finitely many orders start at $q=r$ and repeat with a constant factor for each integration. Indeed $(k+1)/(cq)\le 2/c$ there, and integration of $b^{q}$ costs at most $1/\log b$ times its endpoint. This yields
$$
          |D_k(q)|\le C_r H e^{\lambda\sqrt{q+1}} b^{q-k}
                    \qquad (r\le q\le n,\ 0\le k\le q).          \tag{8}
$$
There is no iteration of a constant through $n$ levels in (7).

## 3. Extending past the horizontal edges of the critical strip

Use the rectangle $0\le x\le x_r$, $|y|\le bh$, $w=x+iy$, $v=|y|/h$ and $q=Q(x)$. In each open subrectangle $m<q<m+1$ set
$$
       U(w)=\sum_{k=0}^{m}D_k(x)(iy/h)^k,\qquad
       J(w)=\exp\!\left(\frac{n}{c}e^{-\kappa w}
                                -d\sqrt n\, e^{-\kappa w/2}\right).
$$
The multiplier is entire. On real arguments $U(x)=F(x)$. Inside this subrectangle all derivatives in $2\bar\partial U=(\partial_x+i\partial_y)U$ cancel except the last,
$$
          2\bar\partial U=\frac{m+1}{h}D_{m+1}(x)(iy/h)^m.
$$
Thus only the currently tested derivative occurs in the area term. On the internal vertical line $q=j$ the jump of $U$ is, up to sign, $D_j(x_j)(iy/h)^j$, also tested. The extension on the left edge is zero since the adjacent degree is $n-1$.

The two scalar facts needed on $0<v\le b$ are
$$
 \log v+\frac{\cos(cv)}{c}\le0,\qquad
 \cos(cv/2)\ge\cos(7\pi/16)>0.                                   \tag{9}
$$
For the first, the function increases to zero on $(0,1]$. On $[1,b]$ the sign of its derivative is that of $1-v\sin(cv)$. The function $v\sin(cv)$ is strictly concave there, starts at one with positive slope, and hence the maximum of the original function on this interval is at an endpoint. At $b=7/4$ the left side is less than $-0.028$. In particular
$$
       v^m e^{q\cos(cv)/c}\le4 .
$$
For $v\ge1/4$ use $q-1\le m\le q$ and (9), keeping the factor $v^{m-q}$. For $v\le1/4$ use $4^{1-q}e^{q/c}\le4$. Also
$$
                  |J|=\exp(q\cos(cv)/c-d\sqrt q\cos(cv/2)).
$$
Since $\sqrt{q+1}\le\sqrt q+1$, (1), (8) and (9) give, with constants depending only on $r,\lambda$,
$$
 \begin{array}{ll}
 |J U|\le C H(1+q)e^{-\sqrt q}
                                & (v=b),\\
 |\bar\partial(J U)|\le (C/h)M(1+q)e^{-\sqrt q}
                                & (m<q<m+1),\\
 |\operatorname{jump}(JU)|\le C M e^{-\sqrt j}\min(1,v)
                                & (q=j,\ r<j<n).
 \end{array}                                                       \tag{10}
$$
For the last bound retain one power of $v$ when $v\le1/4$ and use $4^{1-j}e^{j/c}$ on the other factors. The constant on $v\ge1/4$ increases by at most four. On the right edge the polynomial uses only orders through $r$ at the endpoint, so $|JU|\le C_r B_0$ there.

Apply the [Cauchy–Pompeiu formula](https://www.mat.univie.ac.at/~armin/lect/complex_analysis.pdf#page=52) on the subrectangles and add, evaluating at a real point $x$ with $Q(x)\ge2r$. First avoid internal lines and the left endpoint. The two integrals on each internal line combine to the jump. The estimate from (10) on the sum of the absolute values of all integrals is uniform in $n$ and the evaluation point.

* For horizontal edges the kernel is at most $1/(bh)$. Use $|dx_q|=h\,dq/(cq)$ and integrability of $(1+q)e^{-\sqrt q}/q$ on $[1,\infty)$. The right edge is at distance at least $h\log 2/c$. There is no left-edge term.
* In the area integral within radius $h$ of the evaluation point use the supremum of the area bound and $\int_{|z|<h}|z|^{-1}\,dA(z)=2\pi h$. Farther out use $1/h$ and the horizontal integral just estimated.
* On the internal vertical lines the kernel is at most $1/|y|$ off the real axis. The factor $\min(1,v)$ removes its singularity. The sum over $j$ converges by the exponential in $\sqrt j$.

By continuity of $F$ on the axis this proves
$$
               |F(x)|\le C H e^{-Q(x)/c+d\sqrt{Q(x)}}
                                   \qquad (2r\le Q(x)\le n).       \tag{11}
$$
In particular nothing in this comparison grows with the length $x_r$ of the rectangle.

## 4. Removing every unknown low derivative

Choose a real $J_0\ge2r$ independent of $n$, to be fixed large enough below. Assume $n\ge eJ_0$. Take $r+1$ sample points $x_{q_i}$ with $q_i=J_0 e^{i/r}$ for $i=0,\ldots,r$. Their displacements from the right endpoint in units of $h$ are
$$
             u_i=-(\log(J_0/r)+i/r)/c .
$$
By (7), the derivative $D_{r+1}$ on the interval from the earliest such point to $x_r$ has absolute value at most $C_{J_0,r,\lambda} M$. Real Taylor expansion at $x_r$ therefore gives
$$
     P(u_i)=F(x_{q_i})+O_{J_0,r,\lambda}(M),\qquad
             P(u)=\sum_{k=0}^r D_k(x_r) u^k .
$$
Recover the coefficients by Lagrange interpolation at the $u_i$. Since their spacing $1/(rc)$ is fixed, each coefficient has absolute value at most $C_r(1+\log J_0)^r\max_i|P(u_i)|$. By (11) it follows that
$$
 B_0\le C_{r,\lambda}(1+\log J_0)^r
              e^{-J_0/c+d\sqrt{eJ_0}}(M+B_0)
                          +C_{J_0,r,\lambda}M .
$$
The first constant is **independent of $J_0$**. Fix $J_0$ so that the coefficient of $B_0$ is at most $1/2$. This bounds $H$ by a constant times $M$, proving (2). A large $r$ may make the constants enormous, but all derivative orders up to that fixed $r$ disappear from the input.

## 5. Variants and scope

One may use any integer $n\le4t$ in (3). In particular $n=\lfloor\sigma t\rfloor$ with any fixed $0<\sigma\le4$ charges derivatives at order about $\sigma t e^{-\kappa x}$, and gives $\sigma/c$ in place of $8/\pi$ in (4). The proof of (5) then uses the corresponding larger starting clock. Allowing a smaller proportionality can be useful if only a limited range of high orders is controlled. For a qualitative fixed-coupling result even $n=o(t)$ tending to infinity and $\log^+ M=o(n)$ suffice. For each fixed $X$ they eventually give $R_t(\psi(X))\le e^{-11}$, so one finite $t$ works in the propagation theorem. This last version does not give a uniform rate as $X$ grows.

The $k$th interval in (1) has length $\kappa^{-1}\log(k/(k-1))$. At fixed $t$ it is a narrow window of the real coefficient, whereas at fixed $x$ the required order scales like the size in physical units. The derivative is taken at **fixed integer periods**, before choosing the interval. There is no estimate of a derivative along a trajectory with changing volume.

The argument only uses the value at zero through its order of vanishing. For bounded $r$ and $n$ proportional to $t$, the hypothesis still requires arbitrarily large derivative orders. The mere fact that the finite Wilson integral is entire in its coefficient gives no such bound on its logarithm. An Abelian lattice model in a gapless phase cannot satisfy the corresponding uniform estimate with the same power-sum hypotheses. The real inequality itself uses no specifically non-Abelian improvement. Proving the missing estimate requires additional dynamics.

The continuum interpretation of (5) requires a construction of the limiting observables. In a physical cube of side $P$ in a mesh with $e^{-\kappa X}\asymp a$, (5) bounds the long complementary-interval trace by $1+e^{-cP}$ at $P$ large. For uniformly bounded local readings, the vacuum replacement in [the finite argument](WILSON_SPARSE_PURITY.md#2-finite-cubes-including-odd-intermediate-sides) has uniformly vanishing cost as $P$ increases. This works also with the mesh sent to zero first. Extending the conclusion to unbounded renormalized fields requires the additional approximation and separated-copy assumptions, as in [the physical correlation argument](../yang_mills_mass_gap/circle/plaquette_gap_20261211/physical/transfer/decay.md). Nontriviality and the real coefficient estimate are separate requirements.


## 6. Verification

The [Lean file](UnifiedTheory/Audit/WilsonMovingDerivative.lean) checks twelve deductions including the real comparison by monotonicity, the descending induction and the absorption step. The [interval and polynomial program](scripts/wilson_moving_derivative.py) includes exact Taylor and interpolation tests and the [recorded enclosures](data/wilson_moving_derivative.json). Run from the repository with Python assertions enabled and python-flint installed.

~~~sh
python3 -B scripts/wilson_moving_derivative.py
lake build UnifiedTheory.Audit.WilsonMovingDerivative
lake env lean scripts/CheckWilsonMovingDerivative.lean
~~~

The complex comparison, the uniform bounds on its integrals and the Wilson application are analytic arguments for review. For a variant involving only ordinary real values, see [the endpoint test](WILSON_ENDPOINT_PRESSURE.md).

