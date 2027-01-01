# A one-sided real pressure test at fixed physical length

24 December 2026 AST · Proof for review · [Real averages](WILSON_LEGENDRE_PRESSURE.md) · [Sharp finite propagation](WILSON_SPARSE_PURITY.md) · [Strong-coupling disk](WILSON_TANGENT_TRACES.md)

## 1. A real prediction error

Use the ordinary periodic $SU(2)$ Wilson integral, with the half trace multiplying the bare coefficient. On the shorter torus the time is even $t$ and the three spatial periods are $2t$. Measure
$$
  F(x)=1-\frac{Z(2t,2t,2t,2t;\psi(x))}{Z(t,2t,2t,2t;\psi(x))^2}
      =1-\exp(-R_t(\psi(x))).
$$
Let $\psi$ be a continuous increasing coordinate with $\psi(0)=0$ and $|\psi|\le0.096$ on $[-\ell,\ell]$. The identity and the [power-corrected coordinate](WILSON_FINITE_JETS.md#6-power-correction-and-finite-crossover-region) both work. Then $0\le F\le1$ by positivity of the transfer and the even-period center transformation. The argument below needs only continuity in the real coordinate.

Keep the constants
$$
 \begin{split}
 c&=\pi/2,\quad h=11/(6\pi),\quad\kappa=c/h,\quad
 \delta=9/55,\quad\ell=\delta h=3/(10\pi),\\
 b_*&=7/4,\quad W(v)=\operatorname{arsinh}(v/\delta),\quad
 \rho=W(1),\quad u=W'(1)=1/\sqrt{1+\delta^2}.
 \end{split}
$$
Let $n$ be any integer between $2$ and $5.7t$ inclusive, $Q(x)=ne^{-\kappa x}$, $x_j=\log(n/j)/\kappa$. Write $P_j$ for the Legendre polynomials normalized at $1$. With $K_m(s,y)=\sum_{j=0}^m(2j+1)P_j(s)P_j(y)$ define the **one-sided error**
$$
 \begin{split}
 E_m(x)&=F(x+\ell)-\frac12\int_{-1}^1 K_m(1,s)F(x+\ell s)\,ds,\\
 M&=\max\left(1,\ \max_{1\le m<n}\ \sup_{x_{m+1}\le x\le x_m}
                    e^{\rho m-\lambda\sqrt m}|E_m(x)|\right)
                        \qquad(\lambda\ge0\text{ fixed}).
 \end{split}                                                        \tag{1}
$$
Thus the measurement at $y=x+\ell$ uses only $[y-2\ell,y]$. It annihilates every polynomial of degree at most $m$. Either the purity or its deficit gives the same absolute error. No reality condition on complex partition zeros enters.

We prove that uniformly in the volume, $n$ and $X$,
$$
   \boxed{\quad F(X)\le C_\lambda M
       \exp\!\left[-\frac{u}{c}Q(X)+d\sqrt{Q(X)}\right],
   \qquad d=\frac{\lambda+1}{\cos(7\pi/16)}
      \quad(X\ge\ell,\ Q(X)\ge2).\quad}                            \tag{2}
$$
The statement uses the real Wilson input on the initial window from [the tangent trace estimate](WILSON_TANGENT_TRACES.md#1-a-finite-volume-bound) for $t\ge2000$. In particular no derivative bound depending on the number of lattice sites is incurred when recovering a point from the averages.

Take $n=\lfloor\sigma t\rfloor$ with any fixed $0<\sigma\le5.7$.

* On an unbounded sequence of even $t$, $\log M=o(t)$ suffices for $\liminf_{L\to\infty}\gamma_L(\psi(X))\ge(\sigma u/c)e^{-\kappa X}$ at each fixed $X\ge\ell$. Use $R_t\le2F$ when $F\le1/2$ and apply the [sparse theorem](WILSON_SPARSE_PURITY.md). At $\sigma=5.7$ the prefactor exceeds $3.581$.
* Suppose $M$ is bounded on all sufficiently large even $t$. There are $A,a_0>0$ such that for all sufficiently large $X$ and **every integer cube** of side $L\ge A e^{\kappa X}$,
$$
       \gamma_L(\psi(X))\ge a_0 e^{-\kappa X},\qquad
       z_L(T)-1\le\exp[-a_0 T e^{-\kappa X}]\quad(T\ge L/2).       \tag{3}
$$
Indeed choose $Q_0\ge2$ so that the right side of (2) is at most $e^{-11}/2$ whenever $Q\ge Q_0$. Round $(Q_0+1)e^{\kappa X}/\sigma$ up to an even $t$ and use [finite propagation (3)](WILSON_SPARSE_PURITY.md#2-finite-cubes-including-odd-intermediate-sides). The resulting rate is $7.99/t$ on all $L\ge2t$. One may take $A=2((Q_0+1)/\sigma+2)$ and $a_0=15.98/A$. A tested subsequence with bounded successive ratios works with enlarged $A$.

At $B=\psi(X)$ with the power correction, $e^{-\kappa X}\asymp B^{51/121}e^{-3\pi^2 B/11}$. Equation (3) would put the onset at a bounded physical length on such a mesh. The real inequality (2) is the result proved here. The requisite Wilson bound on $M$ at weak coupling is open.

## 2. How one endpoint controls both endpoints

Write, with the probability integral $ds/2$,
$$
 \begin{split}
  F_x(s)&=F(x+\ell s),\qquad
  a_j(x)=\langle P_j,F_x\rangle,\qquad B_m(x,s)=\sum_{j=0}^m(2j+1)a_j(x)P_j(s),\\
  E_m^\pm(x)&=F_x(\pm1)-B_m(x,\pm1),\qquad
  D_m(x)=\|F_x-B_m(x,\cdot)\|_2^2 .
 \end{split}
$$
Thus $E_m^+=E_m$ is the single measured error. For **fixed degree** the following identities hold, including for continuous $F$,
$$
 \begin{split}
    2(\ell\partial_x-\partial_s)B_m(x,s)
       &= K_m(s,1) E_m^+(x)- K_m(s,-1) E_m^-(x),\\
    2\ell a_m'(x)&=E_m^+(x)-(-1)^m E_m^-(x),\\
    2\ell D_m'(x)&=(E_m^+(x))^2-(E_m^-(x))^2. 
 \end{split}                                                       \tag{4}
$$
For the first identity differentiate each inner product by putting the variable of integration at $x+\ell s$. For any polynomial $p$ of degree at most $m$, $2\ell\langle p,\partial_x B_m\rangle$ equals
$$
 p(1) F_x(1)-p(-1)F_x(-1)-2\langle p',F_x\rangle .
$$
In the final term replace $F_x$ by $B_m$ by orthogonality and integrate by parts. This gives the first line and the $P_m$ coefficient gives the second. The derivative of $2\ell\|F_x\|_2^2$ is $F_x(1)^2-F_x(-1)^2$. For $2\ell\|B_m\|_2^2$ use the first line and evaluate $4\langle B_m,\partial_s B_m\rangle$. Subtraction proves the balance law for $D_m$.

When $x$ crosses $x_j$ from left to right the degree drops from $j$ to $j-1$. The entire jump of the squared error is
$$
     D_{j-1}-D_j=(2j+1)a_j^2
                 =\frac{(E_{j-1}^+-E_j^+)^2}{2j+1}.              \tag{5}
$$
Both errors are tested at the common endpoint. Equivalently take the two one-sided limits of the tests on the open cells.

Set $w_m=\exp(-\rho m+\lambda\sqrt m)$. On the cell $I_m=[x_{m+1},x_m]$ its length is at most $1/(\kappa m)$. The [initial real estimate](WILSON_LEGENDRE_PRESSURE.md#4-a-complex-comparison-for-the-real-measurements) is $\sup_{[-\ell,\ell]}|F|\le C t^3 e^{-c_0t}$, with $c_0=4\log(3.5/0.096)>5.7\rho$. Thus $D_{n-1}(0)\le C e^{-2\rho n}/n$. In the balance law the upper cost of traversing any part of $I_m$ is $C M^2w_m^2/m$. The jump at its beginning costs at most the same order by (5). These costs sum from the left to
$$
   \sup_{I_m}D_m+\int_{I_m}|E_m^-|^2\,dx
                  \le C_\lambda M^2 w_m^2/m .                     \tag{6}
$$
Indeed $w_{m+k}/w_m\le e^{-\rho k+\lambda\sqrt k}$ has a summable square independent of $m$. For the integral retain the outgoing term in (4) and use $D_m(x_m)\ge0$.

At $x_m$, (5) bounds $|a_m|\le C M w_m/m$ if $m>1$. For $m=1$ use $|a_1|\le1$. Integrating the second line of (4) toward $x_{m+1}$ and applying Cauchy–Schwarz to (6) proves the same bound on the entire cell. Orthogonality gives $(2m+3)a_{m+1}^2\le D_m$. Hence
$$
       \sup_{I_m}(|a_m|+|a_{m+1}|)
                   \le C_\lambda M w_m/m .                         \tag{7}
$$
In particular the one real prediction error also implies the [two-coefficient test](WILSON_LEGENDRE_PRESSURE.md#1-what-would-suffice) at its subexponential scale.


## 3. A bound uniform in the clock and evaluation point

The [lower moment recurrence](WILSON_LEGENDRE_PRESSURE.md#2-reconstructing-the-lower-moments) holds for continuous functions by the same differentiation as in (4). Put $q=Q(x)$. By (7) and that recurrence,
$$
      e^{\rho k}|a_k(x)|\le C_\lambda M e^{\lambda\sqrt{q+1}} b_*^{q-k}
                \quad(1\le q\le n,\ 0\le k\le \min(q+1,n)).        \tag{8}
$$
For clarity, at any chosen $q$ use the descending induction in the cited proof only up to $q$. Each tested coefficient used at a smaller argument $s\le q$ in that induction is bounded after normalization by $C_\lambda M e^{\lambda\sqrt{q+1}}$. Induction thus incurs a single factor of this size. For $k=0$ one can also use the real bound directly.

On the rectangle $0\le x\le x_1$, $|y|\le b_*h$ take $w=x+iy$, $v=|y|/h$ and set, in the open $m$th cell,
$$
    V(w)=B_m(x,iy/\ell),\qquad
    J(w)=\exp\!\left(\frac{u n}{c}e^{-\kappa w}
                             -d\sqrt n\, e^{-\kappa w/2}\right).
$$
Here $J$ is entire, while $B_m$ uses only the real data. We use the [polynomial growth and phase bounds](WILSON_LEGENDRE_PRESSURE.md#4-a-complex-comparison-for-the-real-measurements)
$$
 \begin{split}
 |P_j(iy/\ell)|+(1+j)^{-2}|P'_j(iy/\ell)|&\le C e^{jW(v)},\\
 W(v)-\rho+(u/c)\cos(cv)&\le0,\qquad
 W(b_*)-\rho\le\log b_*<-(u/c)\cos(cb_*).
 \end{split}                                                       \tag{9}
$$
In addition $d\cos(cv/2)\ge\lambda+1$. The bounds below have constants allowed to depend on $\lambda$ and on the displayed numerical parameters.

1. On the horizontal edges, (8) and (9) give $|JV|\le C M(1+q)^2e^{-\sqrt q}$. The integral in $dx$ is bounded uniformly since $|dx|=dq/(\kappa q)$. The right edge has degree one and is bounded by a constant. On the left edge (9) and the initial real input give $|JV|\le C(1+n)^2 t^3 e^{-c_0 t+\rho n}$, also bounded.
2. In a cell the first line of (4) bounds $|\bar\partial(JV)|$ by
$$
  C (1+m)^2 e^{\rho m-(\lambda+1)\sqrt m}
           (|E_m^+(x)|+|E_m^-(x)|)=:G(x).
$$
Indeed $\bar\partial=(\partial_x+i\partial_y)/2$, the exponent from $K_m$ is at most $mW(v)$, and $0\le q-m\le1$. By (6) and (1), $\|G\|_{L^2(dx)}\le C M$, since the squares sum with weight $(1+m)^4 e^{-2\sqrt m}/m$.
3. On an internal line $x=x_j$ the jump is, up to sign,
$$
       H_j(y)=J(x_j+iy)(2j+1)a_j(x_j)P_j(iy/\ell).
$$
Equation (5) and (9) give
$$
      \|H_j\|_\infty+\|H_j'\|_\infty
                    \le C M (1+j)^3 e^{-\sqrt j}.
$$
The derivative here is along the line. It costs at most $Cj$ on the multiplier and $C(1+j)^2$ on the Legendre polynomial.

Apply [Cauchy–Pompeiu](https://www.mat.univie.ac.at/~armin/lect/complex_analysis.pdf#page=52) on all subrectangles and add, at a real $X\ge\ell$ with $Q(X)\ge2$. Initially avoid internal lines. The outer edges have fixed separation since $x_1-X\ge(\log 2)/\kappa$. After integration in $y$ the absolute area term has kernel
$$
        2\operatorname{arsinh}(b_*h/|x-X|).
$$
This belongs to $L^2(\mathbb R,dx)$ with constant independent of $X$, by logarithmic growth near $X$ and $O(|x-X|^{-1})$ at infinity. Thus Cauchy–Schwarz bounds the area term by $C M$.

On each jump line split off the constant $H_j(0)$ **before** taking absolute values. For real $s\ne0$,
$$
     \left|\int_{-b_*h}^{b_*h}\frac{dy}{s+iy}\right|\le\pi,\qquad
     \left|\int_{-b_*h}^{b_*h}\frac{H_j(y)-H_j(0)}{s+iy}\,dy\right|
                   \le 2b_*h\|H'_j\|_\infty .
$$
The jump sum is therefore at most $C M$ uniformly, even as $X$ approaches a line. Division by $J(X)$ yields
$$
       |B_m(X,0)|\le C M\exp[-(u/c)Q(X)+d\sqrt{Q(X)}].              \tag{10}
$$
The same estimate holds on internal lines by taking limits. If needed at an endpoint of the stated range, apply the same calculation first for $X\ge\ell/2$, $Q(X)\ge3/2$, which still has fixed edge separation.

## 4. A deterministic point estimate on two overlapping windows

At a point $X$ in (2), use centers $X$ and $Y=X-\ell$. Put $q=Q(X)$ and let $m,l$ be the respective degrees, taking the adjacent degree inside the rectangle at its ends. They differ from $q,e^{\kappa\ell}q$ by at most one. As polynomials in $z$, both
$$
      B_m(X,(z-X)/\ell),\qquad B_l(Y,(z-Y)/\ell)
$$
approximate $F(z)$ in $L^2$ on their common interval $[Y,X]$. For the norm with uniform probability there, each error is at most $\sqrt{2D}$ with its own $D$ in (6). Since $l\ge q-1$ and $w_{m+k}/w_m$ is bounded uniformly for $k\ge0$, their difference has norm at most $C M e^{-\rho q+\lambda\sqrt q}$. For a polynomial of degree $k$ its value at the endpoint has absolute value at most $k+1$ times this norm, by the norm of the Legendre evaluation kernel. Therefore
$$
   |F(X)-B_m(X,0)|\le |E_l^+(Y)|
            +C(1+q)M e^{-\rho q+\lambda\sqrt q}.
$$
The first term is itself at most $C M e^{-\rho q+\lambda\sqrt q}$. Since $\rho>u/c$ and $d>\lambda$, (10) proves (2).

This argument includes arbitrarily thin spikes of a continuous $F$. It does so by charging a spike to the **measured endpoint** in (1). A small unweighted mean of the purity deficit alone cannot give the point estimate at a bounded physical length.


## 5. Real Wilson range already covered and a converse

There is a non-asymptotic region for (1) well beyond the starting window. Use the [marked-link estimates, §5](WILSON_MARKED_PAIRS.md#5-from-operator-bounds-to-the-transfer-gap), including their separate analytic inputs. For $n=\lfloor0.060\,t\rfloor$ the contribution to $M$ is uniformly bounded on **all windows with $\psi(x+\ell)\le0.82165$**, for the identity and for the explicit power correction with scale 10. Here and below $t\ge2000$ is even. In fact
$$
      |E_m(x)|\le (m+2)\sup_{[x-\ell,x+\ell]}F .
$$
This follows from $\|K_m(1,\cdot)\|_2=m+1$. On a window through $0.821$ the supremum is at most $2e^{-0.16856961t}$ by that result, using $F\le R_t\le2\log z_{2t}(t)$. The normalization costs at most $\rho\cdot0.060t<0.151t$ in the logarithm. Otherwise $x>0.72$ since $\psi(0.72+\ell)<0.821$ for both choices. On this remaining range through $0.82165$ use $2e^{-0.02232607t}$, against a cost $\rho\cdot0.060t e^{-0.72\kappa}<0.0218t$. These estimates use the strongest previously established short-time bounds in each range irrespective of any monotonicity in the coefficient.

For large $X$ there is a useful check on the missing condition. Suppose the conclusion (3), including its power sum, already holds with some constants $A,a_0$. For any $x$ whose **whole window** lies in this regime, put $v=t e^{-\kappa x}$. When $2v\ge A e^{\kappa\ell}$ we have
$$
    e^{\rho m}|E_m(x)|
      \le 2(\sigma v+2)
         \exp[-(a_0 e^{-\kappa\ell}-\rho\sigma)v].
$$
Indeed throughout the window $2t$ is large enough and the shortest scaled time is at its right end. For $2v<A e^{\kappa\ell}$ use $F\le1$ and $m\le\sigma v$. Thus at sufficiently small fixed $\sigma>0$ the boundedness of (1) is necessary on those windows as well as sufficient when available globally. The same reasoning covers a fixed intervening compact region if there is a uniform positive rate and a uniform onset there. This converse cautions against regarding the analytic reduction as an independent proof of the dynamics.

In checking the bounded version of (1), any fixed finite number of small degrees can be omitted, by $|E_m|\le m+2$. For each tested $t$ the remaining range of centers is finite. As $t$ grows, however, the centers and orders both range without bound. The positive real estimates above leave open the intermediate and weak windows at large physical sizes. The construction of limiting local observables and control of their renormalizations also remain separate tasks.


## 6. Verification

[Exact integration tests and Arb checks](scripts/wilson_endpoint_pressure.py) verify the projection and balance law on 352 polynomial cases, the 336 interior jumps and 506 kernel moments. [Recorded intervals](data/wilson_endpoint_pressure.json) also enclose both slacks in §5. [Thirteen Lean results](UnifiedTheory/Audit/WilsonEndpointPressure.lean) include the squared-error balance algebra, summation over arbitrary cell counts, both corners of the coefficient recurrence and finite scalar consequences. Run from the repository with Python assertions enabled.

~~~sh
python3 -B scripts/wilson_moving_derivative.py
python3 -B scripts/wilson_endpoint_pressure.py
lake build UnifiedTheory.Audit.WilsonEndpointPressure
lake env lean scripts/CheckWilsonEndpointPressure.lean
~~~

These checks are separate from the proofs of the analytic comparison and the Wilson transfer estimates.

