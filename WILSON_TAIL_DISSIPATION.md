# A single averaged dissipation inequality on bounded time slabs

27 December 2026 (New York) · Conditional argument for review · [Removal of the zero rate](WILSON_LOCAL_TAIL.md) · [Two time directions](WILSON_TIME_EXTERIOR.md) · [Selected mass](WILSON_LOCAL_TO_SELECTED.md)

## 1. The inequality

Use the fine Wilson interval projections of [the local tail calculation](WILSON_LOCAL_TAIL.md#2-the-original-wilson-terms) at all positive integer lengths $k\le P/3$, including the intervening fine links, with weights $a_k=16^{-k}$. Write
$$
  L=\sum_I a_{k(I)}D_I,\qquad D_I=1-P_I,\qquad
                           P_I=\mathbb E[\ \cdot\mid I^c].
$$
Here the two end cuts belong to $I^c$. The bridge between them is the ordinary fine Wilson conditional law. For each fixed finite physical time width $d$ require, for every real $|f|\le1$ supported in the time slab $[-d,d]$ **with arbitrary spatial support**,
$$
 \boxed{\qquad
       \Big\|\sum_I a_{k(I)}D_I f\Big\|_2^2
             \ \ge\ \gamma\sum_I a_{k(I)}\|D_I f\|_2^2 -o_d(1),
                       \qquad \gamma>0 .\qquad}                   \tag{1}
$$
The same $\gamma$ must work at every fixed $d$, but the error, uniform on those bounded tests, need only vanish in ordered upper limit separately at each $d$. This is a **new estimate needed**, not established for Wilson. Constants, functions supported on the exterior, and slowly changing phase labels need not pay any lower bound proportional to their full variance. No error at any growing width is requested. We use no worst-case bridge hypothesis and no additional agreement condition.

Assume [the time exterior inputs](WILSON_TIME_EXTERIOR.md) and the [local-to-selected hypotheses](WILSON_LOCAL_TO_SELECTED.md#1-statement) on this family. For $0<\theta<\log16$ put
$$
              M_\theta=\sum_{k\ge1}16^{-k}(k+1)^2 e^{\theta k}.
$$
Then (1) gives the physical lower bound
$$
                    \boxed{\displaystyle m\ge
                        \frac{\theta\gamma}{M_\theta+\gamma}.}    \tag{2}
$$
For example $\theta=\log 2$ uses $M_\theta=233/343$. The size of $\gamma$ depends on our choice of rates.

## 2. The spectral implication of a local test

Let $B=2^{-5}(1-\tau_2)^5F$ with $F$ bounded by one and of fixed bounded physical support, possibly varying with the mesh. All estimates in this section also hold for complex readings by using both components. Write $\mu_B$ for the spectral measure of $L$ at $B$.

We first justify the domain issue in applying (1) repeatedly. If a function is supported on a closed time region, $D_I$ kills it when the interval is disjoint. Otherwise it can enlarge the region only by the closed interval itself, by the endpoint Markov property. Its sup norm increases by at most a factor two. Thus in $L^nB$ with ordered interval lengths $k_1,\ldots,k_n$, from an initial interval of width $d_0$ one has at most
$$
                            (d_0+3+\textstyle\sum k_i)^n
$$
possible location tuples giving nonzero terms. A connected union of arcs covering the support has length at most $d_0+\sum k_i$. On the circle the same bound holds by lifting the growing arc until it covers the circle, after which the full count $P$ is already bounded by that length. We obtain, for $0<b<\log16$,
$$
        \|L^n B\|_\infty\le e^{b(d_0+3)} n!
                   \left(\frac2b\sum_{k\ge1}16^{-k}e^{bk}\right)^n. \tag{3}
$$
This uses $x^n\le n! b^{-n}e^{bx}$. For each fixed $n$ the terms having some $k_i>K$ tend uniformly to zero in sup norm as $K\to\infty$, by the same convergent majorant.

Hence the measures have a uniform exponential moment at some positive argument. For instance use $\int x^n d\mu_B=\langle B,L^nB\rangle$ and sum the series using (3). Along any sequence of ordered limits extract weak convergence to $\mu$ with convergence of every fixed moment. For a fixed real polynomial $p$, first use $f=p(L_{\le K})B$ where $L_{\le K}$ omits lengths above $K$. Its support lies in a fixed time slab and its norm has a fixed bound. Apply (1) after rescaling. The same tail majorant, now allowing one more interval in the product, bounds $L(p(L_{\le K})-p(L))B$ in sup norm by a quantity tending to zero uniformly in the volume and mesh. Taking the ordered limits and then increasing $K$ gives
$$
              \int x(x-\gamma)|p(x)|^2\,d\mu(x)\ge0 .             \tag{4}
$$
If selecting a diagonal sequence to contradict a bound, impose the uniform error hypotheses at successively many integer widths before extraction. The truncated tests require no other uniformity.

Polynomials are dense in $L^2((1+x^2)\mu)$. Indeed for an orthogonal function the Laplace transform of the corresponding signed measure is analytic in a strip about the imaginary axis by the exponential moment and Cauchy–Schwarz. All derivatives at zero vanish, so its Fourier transform vanishes identically. By uniqueness the function is zero. Approximation in this weighted norm in (4) now excludes $(0,\gamma)$. Also $\mu(\{0\})=0$ by [the local tail bound (3)](WILSON_LOCAL_TAIL.md#2-the-original-wilson-terms). In particular for $S_t=e^{-tL}$ and each fixed $t>0$,
$$
                          \overline{\lim}\ \|S_t B\|_2
                                                    \le e^{-\gamma t}.
                                                                    \tag{5}
$$
A mere finite-volume identification of exact zero modes would not give the assertion about the limiting atom.

## 3. A finite propagation bound with all lengths included

For $|f|\le1$ supported on an arc $A$, put $u_I(t)=\|D_I S_t f\|_2$. For a disjoint closed interval pair, $D_I$ commutes with $P_J$ by conditional independence, and hence $\|D_I P_J h\|_2\le\|D_I h\|_2$. For intersecting intervals the triangle inequality gives
$$
            \|D_I P_J h\|_2\le\|D_I h\|_2+\|D_J h\|_2.
$$
Use the convex combination $(1-\Delta t\sum a_{k(J)})1+\Delta t\sum a_{k(J)}P_J$ at sufficiently small $\Delta t$ at each finite volume. Geometric iteration and the exponential limit bound $u(t)$ componentwise by $\exp(tC)u(0)$ with nonnegative matrix
$$
                   C_{IJ}=a_{k(J)}\mathbf1_{\{I\cap J\ne\varnothing\}}.
$$
For $w_I=(k(I)+1)e^{-\theta d(I,A)}$, with physical circle distance, we have $u(0)\le w$ and $Cw\le M_\theta w$. Indeed the number of length $k$ arcs meeting $I$ is at most $k(I)+k+1\le(k(I)+1)(k+1)$, and $d(J,A)\ge d(I,A)-k$ for those arcs. Therefore $u_I(t)\le e^{M_\theta t}w_I$.

For $|g|\le1$ on an arc $A'$ of width $d'$ at distance $D$ from $A$, use $D_I^2=D_I$ and integrate to get
$$
 \begin{aligned}
    |\langle f-S_t f,g\rangle|
       &\le\int_0^t\sum_{I\cap A'\ne\varnothing}a_{k(I)} u_I(v)\,dv\\
       &\le (d'+2)e^{-\theta D}(e^{M_\theta t}-1).
 \end{aligned}                                                     \tag{6}
$$
The last step uses $d(I,A)\ge D-k(I)$ in the sum and at most $d'+k+2$ possible origins at length $k$. This is independent of the number of spatial links and of the full time period.

## 4. Passage to the mass

Apply (5) and (6) to the separated readings $\Theta B$ and $\tau_n B$ in their fixed-width arcs. The first is a bounded fifth difference up to reflection, so the same spectral bound holds. For every fixed sufficiently large integer $n$ their distance in the ordered limits is at least $D=n-C_F$. Take $t=\theta D/(M_\theta+\gamma)$ to bound the pairing in ordered upper limit by
$$
                      C_F' e^{-\theta\gamma n/(M_\theta+\gamma)}.
$$
The reflected spectral measure of $F$ is multiplied by $2^{-10}(1-e^{-2E})^{10}$ in this pairing, which is positive on every compact positive energy band. The [local argument](WILSON_LOCAL_TO_SELECTED.md) gives (2). The passage uses (1) only on tests of fixed time width, because $t$ and all polynomial approximations are fixed before the ordered limits for each delay. This deduction supplies no value of $\gamma$ for the actual refining law.

