# Exact return of the total momentum of a product

26 December 2026 · Proof for review · [Thermal columns](WILSON_PRODUCT_RANK.md#3-a-positive-matrix-in-each-thermal-column) · [Projected heat comparison](WILSON_POLYNOMIAL_INVARIANT_TEST.md#2-two-short-clocks-and-a-sharper-constant) · [Simultaneous spatial motions](WILSON_SHORT_CLOCK_RANK.md)

## 1. A finite inequality

Use a periodic spatial cube of side $P$ in physical units with $D$ ticks per unit, time $T$ and the ordinary Wilson transfer $Q$ in Perron units. Write $E_i=-D\log\lambda_i$, $k_i$ for actual spatial momenta, $z(r)=\sum_i e^{-rE_i}$ and $p_j=e^{-TE_j}/z(T)$. Put $z_{\mathcal V}(u)$ for the same normalized trace in the simultaneous invariants under spatial translations, electric flips and the full spatial cubic group. Let $0<u<T$ with $t=u/2$ an integer number of ticks. Use a positive-time real mark $|G|\le1$ of temporal width $b$ in physical units with free padding and $2b+t<T$. Assume the zero-delay squares of the columns below are integrable, for which $4b<T$ suffices.

Write the reflected pair at delay $t$ and spatial displacement $h$ in the form
$$
                 C(h)=\sum_p f_p e^{ip\cdot h},\qquad
                 f_{-p}=f_p\ge0 .
$$
The sum is over the actual finite character group. Positivity follows by transfer expansion and symmetry follows from reality. In a fixed physical window $W=\{p:\|p\|_\infty\le k_0\}$ of the principal zone let $c_W(t)=\sum_{p\in W} f_p$. Fix **any** even $n\ge2$, any finite nonempty set $\Lambda$ of spatial centers and all ordered tuples $\mathbf x\in\Lambda^n$, with $N=|\Lambda|^n$. Write $A_{\mathbf x}$ for the insertion of the product of the translated marks in the same slab, $a_{ij}$ for the vector of conjugate $(A_{\mathbf x})_{ij}$ entries, and
$$
        K_j(0)=\sum_i e^{2bE_j} a_{ij}a_{ij}^*,\qquad
        H_n=\sum_j p_j\operatorname{tr}\big(K_j(0)^2\big).
$$
Then
$$
 \boxed{\displaystyle
    \frac{N c_W(t)^n}{(2+n k_0 P/\pi)^3}
         \ \le\
       \sqrt{384\,z_{\mathcal V}(u)\,
                      \frac{z(T-u)}{z(T)}\,H_n}.}                  \tag{1}
$$
The window in this formula concerns the **single** local mark. No bound on the momenta of the product or on the absolute initial momentum is assumed. The initial distribution can involve arbitrarily many states. An exactly common translation of all the factors forces the final momentum to equal the initial momentum.

## 2. Proof

For a common displacement $h$ of the second tuple consider
$$
 \mathbb E\left[
 \left(\frac1{|\Lambda|}\sum_{x\in\Lambda}
       (\tau_x R_0 G)(\tau_{x+h} U_0^t G)\right)^n\right]
                              \ge C(h)^n .
$$
Here $R_0$ is time reflection without conjugation, $U_0^t$ is time translation and the expectation is in the actual periodic probability law. This is Jensen's inequality for an even power of a real variable. Average over **all** spatial translations $h$, including sub-unit shifts. On the left expand over tuples and use the transfer representation. The result, after multiplying by $N$, is exactly
$$
         \sum_j p_j\sum_{i:k_i=k_j}
                 e^{-t(E_i-E_j)}e^{2bE_j}\|a_{ij}\|^2 .             \tag{2}
$$

On the right the average gives the coefficient at zero of the $n$-fold group convolution of $f$. Discard momenta outside $W$, which only decreases this coefficient. For $g=(f{\bf1}_W)^{*n/2}$ it equals $\sum_q g_q^2$ after that restriction, by symmetry. The sum of the $g_q$ is $c_W(t)^{n/2}$. In each direction the unrestricted integer sums of $n/2$ labels have magnitude at most $n k_0 P/(4\pi)$, and reduction modulo the fine lattice period does not increase their count. Even at the edge of the principal zone this gives at most $(2+n k_0P/\pi)^3$ total possibilities. Cauchy gives the left side of (1) as a lower bound for (2). There is only a polynomial cost in $nP$, with no exponent depending on $n$.

For the upper bound use Cauchy on the joint list in (2) with attached measure $p_j$ on each pair. The second moment of $e^{2bE_j}\|a_{ij}\|^2$ summed over these pairs is at most $H_n$ by nonnegative cross terms in the trace of the square. The other sum of squares is
$$
    \sum_j p_j e^{uE_j} z_{k_j}(u)
       \le 384 z_{\mathcal V}(u)\frac{z(T-u)}{z(T)} .
$$
Here $z_k(u)=\sum_{i:k_i=k}e^{-uE_i}$. The inequality follows from positivity of each spatially twisted heat trace in [the projected comparison (6)](WILSON_POLYNOMIAL_INVARIANT_TEST.md#2-two-short-clocks-and-a-sharper-constant). This proves (1). All sums with unbounded spectral lists are justified by positive truncation after projection or absolute summability of the individual pair expansion before the finite Fourier average.

## 3. Two uses

If the [one-reference pressure bound](WILSON_LONG_TIME_COLUMNS.md#1-allowing-a-cold-time-direction) holds, then for some fixed $t_0$ with $t_0<T-u$,
$$
       0\le\log\frac{z(T-u)}{z(T)}
           \le \frac{u}{T-t_0}\log z(t_0)
           \le \frac{C u P^3}{T-t_0}.                              \tag{3}
$$
This follows from log convexity. At $T=P^5$ and $u=O(\log P)$ the right hand side is $o(1)$. It remains to control $H_n$. The role of the [diagonal isolation](WILSON_DIAGONAL_ISOLATION.md) is precisely that its two-copy estimate applies **before** taking the thermal mean. An estimate only on the squared norm of the mean would be in the wrong direction.

In the opposite order of limits, take $T\to\infty$ at fixed grid and side, giving the exact stationary Perron state. The estimate then holds with $z(T-u)/z(T)$ replaced by one and $H_n$ replaced by $\operatorname{tr}(K_0(0)^2)$. This follows directly by the same Jensen and Fourier argument in the ground-state law, or by passing to the cold limit. For the latter, the finite set of product insertions is bounded and the factor $e^{4bE_j}$ is absorbed by the earlier time. In that setting a one-list spatial bound is enough. The two limits are not presumed to agree.
