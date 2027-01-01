# Finite projections and the horizontal spatial square

27 December 2026 (New York) · Proof for review · [Quantitative conventions](WILSON_QUANTITATIVE_SPIN_CONTROL.md) · [Corrected energy](WILSON_SPATIAL_CORRECTED_ENERGY.md)

## 1. Finite stencils

Use the parameters and regular event of [the quantitative estimates](WILSON_QUANTITATIVE_SPIN_CONTROL.md#1-parameters), and assume exact horizontality. Work on the lifted lattice. Use $H=I-\Delta/16$, $P_n=\delta L_n(\Delta)\delta^*$, $L_n=\tfrac1{16}\sum_{a=0}^{n-1}H^a$ and $p_n=I-H^n$. Thus $P_n=p_n P$ with $P$ the ordinary gradient projection. As in [the cell problem §1](WILSON_SPIN_CELL_PROBLEM.md#1-fields-linear-in-the-limiting-gaussian), $Jq=q_0$ and $J P J^*=I$. Define arrays
$$
       U_n=P_n(W f),\qquad
          r_n=R f-J U_n,\qquad V_n=P_n J^*r_n .
$$
These stencils act on products, including their $f$ factors. For a constant list $v$ the same symbols with argument $v$ in Gaussian expectations will mean the frozen maps with the Gaussian coefficients.

Each of $U_n,r_n,V_n,H^n(W f),H^n r_n$ is a finite sum of translates of products of a link or face field and $f$ with absolute coefficient sums bounded by $C n^2$ and range $C n$. Indeed scalar $H^a$ is an averaging operator, $L_n$ has sum $n/16$, and the remaining differences and $J,J^*$ have bounded absolute sums. All ranges are smaller than $K$ for large $B$. For each pairing of these lists we can replace the two $f$ factors by the value at the output site and the resulting quadratic by its frozen Gaussian expectation, retaining the sum over sites, at cost
$$
                   C n^4 (s^{-1/1000}+h s A^2)\mathcal E(f).         \tag{1}
$$
This is [the tile estimate (2)](WILSON_QUANTITATIVE_SPIN_CONTROL.md#2-tile-estimates-without-a-growing-sobolev-constant) with the accompanying shift estimate, applied term by term. The same bound holds if either input is $W f,R f$ or if the quadratic is $C_x(f_x)$.

## 2. Quantitative Gaussian tails

Use $w=\sum_{i=1}^4|e^{ip_i}-1|^2$, $G=G_4$. For each of the linear frozen lists above the Fourier coefficient on the Gaussian input $\mathcal X$ has norm bounded by $C |v|$ pointwise, independently of $n$, since $P_n$ has norm at most one, $J$ is bounded and $\mathcal Z=d_1\mathcal X$. Replacing $P_n$ by $P$ costs at most $C|v|(1-w/16)^n$ in that multiplier. Each covariance thus differs from the limiting one by at most
$$
            C|v|^2\int(1-w/16)^n\,\frac{dp}w
                                      \le C'|v|^2/n                   \tag{2}
$$
with normalized Fourier measure. Use the four-dimensional radial integral near zero. This also bounds any such pairing with one factor $H^n$ present before sending $n$ to infinity. In particular (1)–(2) yield
$$
 \begin{aligned}
     \|H^n(W f)\|^2+\|H^n r_n\|^2&\le C n^{-1}\mathcal E(f),\\
     \|U_n\|^2+\|r_n\|^2+\|V_n\|^2&\le C\mathcal E(f),\\
     m^{-4}\sum_x C_x(f_x)-\|U_n\|^2+\|r_n\|^2
                 &=\mu_\infty\|f\|^2+O(n^{-1})\mathcal E(f).
 \end{aligned}                                                        \tag{3}
$$
Use [the coefficient formulas (1)–(2)](WILSON_SPIN_COEFFICIENTS.md#1-result) in the last line, with $\mu_\infty=3/2-36G$.

## 3. The square before the configuration derivative test

Since $Pq=q$, one has $\langle q,W f\rangle=\langle q,U_n\rangle+\langle q,H^n(W f)\rangle$. Thus [the expansion (3)](WILSON_QUANTITATIVE_SPIN_CONTROL.md#3-quantitative-expansion) gives
$$
 b H_U(f)=\|q+U_n\|^2-\|U_n\|^2+
              m^{-4}\sum_x C_x(f_x)+O(n^{-1/2})\mathcal E(f) .
$$
Here and below use $H_{1,U}=H_U$ on this space. Write $w'=q+U_n$. It is an ordinary gradient, and $J w'=-r_n+e$ with $\|e\|\le C h A^2\sqrt{\mathcal E(f)}$ from (3) of that expansion. Then
$$
     \langle w',V_n\rangle=\langle Jw',p_n r_n\rangle,\qquad
                           \|V_n\|^2=\|p_n r_n\|^2.
$$
The first formula uses $P w'=w'$ and commutation of scalar filters with $J$, the second $JPJ^*=I$. It follows exactly that
$$
       \|w'\|^2=
         \|w'+V_n\|^2+\|r_n\|^2-\|H^n r_n\|^2
                                             -2\langle e,p_n r_n\rangle .
$$
Combining with (3) proves the deterministic approximation
$$
    \boxed{\displaystyle
       b H_U(f)=\|q+U_n+V_n\|^2+
                           \mu_\infty\|f\|^2+O(n^{-1/2})\mathcal E(f).} \tag{4}
$$
An essential property is that $q+U_n+V_n$ is the ordinary difference of a compactly supported array. The two correction potentials each have support enlarged by at most $C n$. This permits a quantitative lower bound even when $m/\sqrt b$ increases.
