# Relative Coulomb operators and straight segments on a four-cube

27 December 2026 (New York) · Proof for review · [Matching frames](WILSON_COMPATIBLE_WILSON_FRAMES.md) · [Guide](WILSON_RELATIVE_COULOMB_GUIDE.md)

## 1. Notation and boundary conditions

Use the four-dimensional lattice, counting norms and
$$
 \begin{gathered}
  B=\sqrt b\to\infty,\qquad h=B^{-1},\qquad
              B\le m\le B^{1+1/2000},\qquad l=m+1,\\
  \beta=5/8,\qquad A=B^{10^{-9}},\qquad M=B^{1/5000},\\
  \kappa=B^{-1/50},\qquad R=\kappa^{-1/2},\qquad
      N=\lfloor B^{1/20}\rfloor,\qquad \epsilon=B^{-1/500}.
 \end{gathered}                                                       \tag{1}
$$
The ambient Wilson torus has periods greater than $400m$. Put $\Omega=\{0,\ldots,l\}^4$, $I=\{1,\ldots,m\}^4$. Use all positively oriented links of $\Omega$ and free the set $F$ touching $I$ as in [the conditional geometry](WILSON_RELATIVE_WILSON_EDGES.md#1-geometry-and-hypotheses). The other links in $\Omega$ are tangential links of the boundary. All faces meeting $F$ lie in $\Omega$.

Write $d_0$ for the ordinary forward difference $\theta_y-\theta_x$ on a link $e=xy$, for vertices zero off $I$. Write $d_1$ for the oriented curl acting on $F$, with zero tangential values on the boundary, using all faces of $\Omega$. It has the usual formula $a_i(x)+a_j(x+\hat i)-a_i(x+\hat j)-a_j(x)$. With counting adjoints let
$$
 \begin{aligned}
     \Delta_0&=d_0^*d_0,\qquad \Delta=d_0 d_0^*+d_1^*d_1,\qquad
           \mathcal H=\ker d_0^*,\\
     J&=\Delta_0^{-1}d_0^*,\qquad P=1-d_0 J,\qquad
                         C_\kappa=P(\Delta+\kappa)^{-1}.
 \end{aligned}
$$
Here $P$ projects orthogonally on $\mathcal H$. Use these operators componentwise in real color coordinates. The scalar operator $\Delta_0$ has zero boundary, and $\Delta$ is the scalar positive lattice Laplacian on each link component, with free ends in its own direction and zero boundary in every other direction. Indeed $\|d_1 a\|^2+\|d_0^*a\|^2$ is exactly the squared sum of the retained differences in [the free ends identity (1)](WILSON_RELATIVE_WILSON_EDGES.md#2-exact-removal-of-the-end-terms) at the flat field, including the divergence on $I$. Write
$$
                        |a|_1^2=\langle a,\Delta a\rangle .
$$
In particular $\Delta\ge\lambda_m=12\sin^2(\pi/(2l))$ by the three zero-boundary sine bases. Also $d_1d_0=0$, $\Delta d_0=d_0\Delta_0$ and $P$ commutes with $\Delta$.

## 2. Kernels and line norm

Reflect to the torus of period $2l$ in each coordinate. Vertices extend oddly across $0,l$ in every coordinate. Component $i$ on $F$ extends evenly across the two ends in coordinate $i$ with reflecting planes at link-base coordinates $-1/2,l-1/2$, and oddly in all other coordinates across $0,l$. The extended components have mean zero. The difference and divergence agree with the periodic ones on their corresponding sites, and their outputs have exactly the prescribed parity. This proves the inverse formulas by reflection, with the torus zero multiplier omitted. In particular the kernels of the scalar inverses and their first two differences on the torus obey
$$
                  C_j (1+\mathrm{dist}_\infty(x,y))^{-2-j},
                             \qquad j=0,1,2 .                         \tag{2}
$$
Use the [dyadic multiplier proof](WILSON_COULOMB_BOX_LAW.md#2-open-cube-linear-estimates), including the undifferentiated multiplier $w^{-1}$, $w=\sum_i|e^{ip_i}-1|^2$. On a shell $|p|\asymp u$ the bound is $C_{k,j}u^{2+j}(1+u\,\mathrm{dist})^{-k}$ by summation by parts, summed from $1/l$ to order one. Folding gives a bounded number of image terms, with reflected distances bounded below by the original component rectangle distances up to a unit shift. In particular
$$
     \|P\|_{\infty\to\infty}\le C\log(2m),\qquad
      0\preceq C_\kappa\preceq\Delta^{-1},\qquad
      (\Delta_0^{-1})_{xx}+(\Delta^{-1})_{ee}\le C .                \tag{3}
$$
For a single segment sum of $r$ consecutive links in their own direction in one color the quadratic form of $C_\kappa$ on its indicator is at most $C r$, by (2) and the summability of $(1+j)^{-2}$ in one dimension.

Define
$$
        [a]_\beta=\max_{i,x,r}r^{-\beta}
                \left|\sum_{j=0}^{r-1}a_i(x+j\hat i)\right|          \tag{4}
$$
over all straight segments in the indicated link set, $r\ge1$. This dominates the supremum. On the reflection the same bound holds up to a constant for $r\le2l$ by splitting intervals at the reflecting planes. The convolution for $d_0J$ on the torus has absolute sum at most $C\log(2m)$ by (2), hence
$$
               [d_0 J a]_\beta\le C\log(2m)[a]_\beta                \tag{5}
$$
provided one accounts for changes of link direction in this convolution. Here is that detail. Set $\phi=Ja$. A bound on $[d_0\phi]_\beta$ is a Hölder bound on the **potential**. For one input component $j$ and any output difference of the potential at two sites distance $r$ apart, consider dyadic kernel shells of the multiplier for $J$. At frequency $u$ its kernel on the torus obeys $C_k u^3(1+u\,\mathrm{dist})^{-k}$, and its first difference obeys the same with an additional $u$. On each line of direction $j$, split into intervals of length comparable to $1/u$ (use one at the lattice scale). Partial summation against the input on each interval bounds the cost there by
$$
  C_k [a]_\beta u^{-\beta}u^3(1+u\,\mathrm{dist}(\text{interval},x))^{-k}.
$$
Use the sup and the total variation of the kernel on the interval and (4) on partial sums. Summing the lines and intervals costs $C u^{-3}$ in the weight sum. This bounds the potential at this frequency by $C[a]_\beta u^{-\beta}$, and a unit shift by $C[a]_\beta u^{1-\beta}$ using one more difference of the kernel. Sum $C[a]_\beta u^{-\beta}\min(1,ru)$ over dyadic $u$ to get $C[a]_\beta r^\beta$. Thus (5) even holds without the logarithm. Absolute kernel sums alone would only give the supremum bound for changes of direction.

## 3. Finite smoothing and spectral tails

Use $H=1-\Delta/16$, $H_0=1-\Delta_0/16$. On either component rectangle the corresponding lazy kernel is obtained by reflection of the torus kernel. For $1\le k\le C N$,
$$
       \|H^k a\|_\infty\le C k^{-3/16}[a]_\beta,\qquad
       (H^k\Delta^{-1})_{ee}+(H_0^k\Delta_0^{-1})_{xx}\le C/k .     \tag{6}
$$
For the first estimate use the [one-dimensional lazy kernel argument](WILSON_LOCAL_TRANSVERSE_GAUGE.md#2-decay-of-the-lazy-average) in the direction of each component on its reflection. Given $q$ assignments to that axis the symmetric decreasing kernel is a mixture of uniform intervals, and the weighted sum of their inverse lengths is at most $C(q+1)^{-1/2}$. Jensen at power $1-\beta$ gives the desired estimate after the binomial average. All intervals used have length $O(N)<l$. For the second estimate use Fourier summation on the torus, where each shell costs at most $C u^2 e^{-c k u^2}$. The same proof for the multiplier $(w+\kappa)^{-2}$ gives
$$
                        (C_\kappa^2)_{ee}\le C\log(2m)                \tag{7}
$$
by $C_\kappa^2\preceq(\Delta+\kappa)^{-2}$.

Finally, for any strip of width $1\le t\le m$ at the boundary of the component rectangles, its union denoted by $E_t$,
$$
             \|{\bf1}_{E_t}a\|\le C\sqrt{t/m}\,
                      (\|a\|+m |a|_1).                               \tag{8}
$$
Average each end value over its entire line and telescope, as in [the trace proof](WILSON_RELATIVE_WILSON_EDGES.md#3-trace-and-products). For shifts of the zero extension by at most $t$ in each coordinate, the change has the same norm bound. Use internal telescoping off the strip and (8) at both ends. We use the abbreviation $E(a)=\|a\|^2+m^2|a|_1^2$ for these two costs.

