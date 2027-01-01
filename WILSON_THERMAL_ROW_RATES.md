# From an invariant scalar count to the loss between adjacent rows

29 December 2026 · Finite Wilson proof for review · [Periodic row inequality](WILSON_PERIODIC_ROW_FREQUENCIES.md) · [Thermal trace](WILSON_THERMAL_TRACE_DROP.md)

## 1. A finite inequality with no unknown boundary law

Use an ordinary periodic Wilson time circle of $m\ge4$ ticks on a finite spatial torus with transfer as in [the frequency calculation](WILSON_PERIODIC_ROW_FREQUENCIES.md#2-a-finite-matrix-inequality). Let $q$ be the actual probability on a spatial cut $X_j$. Fix a group of spatial symmetries, possibly trivial, including only actions commuting with the transfer and preserving the gradient form. Work with physical cut functions invariant under this group. On the full field impose the same invariances and in addition gauge invariance, time translation, time reflection and the time-cycle electric flip. Use the scalar gradient generator with spatial speed one and temporal speed $c>0$.

Suppose its number of positive eigenvalues strictly below $\lambda>0$ in this sector is at most $k-1$ for $k\ge1$. For a nonzero time frequency $0<\theta\le\pi$ on the grid put
$$
 \begin{split}
 d&=1-\cos\theta,\qquad
 J_\theta=b(1+\sqrt{1+3c\sec^4(\theta/4)}),\\
 A_m(d)&=\frac1{(m-1)d}+
       \begin{cases}
         1/[2(\sqrt{2d}-d)] ,&0<d\le 1/2,\\
         1 ,&1/2\le d\le2 ,
       \end{cases}\\
 \ell&=\frac1{A_m(d)(1+J_\theta d/\lambda)} .
 \end{split}                                                       \tag{1}
$$
One may maximize $\ell$ over this finite grid. On the cut define
$$
           \mathcal D_m(f)=\tfrac12\mathbb E_m|f(X_1)-f(X_0)|^2 .
$$
Then on **each finite-dimensional space of smooth invariant cut functions** there is a subspace of codimension at most $k$ on which
$$
                   \boxed{\mathcal D_m(f)\ge\ell\|f\|_{L^2(q)}^2.} \tag{2}
$$
One dimension accounts for centering. For $k=1$ this applies to every centered reading. Equivalently the reversible transition of one adjacent pair in the actual ring has at most $k$ independent directions with Rayleigh loss strictly below $\ell$, including constants. The spatial one-step pair in this statement need not generate the law on the time circle by iteration.

## 2. Two powers of the same transfer

For a real cut function $f$ centered in $q$ write
$$
 S_\xi(f)=\mathbb E_m\left|m^{-1/2}\sum_{j=0}^{m-1} e^{i\xi j} f(X_j)\right|^2 .
$$
Expand in a real eigenbasis of the physical transfer $T$ in Perron units. For each pair of levels $i,l$ order the eigenvalues $r_i\ge r_l>0$ and write $r=r_l/r_i$. On the gauge-invariant space the Wilson operator is injective by the strictly positive one-link harmonic multipliers and the positive spatial factors. Equivalently allow zero eigenvalues with the endpoint conventions below. The matrix element is that of multiplication by $f$ between the **Haar** eigenfunctions. The contribution of an off-diagonal pair to $\|f\|^2_{L^2(q)}$ is $(r_i^m+r_l^m)|f_{il}|^2/\operatorname{Tr}T^m$. On the diagonal use $r_i^m |f_{ii}|^2/\operatorname{Tr}T^m$. These nonnegative weights result from evaluating $\operatorname{Tr}(T^m f^2)$. Use the *full* eigenbasis, even for invariant readings.

Per unit weight, the autocorrelation at lag $j$ is $(r^j+r^{m-j})/(1+r^m)$ by the two powers on the circle. Thus the contributions to $\mathcal D_m,S_0,S_\theta$ per unit weight are respectively
$$
    h(r)=\frac{(1-r)(1-r^{m-1})}{1+r^m},\quad
    B(r)=\frac{1+r}{1-r}\frac{1-r^m}{1+r^m},\quad
    B(r)K(r),\qquad K(r)=\frac{(1-r)^2}{(1-r)^2+2rd}.              \tag{3}
$$
These formulas follow by geometric summation for a nonzero grid frequency. At $r=1$ use $h=0$, $B=m$, $K=0$. At $r=0$ all three equal one. Each lag correlation increases with $r$ by writing it as $\cosh((m/2-j)y)/\cosh(my/2)$ with $r=e^{-y}$. Thus $B$ increases and $K$ decreases. The covariance of these two functions in normalized pair weights is nonpositive by the two-copy difference formula.

We have $K(r)\le A_m(d) h(r)$. Indeed for $x=1-r>0$,
$$
 \frac{K(r)}{h(r)}
   =\frac{x}{x^2+2rd}\frac{1+r^m}{1-r^{m-1}}
   \le \frac{x}{x^2+2(1-x)d}+\frac1{(m-1)d}.
$$
For the correction use $1-r^{m-1}\ge(m-1)x r^{m-2}$, with $r=0$ treated directly. The derivative of the first term has the sign of $2d-x^2$, giving (1). Combining the covariance and ratio estimates yields for nonzero $f$
$$
               \frac{S_\theta(f)}{S_0(f)}
                  \le A_m(d)\frac{\mathcal D_m(f)}{\|f\|_{L^2(q)}^2}.
                                                                    \tag{4}
$$

## 3. Keeping the exceptional dimension

Choose a real $L^2(q)$-orthonormal basis of the centered part of the given finite-dimensional space, enlarging first by constants if necessary. Use $B_\phi,C_\phi$ for the synthesis map and Gram matrix in [the periodic comparison](WILSON_PERIODIC_ROW_FREQUENCIES.md#2-a-finite-matrix-inequality), unrelated to the scalar $B(r)$ in (3). The map $v\mapsto F=B_0 v$ is injective on coefficient vectors. Restrict it to the subspace such that $F$ is orthogonal to the stipulated scalar eigenfunctions below $\lambda$. This costs at most $k-1$ dimensions beyond centering, since the input is in the indicated symmetry space.

For such $v$ put $u=C_0 v$. The inverse inequality there gives
$$
      u^* C_\theta^{-1}u\le(1+d J_\theta/\lambda)v^*C_0 v .
$$
The two signs at $\theta$ coincide by time reflection. Apply Cauchy–Schwarz to $C_\theta^{1/2}v$ and $C_\theta^{-1/2}u$. Since $v^*u=v^*C_0 v$, the corresponding cut function $f$ satisfies $S_\theta(f)/S_0(f)\ge (1+d J_\theta/\lambda)^{-1}$. Now (4) proves (2). The space of exceptions can be chosen independent of $\theta$ since it comes from the zero-frequency test alone.

For example when $\lambda/J\to0$, $m\sqrt{\lambda/J}\to\infty$, $J=b(1+\sqrt{1+3c})$ with fixed $c$, choose the grid frequency nearest $\sqrt{2\lambda/J}$. Equations (1) give $\ell\sim\sqrt{2\lambda/J}$. The square-root scaling uses the two powers in (3) and the ordered frequency weights, with no derivative assumption on $f$ beyond using smooth tests on a finite lattice.

