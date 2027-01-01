# A finite-range change of gauge with a pointwise transverse approximation

27 December 2026 (New York) · Proof for review · [Uniform paths](WILSON_UNIFORM_PATH_GAUGE.md) · [Strong gauge law](WILSON_STRONG_GAUGE_LAW.md)

## 1. Statement

In the setting of [the uniform path bound (1)](WILSON_UNIFORM_PATH_GAUGE.md#1-a-polynomial-range-of-lengths), use
$$
       B=\sqrt b=h^{-1},\quad A=B^{10^{-9}},\qquad
          s=\lfloor B^{1/100}\rfloor,\quad K=\lfloor s^{1/100}\rfloor .
$$
Use $d_0$ for the ordinary forward difference, $d_1$ for curl and $\Delta$ for the scalar positive Laplacian on the four-dimensional lattice, componentwise as needed. Put
$$
              H=I-\Delta/16,\qquad L_K=\tfrac1{16}\sum_{j=0}^{K-1}H^j .
$$
After a further change of gauge write $X$ and $Z$ for the scaled imaginary links and faces in that final frame. Uniformly in the cube at distance at least $4K+10$ from the boundary, with overwhelming probability,
$$
  \boxed{\displaystyle
       \operatorname{Re}u_e>0,\qquad
       \|X-d_1^* L_K Z\|_\infty\le C s^{-1/600},
                 \qquad \|X\|_\infty\le C K A .}                      \tag{1}
$$
All suprema here and below are on the indicated interior, using the buffers required to evaluate the expressions. We later improve the last bound on a high probability event. This finite-range step uses no inverse Laplacian on a torus.

## 2. Decay of the lazy average

Write $\xi=h^{-1}\operatorname{Im}u$ and $\zeta=h^{-1}\operatorname{Im}u_p$ before the further change, in the gauge of the uniform path bound, so $\|\xi\|_\infty\le C A$. Along any positive axis segment of length $r\le 2K+3$, the corresponding component obeys
$$
                 \left|\sum_{j=0}^{r-1}\xi_i(x+j\hat i)\right|
                                                     \le C A r^{5/8}.
$$
Indeed the imaginary part of the segment word divided by $h$ differs by at most $C h A^2 r^2$ by expansion or by telescoping with prefix errors. The latter is bounded by $C A r^{5/8}$ in the specified range.

$H$ is the lazy walk with holding probability $1/2$ and each of eight moves of probability $1/16$. To average component $i$, first select the number $N$ of steps assigned to the $i$ axis, binomial $(K,1/4)$, selecting one axis independently at each step. In each selected direction use a lazy one-dimensional step of probabilities $1/4,1/2,1/4$. Conditional on the assignments and the other displacements, the remaining kernel is
$$
             p_N(j)=4^{-N}\binom{2N}{N+j}.
$$
It is even and decreasing for $j\ge0$ and is a convex combination of uniform intervals $[-r,r]$ with weights $(2r+1)(p_N(r)-p_N(r+1))$. On such an interval the line estimate costs at most $C A(2r+1)^{-3/8}$. By concavity of the power $3/8$, the weighted average is at most $C A p_N(0)^{3/8}$, since the same mixture of $(2r+1)^{-1}$ gives $p_N(0)$. Use $p_N(0)\le C(N+1)^{-1/2}$ by the central binomial bound and, for instance, Chebyshev to bound $\Pr(N<K/8)\le C/K$. This proves
$$
                               \|H^K \xi\|_\infty\le C A K^{-3/16}.  \tag{2}
$$

## 3. A single gauge adjustment

Set $\phi=L_K d_0^*\xi$ wherever the stencil fits, choosing zero otherwise, and transform the links by the vertex quaternions $\exp(h\phi_x)$. This is a further gauge change of the original sample. The sup norm of $\phi$ is at most $C K A$ since $H$ is an averaging operator. Expanding the finite products yields
$$
       X=\xi-d_0\phi+O(h K^2 A^2),\qquad
         \zeta=d_1\xi+O(h A^2),\qquad
         Z=\zeta+O(h K A^2).
$$
The last follows by conjugating the plaquette at its base. Here $hKA=o(1)$, so every link real part in the region is positive for large $B$. For these interior stencils the infinite-lattice identities are exact,
$$
          I-H^K=\Delta L_K,\qquad
                      \Delta=d_0 d_0^*+d_1^*d_1
$$
on edges. The identity for $\Delta$ follows from the symbols $gg^*$ and $w I-gg^*$. It follows that
$$
            X=d_1^* L_K Z+H^K \xi+O(h K^2 A^2) .
$$
By (2) the resulting error is at most $C(A K^{-3/16}+h K^2 A^2)\le C s^{-1/600}$ with the chosen powers. In fact $A\le C s^{10^{-7}}$ and $K$ is comparable to $s^{1/100}$. The crude link bound follows from the size of $\phi$ and the original link bound. This proves (1).

No gauge derivative is being controlled by this construction. Its role is to replace the gauge-dependent link potential by a short linear filter of the faces, simultaneously over all the needed positions.
