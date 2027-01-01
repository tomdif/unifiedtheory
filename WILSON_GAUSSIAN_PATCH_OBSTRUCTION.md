# A bounded witness against the patch criterion in a gapless field

28 December 2026 · Comparison theorem · [Wilson target](WILSON_REFERENCE_PATCH_GAP.md) · [Finite checks](scripts/wilson_disclosure_checks.py)

The coefficient $1/16$ in the reference patch test has content even for a very regular field. In the scalar Gaussian model below the test fails by more than $10^{-16}$ on a **bounded** test at every mesh for the massless field. It passes on every square-integrable test for mass at least $1/2$ in the same physical units. This is a check on the proposed implication and its limitations. The comparison does not estimate any $SU(2)$ Wilson conditional variance.

## 1. Model and results

Take the same $32^4$ boxes of radius 3, centers $4i$ for $i\in\{0,\ldots,31\}^4$. On the lattice of spacing $1/d$, $d\ge1$ integral, their union $D$ has $130d+1$ sites per axis. Pin the exterior. Give the real scalar field on $D$ the Gaussian law with precision
$$
           Q=-\Delta_D+(\mu/d)^2 I ,
$$
using the nearest-neighbor unit-tick Laplacian with Dirichlet boundary, and any conditional mean due to the pins. A common positive scalar on the precision does not affect the conclusions. This is the finite conditional law of the free scalar, including the infinite-volume massless field in dimension four. For the latter the Fourier covariance has an integrable $|p|^{-2}$ singularity at zero, and its time transfer energies in ticks solve $\cosh E=1+\sum_{j=1}^3(1-\cos p_j)$. This follows by solving the second order recurrence for the time covariance after spatial Fourier transform. They approach zero at small spatial momentum. One can also work just with the pinned finite Gaussian, avoiding an unpinned massless law on a periodic torus.

Let $K=\sum_i(1-P_i)$, with $P_i$ conditioning on everything outside box $i$. Put $\gamma=1/16$ and
$$
             \mathcal D(h)=\gamma\langle h,Kh\rangle-\|Kh\|^2.
$$
Then

* For $\mu=0$ at every $d$, or $0\le\mu\le7/200$ at $d\ge10$, there is a real $|h|\le1$ with $\mathcal D(h)>10^{-16}$.
* For $\mu\ge1/2$ at every $d$, $\mathcal D(h)\le0$ for every $h\in L^2$.

Both statements allow random boundaries. The witness uses the conditional mean given the pins and the estimates hold on each fiber. In particular the vanishing additive error cannot hide the obstruction. Even some positive masses fail this sufficient test at this particular physical scale.

## 2. Linear sector

After subtracting the conditional mean, write $f_l=l^\top X$. With $R_i$ restriction to box $i$ and $Q_i=R_i Q R_i^\top$, Gaussian conditional covariance gives
$$
   \|f_l\|^2=l^\top Q^{-1}l,\qquad
   \langle f_l,K f_l\rangle=l^\top B l,\qquad
                   B=\sum_i R_i^\top Q_i^{-1}R_i .
$$
The linear functions form a reducing subspace since Gaussian conditional means are linear. Write $\eta$ for its smallest eigenvalue, equivalently the least eigenvalue of $Q^{1/2}B Q^{1/2}$. Positivity follows from the covering. For
$$
           a_j=8\big(1-\cos(\pi/(jd+2))\big)
$$
the smallest eigenvalues of $Q$ and $Q_i$ are $a_{130}+(\mu/d)^2$ and $a_6+(\mu/d)^2$ by the product sine basis. Use the lowest sine vector for $l$. At most $2^4$ boxes meet a site, so
$$
        \eta\le16\,\frac{a_{130}+(\mu/d)^2}{a_6+(\mu/d)^2}.          \tag{1}
$$
This is strictly less than $3/50$ for the small masses and mesh ranges of §1. For zero mass use $x^2(1-x^2/12)/2\le1-\cos x\le x^2/2$, $(6d+2)/(130d+2)\le8/132$ and $\pi^2<10$. For $d\ge10$ bound $d^2 a_{130}\le40/130^2$ and $d^2 a_6\ge (4\cdot9.8/6.2^2)(1-10/(12\cdot62^2))$. Substitution, even dropping the mass in the denominator, suffices.

## 3. A uniform lower bound and the other sectors

On each coordinate line use a nonnegative partition of unity subordinate to the closed intervals. Each function equals one where only that interval is present. Across an overlap of length $2d$ ticks, interpolate the adjacent pair linearly from $(1,0)$ to $(0,1)$. Extend the endpoint data one step outside $D$. Take products $w_i$ in four coordinates. Then $\sum_i w_i^2\le1$ and on an edge $x,y$,
$$
                      \sum_i|w_i(y)-w_i(x)|^2\le1/(2d^2).
$$
For any $v$ extended by zero, decompose it into $v_i=R_i(w_i v)$. With $q>0$,
$$
      \sum_i v_i^\top Q_i v_i\le
          (1+q) v^\top Qv
                +(1+1/q)\frac{2}{d^2}\|v\|^2 .                    \tag{2}
$$
Use $w_i(y)(v(y)-v(x))+v(x)(w_i(y)-w_i(x))$ in the positive axial edge orientation. There are four outgoing edges per site. Include the edges to exterior zeros. Every local Dirichlet edge is accounted for by zero extension. The mass term costs no more than the original one.

If the right side is at most $C v^\top Qv$, insert $v=Q^{-1}l$. Apply Cauchy–Schwarz to $\sum_i (R_i l)^\top v_i$ with $Q_i^{-1},Q_i$ to obtain $\eta\ge1/C$. Since $a_{130}\ge16/(132d)^2$ by the chord bound for the sine, $q=1$ gives
$$
                  \eta\ge 1/(2+4\cdot132^2/16)=1/4358.           \tag{3}
$$
For positive mass instead take $q=\sqrt2/\mu$ and use the mass term alone. This gives $\eta\ge(1+\sqrt2/\mu)^{-2}>1/16$ for $\mu\ge1/2$.

In fact the linear minimum equals the full gap above constants. Whiten the Gaussian. On the first degree space each $P_i$ is orthogonal projection $p_i$ onto the linear span of the observed coordinates. On homogeneous Gaussian chaos of degree $k$, it is the restriction of $p_i^{\otimes k}$ to symmetric tensors. To see this, condition $\exp(t a^\top X-t^2\|a\|^2/2)$ for a standard Gaussian on the observed subspace. Independence of the orthogonal complement replaces $a$ by $p_i a$. Compare coefficients and polarize, using completeness of the Hermite basis. For $k\ge1$ we have
$$
       1-p_i^{\otimes k}\ \ge\ (1-p_i)\otimes 1^{\otimes(k-1)}.
$$
Sum and test on symmetric tensors. Thus no higher degree lowers the minimum. This proves the large mass assertion and explains why a proof for Gaussian models can use their linear correlations. There is no such tensor identity assumed for the Wilson action.

## 4. A mesh-independent bounded violation

Let $F$ be a real unit linear eigenfunction at $\eta$, so $F$ is conditionally standard normal. Use $s=2^{-16}$ and $h=\sin(sF)$. The projection on $F$ has coefficient $s e^{-s^2/2}$ by the Gaussian characteristic function. Its orthogonal remainder has squared norm at most $\|h-sF\|^2\le15s^6/36$ by the sixth moment. Since $\|K\|\le32^4=2^{20}$, (1) and (3) imply
$$
       \mathcal D(h)\ge
           \frac{s^2(1-s^2)}{4358\cdot400}
                  -2^{40}\frac{15s^6}{36}
            =\frac{2465415577}{19293818561574294226206720}
            > 10^{-16}.                                           \tag{4}
$$
The small positive number is a conservative lower bound. The step from (1) to (4) uses both a lower bound away from zero and a conversion to a bounded reading. The existence of a low Rayleigh quotient alone would not establish violation of the additive-error criterion.

The [record](data/wilson_disclosure_checks.json) includes rational comparisons for (1)–(4), partitions on coordinate lines and smaller matrix controls. These are illustrative finite tests. The uniform result comes from the estimates above.

