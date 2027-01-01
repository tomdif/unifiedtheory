# A force formula on one spatial column of the interacting Wilson lattice

29 December 2026 · Proof for review · [Quaternion calculation](WILSON_GLN_QUATERNIONS.md) · [Spectral form](WILSON_FORCE_SPECTRUM.md) · [Checks](scripts/wilson_charged_force_checks.py) · [Record](data/wilson_charged_force_checks.json)

## 1. The estimate

Use the ordinary periodic four-dimensional $SU(2)$ Wilson integral at coefficient $b>0$ for each plaquette half trace. Spatial sides are at least four. Write $n$ for the time period. No bound on the partition function, on the number of states or on the other three periods is assumed. Fix one oriented positive spatial link $e$ with tail $v$. Write $X_j$ for its group variable at time $j$, $u_j,w_j$ for the two forward temporal links at its tail and head, and use the conventions
$$
 x_j=X_j\cdot(u_j X_{j+1}w_j^{-1}),\qquad R_j=\operatorname{Ad}u_j.
$$
The dot on the right of the first formula is the ambient four-dimensional inner product of unit quaternions. In formulas on the three-dimensional imaginary space the dot denotes the Euclidean inner product. An adjoint vector at time $s$ can be brought to time $t$ by $R_{t:s}=R_t\cdots R_{s-1}$ for $s>t$, its inverse for reversed travel and the identity for $s=t$. Use the specified time interval rather than shortening paths on the circle.

Write $A_j$ for the sum of all spatial half traces at $j$ and $a_j$ for the average of the four spatial half traces meeting this one link. For an orthonormal imaginary basis use derivatives $D_j$ by left multiplication on $X_j$ at unit speed. Put
$$
 B_j=\tfrac b2 D_j A_j,\qquad F_j=b D_j x_j,\qquad
 \widetilde B_j=R_{0:j} B_j,\quad \widetilde F_j=R_{0:j} F_j .
$$
These are three-vectors. $B$ only uses spatial plaquettes. In particular $|B_j|\le2b$, $|F_j|\le b$. Write
$$
 w(t)=\int_{S^3} e^{t y_1}\,dy,\quad m=w'(b)/w(b),\quad
 Q_b(x)=\frac{1}{b^3 w(b)}\int_0^b t\, w(t)e^{-(b-t)x}\,dt,
 \qquad \alpha=\frac{12b}{12b+7},                                 \tag{1}
$$
using probability area measure. For $k\ge0$, $2k+4\le n$, form the scalar
$$
 \begin{split}
 C_{e,k}={}&\frac{1}{3b}B_0\cdot\sum_{j=-k}^k\widetilde B_j\\
     &+4 Q_b(x_0)
       \left(\sum_{l=0}^k\widetilde B_{-l}\right)
          \cdot\left(\sum_{r=1}^{k+1}\widetilde B_r\right).
 \end{split}                                                       \tag{2}
$$
All the noncentral time dependence in this expression is in the transported spatial forces. The weight of the temporal plaquette at the center satisfies $0<Q_b\le2/b$.

Let $\mathcal H$ reveal all spatial slices at times outside $[-k,k+1]$ and all temporal links outside steps $[-k-1,k+1]$, including any spatial data at the two outer ends $-k-1,k+2$. Index sets here are read modulo $n$. Then
$$
 \boxed{\displaystyle
 \left|\mathbb E[a_0+x_0-m-C_{e,k}\mid\mathcal H]\right|
             \le b\,\big(16(k+1)+3\big)\alpha^k .}                \tag{3}
$$
The same estimate holds with the outer spatial data fixed. Inside the interval the statement requires the Wilson law. The error concerns a conditional **mean**. In particular it does not assert that an individual plaquette is determined by the other entries of (2).

## 2. The charge estimate

Fix all links except any collection of distinct forward time links at $v$, one per selected time. No two selected links lie on the same plaquette. The conditional densities factor. Each is a translate of a tilt $e^{t y_1}/w(t)$ with $0\le t\le6b$ by the six-staple formula. At a centered tilt the mean adjoint matrix commutes with all rotations. Its scalar factor is the mean of $\chi_2/3$ since the adjoint trace at $q$ is $4(\operatorname{Re}q)^2-1$. The [quaternion estimate (4)](WILSON_GLN_QUATERNIONS.md#4-use-inside-the-interacting-lattice) gives
$$
          \|\mathbb E[R_j\mid\text{other links}]\|
           \le\frac{2t}{2t+7}\le\alpha .                           \tag{4}
$$
This applies to transposes too. In a scalar product joining two vectors, the transports on the shared initial segment cancel. Each remaining step whose selected link does not enter either endpoint or any other multiplier gives a factor at most $\alpha$ after integration. In particular the first term of (2) at distance $|j|$ gains $\alpha^{|j|}$, and the second at offsets $l,r$ gains $\alpha^{l+r-1}$. Step zero of the latter is reserved for $Q_b(x_0)$.

## 3. A bounded radial inverse

For $y\in S^3$, $x=y_1$, put $L_b(x)=e^{bx}Q_b(x)$. The round angular Laplacian satisfies
$$
 -\Delta_{S^3}L_b(x)=(x-m)e^{b x}.                               \tag{5}
$$
Indeed $f_t=e^{t x}$ satisfies
$\partial_t^2 f_t+3\partial_t f_t/t+t^{-2}\Delta_{S^3} f_t=f_t$
by polar coordinates in $\mathbb R^4$. Its spherical mean satisfies the averaged equation. Therefore
$$
 \partial_t[t^3(w(t)\partial_t f_t-w'(t) f_t)]
              =-t w(t)\Delta_{S^3}f_t.
$$
Integrate from zero. The constant part of the inverse was chosen to keep a positive mixture of ordinary kernels.

Under the tilt, $z=1-x$ has density proportional to $z^{1/2}e^{-t z}(2-z)_+^{1/2}$ on the positive half-line. The decreasing last factor lowers the mean from $3/(2t)$, by the covariance sign for two oppositely ordered functions. Integrate the resulting logarithmic derivative of $e^{-t}w(t)$ to get
$$
 \frac{w(t)e^{-t}}{w(b)e^{-b}}\le(b/t)^{3/2},\qquad 0<t\le b.
$$
It follows that
$$
 0<Q_b(x)\le b^{-1}\int_0^1 s^{-1/2}e^{-b(1+x)(1-s)}\,ds
              \le 2/b .                                          \tag{6}
$$
For $x\ge0$ the bound is $O(b^{-2})$ as $b\to\infty$, by splitting at $s=1/2$.

## 4. Integration by parts on the column

All equalities between observables in this section use conditional expectation given $\mathcal H$, denoted by $\langle\cdot\rangle$. The integration by parts is on individual links with all other variables fixed. The logarithmic derivative of the full density in $X_j$ is
$$
            2 B_j+F_j-R_{j-1}^{T}F_{j-1}.                         \tag{7}
$$
The sign follows by moving the left rotation of the second argument of the ambient inner product to the first. Transport to zero commutes with differentiating the spatial variable. Against any multiplier independent of $X_j$ one can thus substitute
$\widetilde F_{j-1}=2\widetilde B_j+\widetilde F_j$
inside the expectation, in either direction.

For the spatial part, use $D_0\cdot B_0=-6b a_0$, since each half trace has round Laplacian $-3$ on this link. Apply (7) at zero with multiplier $B_0$ and move the forward force successively through $1,\ldots,k$ and the backward force through $-1,\ldots,-k$. This gives exactly
$$
 3b\langle a_0\rangle=
 \left\langle B_0\cdot\sum_{j=-k}^k\widetilde B_j\right\rangle
 +\tfrac12\left\langle B_0\cdot
               (\widetilde F_k-\widetilde F_{-k-1})\right\rangle .
                                                                    \tag{8}
$$
In the last term the force at either end uses its own time step. The forward transport has $k$ other steps and the backward one has $k$ other steps as well. The contribution after division by $3b$ is bounded by $(2b/3)\alpha^k$.

For the temporal part use (5) on the two endpoints of $x_0$. Holding the temporal links fixed,
$$
       D_0\cdot R_0 D_1\, L_b(x_0)=(x_0-m)e^{b x_0}.
$$
Indeed, moving the derivative of the second argument to the first in the matching frame gives a minus sign. Remove $e^{b x_0}$ from the rest of the integration density. No factor remaining involves both $X_0$ and $X_1$. Integrating once at each end puts the two derivatives on the remaining density, with a positive overall sign. Thus
$$
 \begin{aligned}
 \langle x_0-m\rangle
  &=\left\langle Q_b(x_0)(2 B_0-\widetilde F_{-1})
                 \cdot(2\widetilde B_1+\widetilde F_1)\right\rangle\\
  &=\left\langle Q_b(x_0)
       \left(2\sum_{l=0}^k\widetilde B_{-l}-\widetilde F_{-k-1}\right)
       \cdot\left(2\sum_{r=1}^{k+1}\widetilde B_r+
                               \widetilde F_{k+1}\right)\right\rangle .
 \end{aligned}                                                       \tag{9}
$$
In the second line the substitutions are at $-1,\ldots,-k$ and $2,\ldots,k+1$. At each such derivative the opposite factor, the transports and the central weight are independent of the differentiated spatial link. The time restriction keeps these substitutions valid even at the last two endpoints.

In each of the three terms containing an end force in (9), at least $k$ steps survive after omitting the center and both endpoint steps. Condition as in (4) on all other links. By (6) the total absolute error in discarding these terms is at most
$$
 \frac2b\,[8(k+1)b^2+ b^2]\,\alpha^k .
$$
This and (8) prove (3). The same proof gives a sharper error $b[(2/3)\alpha^k+16\alpha^k\sum_{l=0}^k\alpha^l+2\alpha^{2k}]$ by retaining both distances in (9).

## 5. What survives in the two periods

Let the spatial volume be $V$, with $3V$ links. For the ordinary unnormalized Wilson partition at period $t$ set $\mu_t=t^{-1}\partial_b\log Z_t$. Each spatial face occurs in four of the averages $a_0$, with coefficient $1/4$. Write $\delta_n$ for ordinary expectation at period $n$ minus that at period $2n$ on the same spatial box. For the [negative log purity](WILSON_PURITY_RESPONSE.md) one obtains
$$
 \left|\partial_b(2\log Z_n-\log Z_{2n})
              - 2n \sum_e\delta_n C_{e,k}\right|
 \ \le\ 12n V b\,(16(k+1)+3)\,\alpha^k .                          \tag{10}
$$
The $3V m$ contribution to $\mu_t$ cancels exactly. In particular take $V=(2n)^3$ and $b=O(\log n)$. For any fixed $D>0$, choose
$$
 k=\left\lceil (D+6)\frac{12b+7}{7}\log n\right\rceil .
$$
The right side is $O_D(n^{-D})$, as $\alpha^k\le\exp[-7k/(12b+7)]$. This is uniform all the way down to small positive $b$. Equation (10) also applies separately to each of the spatial and temporal responses using its own term and the corresponding residual.

This replaces the energy derivative by products of spatial forces along one column, with a single modified time link in the second product. The length needed even after the volume sum is at most of order $(\log n)^2$. The remaining estimate for the physical gap involves the **difference** of these products in two probability laws. The charge bound on each transport separately leaves that estimate open.
