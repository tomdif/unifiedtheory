# A weak-connection gauge at a Wilson link selected by the response

29 December 2026 · Analytic argument for review · [Ordinary estimate](WILSON_PLANAR_GAUGE_SPARSITY.md) · [Quantitative rows](WILSON_QUANTITATIVE_MOMENT_ROWS.md) · [Charge on an interval](WILSON_HALF_POWER_CHARGE.md)

## 1. The weighted estimate

Use the ordinary periodic four-dimensional $SU(2)$ Wilson law with coefficient $\beta$ multiplying half the trace. Write $P_i$ for the conditional mean omitting link $i$, $Q_i=1-P_i$, $a_i=Q_i h$, $E=\sum_i\|a_i\|_2^2>0$ for a gauge-invariant real reading $|h|\le1$. Write $x_i$ for a link midpoint and $n$ for the number of sites. Assume
$$
            \log(16n/E)=O(\beta),\qquad\beta\to\infty .
$$
For the application use the [quantitative moment hypotheses](WILSON_QUANTITATIVE_MOMENT_ROWS.md#1-the-error-that-controls-all-three-rows) with error $\varepsilon=\beta^{-p}$ for a fixed $0<p<1$, ball radius $R$ with $1/R=O(\varepsilon)$, and periods greater than $4R+8$. Here only the three row bounds (2) there are used for the $a$-law.

At a root $i$ consider a cube of radius $\beta^w$ in the maximum norm about its tail. Take
$$
           0<w<p/2 .
$$
There exist $\eta,\sigma>0$ such that for $A$ the minimum $\ell^4$ chord norm over gauges on that cube,
$$
 \boxed{\displaystyle
     \Pr_a(A> C\beta^{-\eta})+
     \Pr_c(A> C\beta^{-\eta})=O(\beta^{-\sigma}).}                  \tag{1}
$$
Here the joint laws on the root and field are selected by $a_i^2/E$ and by $|c_i|^2/\sum_j\|c_j\|_2^2$, respectively, with counting measure on roots and original Wilson probability on fields. For the second law use the [critical colors](WILSON_CRITICAL_LINK_COLOR.md#1-necessary-form-of-the-response), in particular
$$
          |c_i|^2\le P_i a_i^2,\qquad \sum_i\|c_i\|_2^2/E\to1 .
$$
The same conclusion holds for fixed multiples of the radius. In the application one may take $p$ arbitrarily close to one from below. Neither (1) nor the ordinary estimate controls the total plaquette action on this cube by a quantity tending to zero.

## 2. Many overlapping cube marks

Fix $w<v<u<p/2$. Take odd $t\asymp\beta^v$, $L=\lfloor\beta^u\rfloor$, $b=\beta^{-\eta}$ with $\eta>0$ sufficiently small as specified below. Place one $t$-vertex cube $Q_y$ at each lattice vertex $y$ as center. Define
$$
   m_y=t^{-4}\min(1,(A_{Q_y}/b-1)_+),\qquad
   Z_s(i)=\sum_{|x_i-y|\le s}m_y,\qquad H(s)=\mathbb E_a Z_s(i).
$$
Center distances in these sums use the Euclidean metric. For any prescribed root, with probability at least $1-e^{-B\beta}$ under the ordinary law,
$$
                         Z_{8L}(i)\le K=C_B\beta^{2\eta}.          \tag{2}
$$
Indeed apply [the disjoint-cube estimate](WILSON_PLANAR_GAUGE_SPARSITY.md#1-an-ordinary-wilson-estimate) to the polynomial list of cubes with centers in that ball, requiring $\eta<1/2-v$. A maximal disjoint collection of positively marked cubes covers all their centers within distance $2t$ of its own centers. At most $C t^4$ centers are charged to each chosen cube. The factor $t^{-4}$ removes this loss. The unconditional cap can be used at a root or its neighbors with exponentially small integrated error after summing and dividing by $E$, by choosing $B$ larger than the implicit constant in $\log(16n/E)$ plus a fixed margin. All raw sums in these balls are bounded by a polynomial in $\beta$ even on the exceptions.

## 3. Testing all the way through a mark

For $32t\le s\le L$ put $\chi(r)=1$ through $s$, zero from $2s$ and linear between. Use the tests
$$
       f_i=\sum_y\chi(|x_i-y|)m_y,\qquad
       V_i=\sum_y(x_i-y)\chi(|x_i-y|)m_y .
$$
Clip the scalar to $[0,K]$ and project the vector to the Euclidean ball of radius $2sK$. Except on the tails just estimated, clipping is inactive, including at cofacial neighbors. A cube containing $i$ may use $U_i$. The following conditional variance control is the reason to average over centers.

* Changing $U_i$ affects at most $t^4$ marks, each $t^{-4}/b$-Lipschitz, with displacement at most $2t$ for the affected marks. The two tests including clipping thus have Lipschitz constants at most $C t/b$. If the six-staple sum $\Sigma_i$ has length at least one, the conditional law on $S^3$ has tilt at least $\beta$. Its mean squared chord distance from the pole is $O(1/\beta)$ by the spherical cap integral. Both conditional variances are at most $C t^2/(b^2\beta)$ in this case.
* If $|\Sigma_i|<1$, any containing cube with **at least four** entire incident faces internal has $A_{Q_y}\ge2b$ for every value of $U_i$ for sufficiently large $\beta$. Otherwise all its internal staples, in the minimizing gauge, differ from one by at most $6b$. The remaining at most two unit staples cannot reduce the total length below $4(1-6b)-2>1$. Thus every such mark is conditionally constant. At a link in a cube, each of the three transverse coordinates gives two incident faces unless at a boundary, in which case it gives one. Fewer than four internal faces requires **all three** transverse coordinates to be on the boundary. Only $O(t)$ centers can have this property at a fixed link. Their total conditional oscillation in the vector test is $O(t^{-2})$ by the displacement bound and the factor $t^{-4}$. The scalar oscillation is smaller. Projection and clipping are nonexpanding.

In particular for either test $F_i$ the conditional standard deviation is bounded uniformly by $C(t/(b\sqrt\beta)+t^{-2})$. This uses no uniform lower bound on a staple length.

Write $j\sim i$ for a distinct cofacial link and $d_{ij}=x_j-x_i$ for the short displacement. The [row proof §3](WILSON_QUANTITATIVE_MOMENT_ROWS.md#3-tests-of-size-growing-with-the-mesh) gives
$$
 \begin{aligned}
 \Big|\sum_i\mathbb E f_i\big(a_i^2+\sum_{j\sim i}|d_{ij}|^2a_i a_j\big)\Big|
                      &\le C\zeta E,\\
 \Big|\sum_{i,j\sim i}\mathbb E [(V_j-V_i)\cdot d_{ij}]a_i a_j\Big|
                      &\le C\zeta E,\\
             \zeta&=L K\sqrt\varepsilon+t/(b\sqrt\beta)+t^{-2}.
 \end{aligned}                                                       \tag{3}
$$
For clarity, average the full and opposite-only rows for the first estimate since the squared distances are one and one half. Antisymmetrize the first moment row for the second. Removing an inner $Q_i$ costs at most a constant times
$$
           \sqrt E\left(\sum_{i,j\sim i}\mathbb E
                  (P_i a_j)^2\operatorname{Var}_i F_i\right)^{1/2}.
$$
This follows by conditional centering of $a_i$ and Cauchy. Bounded multiplicity then gives the asserted error. The size $LK$ multiplies the row error only.

## 4. Removing exceptional cubes from the selected neighborhood

On the good events of (2),
$$
     |V_j-V_i-d_{ij} f_i|
            \le C\sum_{s-1\le |x_i-y|\le 2s+1}m_y .
$$
Indeed only the cutoff difference remains, with slope $1/s$ multiplied by displacement at most $2s+2$. For either endpoint of the pair the displayed annulus is inside the annulus from $s/2$ to $4s$. Thus (3), $2|a_i a_j|\le a_i^2+a_j^2$ and the negligible tails give
$$
         H(s/2)\le C_0[H(4s)-H(s/2)]+C\zeta+O(e^{-c\beta}).
$$
Here $C_0$ is absolute, in particular independent of $\eta$. Rearranging gives a contraction with $\rho=C_0/(1+C_0)<1$. Starting at $H(4L)\le K+o(1)$ and taking factors of eight down to a radius between $16t$ and $128t$ gives
$$
       H(16t)\le C\big[\beta^{2\eta}(t/L)^\alpha+\zeta\big]
                     +O(e^{-c\beta}),\qquad \alpha=-\log_8\rho>0 .
$$
Take $2\eta<\min(\alpha(u-v),p/2-u,1/2-v)$. The bound is $O(\beta^{-\sigma})$ for some $\sigma>0$. If the centered cube of radius $\beta^w$ has $A>2b$, all the $t$-cubes with centers within $t/8$ contain it for large $\beta$. They contribute at least an absolute positive constant to $Z_{16t}(i)$. This proves the $a$-law assertion.

For the $c$-law use a single replacement of $U_i$. The unnormalized probability of a bad cube is at most $\sum_i\mathbb E a_i^2 P_i 1_{\rm bad}$. On a field with the original small gauge of cost $\le2b$ on the centered cube, the six staples at $i$ are within $6b$ of one in this gauge. The conditional pole is within $12b$ of one, its tilt at least $\beta$, and a new link is within $b$ of that pole except with probability $C/(\beta b^2)$. The same gauge then has cost at most $17b$ on the new configuration. This conditional argument permits a gauge chosen using the original link before the independent replacement. Applying the $a$-law bound and the normalization of the colors proves (1).

