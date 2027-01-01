# Green kernel estimates for rotations in four dimensions

28 December 2026 · Analytic argument for review · [Wilson pair identity](WILSON_PAIRED_FORCE_ROTATION.md) · [Gaussian application](WILSON_COLLECTIVE_ROTATION.md)

## 1. Operator cost with arbitrary rotations of individual blocks

Let $\Lambda$ be a finite subset of $\mathbb Z^4$ with zero exterior Dirichlet condition. Let $K$ be the positive nearest-neighbor Laplacian and $G=K^{-1}$, and put $r_x=1+|x|$, $W_{xx}=r_x^2$. Then
$$
  0\le G_{xy}\le C(1+|x-y|)^{-2},\qquad
           \|W^{-1/2}G W^{-1/2}\|_{\rm op}\le C.                    \tag{1}
$$
The same operator bound holds if each scalar entry is replaced independently by any matrix with operator norm at most that entry, even if the choices depend on the configuration. A bounded number of copies at each site costs at most that multiplicity. On links with tail $x$ in a ball of radius at most $R$ at the marked site the usual midpoint weights $1+\min(|x_i-x_k|^2,R^2)$ are uniformly comparable to $r_x^2$.

Indeed the killed nearest-neighbor walk series for $G$ is entrywise dominated by the infinite series. The latter divided by eight in walk normalization has Fourier multiplier $1/\sum_\nu |e^{ip_\nu}-1|^2$. To justify this comparison one can first insert a geometric factor $s^j$ on step $j$, then take $s\uparrow1$ using positivity of the coefficients in position and an integrable $C(1+|p|^{-2})$ bound in frequency. Finite Dirichlet invertibility follows by extending by zero in the energy form. On dyadic frequency shells of radius $a$ near zero, derivatives of the localized multiplier of order $j$ are $O_j(a^{-2-j})$. Integration by parts four times in a largest coordinate gives contributions bounded by $C a^2(1+a|x-y|)^{-4}$. Sum on either side of $a=1/(1+|x-y|)$ and include the smooth remainder.

For the second estimate, a positive Schur weight is $r_x^{-2}$. Indeed
$$
       \sum_y (1+|x-y|)^{-2}r_y^{-3}\le C r_x^{-1}.
$$
For $r_y\le r_x/2$ sum $r_y^{-3}$, for $r_y\ge2r_x$ sum $C r_y^{-5}$, and in between sum the translated inverse square through radius $3r_x$. Apply Cauchy–Schwarz with the Schur weights in each row and sum the transposed estimate. Taking norms of input and output blocks first proves the claimed uniformity.

## 2. Energy of the commutator

Let $\Phi$ be multiplication by real $\phi$ and $D=\Phi G-G\Phi$. For each $x$ one has an exact identity,
$$
       (D K D^\top)_{xx}
          =\sum_{\{y,z\}\subset\Lambda:\ y\sim z}
                       G_{xy}G_{xz}(\phi_y-\phi_z)^2 .              \tag{2}
$$
The sum is unordered. To see this put $g_y=G_{xy}$ and $h_y=\phi_x-\phi_y$. The row is $gh$. For each edge subtract
$(g_y-g_z)(g_y h_y^2-g_z h_z^2)$ from $(g_y h_y-g_z h_z)^2$. The result is $g_y g_z(h_y-h_z)^2$. Boundary edges have zero product since $g$ vanishes outside. The subtracted terms sum to $\langle Kg,gh^2\rangle=0$ since $h_x=0$.

In particular
$$
   \operatorname{Tr}(W^{-1}D K D^\top)
      \le C\sum_{\{y,z\}\subset\Lambda:\ y\sim z}
                       \frac{\log(2+r_y)}{r_y^2}(\phi_y-\phi_z)^2 .  \tag{3}
$$
Indeed $\sum_x r_x^{-2}G_{xy}^2\le C\log(2+r_y)/r_y^2$ by splitting at $r_x=r_y/2,2r_y$ as before. The middle range uses the sum of the inverse fourth power centered at $y$. Apply the arithmetic mean to the two Green factors. Endpoint weights are comparable across an edge.

## 3. The logarithmic cutoff

For $M\ge4$ let $\phi_x=(1-\log r_x/\log M)_+$. The sum in (3) is bounded by an absolute constant because a dyadic shell $r_y\asymp s$ contributes at most $C\log(2+s)/\log^2 M$. At the same time the cost of scalar differences obeys
$$
            \sum_{\{y,z\}:\ y\sim z} r_y^{-2}(\phi_y-\phi_z)^2
                                       \le C/\log M .               \tag{4}
$$
This sum can extend over the entire lattice using the given formula everywhere. Each shell now contributes at most $C/\log^2 M$. Thus if $\log M\ge c\beta$ for some $c>0$, the scalar part of a rotation alone meets the inverse-weight cost requirement $O(1/\beta)$. This last scale assumption is additional when only an **upper** bound on $\log R/\beta$ is available. The operator bound (1) and commutator trace bound (3) do not require it.
