# An inverse moment for the full spatial plaquette Gram matrix

27 December 2026 · Proof for review · [Density comparison](WILSON_STAR_DENSITY_ENVELOPE.md) · [Gaussian matrix](WILSON_GAUSSIAN_OCTAHEDRON.md) · [Related finite-rank limit](WILSON_GRADIENT_GRAM.md)

## 1. Result

For the ordinary four-dimensional $SU(2)$ Wilson law on a periodic lattice of spatial periods at least three and time period at least two, or in stationary time at finite spatial volume, write
$$
 h=(1+b)^{-1/2},\quad t_f=h^{-2}(1-\operatorname{Re} U_f),\quad
 J_{f,(i,a)}=h D_{i,a}t_f,\qquad M=JJ^{\mathsf T}.
$$
Use every spatial face $f$ of a chosen time slice, its spatial links $i$, and the orthonormal tangent frames of [the slice argument](WILSON_PREDICTABLE_SLICE_GRADIENTS.md). $M$ is the scaled gradient Gram on all spatial face variables. Choose any deterministic isometry $W$ of $k$ columns in the face coefficient space, real or complex, and put $M_W=W^* M W$. The rank $k$ may be the full number of faces. Uniformly for $b\ge0$ and $t>0$,
$$
 \boxed{\displaystyle
   \mathbb E\,\#\{\lambda(M_W)\le t\}\le C k\, t^{3/2},\qquad
   \mathbb E\operatorname{Tr}M_W^{-p}\le C_p k\quad(0<p<3/2).}          \tag{1}
$$
There is also the directional estimate
$$
     \boxed{\displaystyle
      \|\langle v,M_W^{-1}v\rangle\|_{L^p}\le C_p |v|^2
                          \quad(1\le p<3/2)}                           \tag{2}
$$
for each deterministic $v$, with no rank factor. These are estimates in the sampled law. They do not require the upper pressure or covariance hypotheses of the finite-rank limiting argument. The present test uses only spatial plaquette half traces in one slice.

## 2. The local lower tail

At a vertex $x$ put
$$
          s_x=s((\operatorname{Im} H_e/h)_e)
$$
for the twelve spatial faces through it based there, with the octahedral incidence matrix of [the star computation (1)](WILSON_OCTAHEDRAL_FACE_CHART.md#1-a-local-map-with-more-link-components-than-faces). We claim $\mathbb P(s_x\le u)\le C u^3$.

Use [the joint density (1)](WILSON_STAR_DENSITY_ENVELOPE.md). In the region where every $\operatorname{Re}H_e\ge1/2$, take $v_e=\operatorname{Im}H_e/h$. Haar in these coordinates has density at most $C h^3$ per face because the chart Jacobian is a numerical constant times $h^3/|\operatorname{Re}H_e|$. The joint law restricted to this region is bounded by $C\exp(-c\sum|v_e|^2)\prod dv_e$. Thus the [Gaussian estimate (1)](WILSON_GAUSSIAN_OCTAHEDRON.md#1-counting-constraints), rescaled by a fixed factor, applies.

On the rest, the same density relative to product Haar is at most $C h^{-36}e^{-c/h^2}$. Use [the Haar consequence (5)](WILSON_GAUSSIAN_OCTAHEDRON.md#3-probability-for-a-fixed-vector-and-summation) at $hu$. The product $C h^{-36}e^{-c/h^2}(hu)^3$ is at most $C' u^3$ for the whole range $0<h\le1$. In particular the exceptional-field contribution also tends to zero with $u$, which would not follow by just bounding the probability of that region.

## 3. From one star to all ranks

For any face coefficients $w$, at a fixed field, the restriction of $J^* w$ to the six links incident to $x$ is the adjoint of the local octahedral matrix applied to the twelve coefficients there, up to orthonormal frame changes. The real trace is unchanged by the face orientation. Thus
$$
     2|J^* w|^2\ge\sum_x s_x^2\sum_{f\ni x}|w_f|^2 ,
$$
since every link has two endpoints. This is the pointwise order
$$
         M\succeq B=\operatorname{diag}(\beta_f),\qquad
                  \beta_f=\tfrac12\sum_{x\in f}s_x^2,\qquad
                  \mathbb P(\beta_f\le t)\le C t^{3/2}.              \tag{3}
$$
Use any one of the four corners in the probability bound. No independence at different corners is needed.

Take an orthonormal eigenbasis $v_j$ of $M_W$. An eigenvalue at most $t$ implies $\sum_{\beta_f>2t}|(Wv_j)_f|^2\le1/2$ by (3). Hence
$$
       \#\{j:\lambda_j\le t\}\le
                 2\sum_f(WW^*)_{ff}\mathbf1_{\{\beta_f\le2t\}} .
$$
Taking expectations gives (1) for counts, and integrating the tail gives the negative trace moments. In particular $M$ is invertible almost surely by using all columns at fixed lattice.

Finally,
$$
     M_W^{-1}\preceq(W^* B W)^{-1}\preceq W^* B^{-1} W .
$$
The second inequality follows by maximizing $2\operatorname{Re}\langle Wv,y\rangle-\langle y,B y\rangle$ first on the range of $W$ and then in the full space. The triangle inequality in $L^p$ with the deterministic weights $|(Wv)_f|^2$ proves (2).

## 4. Endpoint and caution

The threshold $p=3/2$ in (1)–(2) cannot be included uniformly over these tests. For the single face column $W$ the scalar is exactly $4|\operatorname{Im}H_f|^2/h^2$. At any fixed finite coupling the face law has a density bounded below by a positive constant relative to Haar by conditioning on all but one link and using the six incident terms. Near identity the integral of $|\operatorname{Im} H|^{-3}$ diverges. This also explains the exponent in (1).

The count in (1) concerns tangent sensitivity of scalar face readings. It is not a count of singular values of a transfer, and in particular does not satisfy an infrared spectral criterion by itself. The isometry must be independent of the field for the expectation arguments. For a field-dependent choice one can always return to the pointwise lower bound (3).
