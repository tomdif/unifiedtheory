# A conditional free-field limit with relative boundary on polynomial Wilson boxes

28 December 2026 (New York) · Proof for review · [Link projections](WILSON_LOG_PROJECTION_LAW.md) · [Nonlinear curvature](WILSON_RELATIVE_CURVATURE_FLUCTUATIONS.md)

## 1. Fields and topology

Set $B=\sqrt b$, $B\le m\le B^{1+1/2000}$ and $l=m+1$, with periods greater than $400m$. Work at the exteriors of [the projection law](WILSON_LOG_PROJECTION_LAW.md#1-result-for-the-true-conditional-law), simultaneously for the two fields below. Both use the relative Coulomb representative and subtraction of their conditional means given the exterior. The claim is uniform along any sequence of such exteriors.

Use the continuum one-form functions of [the mode description](WILSON_CONDITIONAL_MAXWELL_MODES.md). For two-forms indexed by $i<j$ use functions with normalized cosines in those two directions and normalized sines in the other two. Thus $q_i,q_j\ge0$, other coordinates of $q$ positive. On faces meeting a free edge evaluate at $(x+(\hat i+\hat j)/2)/l$ for face base $x$ and multiply by $l^{-2}$ for discrete normalization. These form a counting orthonormal basis by the separate trigonometric sums. Indeed both face directions range from $0$ to $l-1$ and the transverse base coordinates from $1$ to $l-1$. The discrete mode range in all directions is $q_j<l$.

Write $A_B$ for the continuum one-form series whose coefficient in each direction and color is $l^{-1}$ times the corresponding discrete coefficient of $X-\mathbb E_F X$ in the full component basis. Write $F_B$ for the continuum two-form series with coefficients the discrete coefficients of $\mathcal F-\mathbb E_F\mathcal F$ as in [the nonlinear comparison](WILSON_RELATIVE_CURVATURE_FLUCTUATIONS.md). All omitted modes are zero. On $j$-forms use the Hilbert norm
$$
              \|f\|_{-s,j}^2=\sum_{q,\text{component},\text{color}}
                              (1+|q|^2)^{-s}|f_{q,\text{component},\text{color}}|^2 .
$$
Denote by $A_\infty$ the centered Gaussian one-form in the transverse continuum basis with independent polarizations and colors, with variance $1/(\pi^2 |q|^2)$ in every available polarization from the mode description. Its exterior derivative has coefficients $\pi(q_i A_{\infty,j}(q)-q_j A_{\infty,i}(q))$, including zero when both associated frequencies vanish. This is a free Maxwell potential in transverse gauge with relative boundary conditions, in three independent colors.

For $s>1$ and $t>2$,
$$
             \boxed{\displaystyle
          (A_B,F_B)\ \Rightarrow\ (A_\infty,d A_\infty)
                     \quad\text{in }\|\cdot\|_{-s,1}\oplus\|\cdot\|_{-t,2}.}  \tag{1}
$$
This is convergence in law in the specified series spaces. It is conditional on the actual exterior data, with a set of admissible exteriors of probability $1-O(B^{-\infty})$, and integrating the centered laws gives the same convergence.

## 2. Proof

On any fixed frequency set the coefficient law of the links converges to the described Gaussian by [the mode projection comparison (1)](WILSON_CONDITIONAL_MAXWELL_MODES.md#2-a-continuum-normalization). The direction rotation there tends to the identity. The discrete curl of a link mode in the face basis uses the matrix $a\mapsto s(q)\wedge a$ by the forward sine difference identity. Here $s_i(q)=2\sin(\pi q_i/(2l))$ with $l\,s_i(q)\to\pi q_i$. This proves joint finite-coordinate convergence with the linear curl in place of $F_B$.

By the covariance part of [the projection law (1)](WILSON_LOG_PROJECTION_LAW.md#1-result-for-the-true-conditional-law), the second moment of each one-form coefficient is at most $C/(l^2 w_q)\le C'/|q|^2$. The corresponding second moment for the discrete curl coefficient is at most $C$ since $|s(q)|^2=w_q$. There are at most $C r^3$ indices with $r\le |q|<r+1$, counting components and colors, by the disjoint unit-cube volume comparison. Thus the expected squared tails of these two series in the stated spaces tend uniformly to zero. The Gaussian series satisfies the same estimates.

Finally every normalized discrete face basis function has supremum at most $4l^{-2}$ uniformly over its frequencies. By [the curvature bound (1)](WILSON_RELATIVE_CURVATURE_FLUCTUATIONS.md#1-a-comparison-for-smeared-faces) the expected squared norm in $\|\cdot\|_{-t,2}$ of the difference of $F_B$ from the linear curl series is at most
$$
                 C B^{-3/1000}\sum_{r\ge1} r^3(1+r^2)^{-t}
                                                   =O_t(B^{-3/1000}).
$$
In particular this comparison covers all lattice frequencies in a negative-order norm. Testing any bounded Lipschitz function of the two series, truncate to fixed frequencies using the tail estimates, take the box limit and then increase the cutoff. This proves (1).

## 3. What is left out of the limit

In physical units with mesh decreasing exponentially in $b$, these boxes shrink to a point. Their identification with the continuum unit cube in (1) uses the box length as the unit of distance. No comparison is supplied for the unsubtracted exterior-dependent means. Nor does (1) construct a non-Gaussian continuum Yang–Mills theory on $\mathbb R^4$ or prove a spectral gap for its Hamiltonian. The argument measures fluctuations inside a specific range of bare observation sizes. It is consistent with free behavior at short distances.

