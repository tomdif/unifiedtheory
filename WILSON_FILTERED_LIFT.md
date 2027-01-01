# A local representative of the flat velocity with a strict nonzero-frequency gain

27 December 2026 · Proof for review · [Transverse bound](WILSON_TRANSVERSE_VELOCITY.md) · [Positive matrix lift](WILSON_MATRIX_ENERGY_LIFT.md) · [Gauge comparison](WILSON_COVARIANT_VELOCITY.md)

## 1. Problem and result

Use the [flat stack](WILSON_TRANSVERSE_VELOCITY.md), the two specified pin strengths and the simultaneous tree section. Work first on the cover, coordinatewise in one color. Let $A$ be the derivative at identity of the map from the last field to the **finest** stationary field on that section, including zero rows for tree links. Write $G$ for the finest vertex-to-link forward difference. The tree choice need not be symmetric. With $N=2^J$ there is a real matrix convolution $T$ from final links to fine vertices such that
$$
      L=A+G T,\qquad
             L(q)^*L(q)\preceq N^2 (1-\omega(q)/1000) I_4 .           \tag{1}
$$
These are symbols in final cells, so all fine positions within a cell are included in the rows. Row and column sums of absolute entries of $A,T,L$, weighted by $e^{d/P}$ in final cell distances, are bounded by $P$, polynomial in $N$. The statement periodizes to arbitrary rectangles with aligned cells. Equality in norm occurs at zero.

The freedom $GT$ is useful when testing a gauge-invariant reading at the finest level. It changes neither the transverse map nor the pairing with its gradient at identity. The point of (1) is a localized representative bounded on the **whole** input space. The orthogonal projection onto transverse directions alone has a singular symbol at zero.

## 2. Symmetry and the tree section

The stationary derivative on all lower levels is given by the inverse free Hessian applied to the negative mixed classical Hessian. The [energy estimate](WILSON_PINNED_ENERGY.md#4-solving-for-the-center) gives a spectral interval $[1/P,P]$ and exponential row and column bounds on this inverse. These apply also on the cover. Indeed the finite range matrices periodize, so the spectral bounds on all rectangles hold at the dense set of periodic momenta, hence everywhere. The geometric series gives the weighted bounds. The corresponding link derivatives are convolution kernels in final cells. Equivalently the minimizer on the section solves this quadratic problem at each real momentum.

Average the lower minimizing arrays, as linear functions of the last array, over signed coordinate permutations fixing the origin. The rule and quadratic objective have these symmetries, so each transformed array minimizes with the prescribed last data in some gauge. This use of quadratic minimizers before taking Fourier symbols can be made on large periodic cubes. In the rotated tree section they have the same exponential bounds.

For precision about the gauge correction, solve for the vertex potentials returning a rotated array to the original tree section. Start with zero on final vertices. At each level towards the fine end fix the values on the inherited vertices and sum along the 15 tree edges in the binary cell to cancel the tree entries. Gauge addition at any lower level is its gradient, with the potentials restricting to those at the level above. Thus the pin discrepancies are unchanged by the path identity, and curls are unchanged. The result is the unique minimizer in the original section by positivity of its free Hessian. This operation uses at most $15J$ traversals per vertex within a bounded final distance and only polynomially many rows per cell. Therefore the averaged finest array $A_s$ differs from $A$ by $G T_s$ with the stated local bounds. All identities extend from cubes to the cover by continuity. $A_s$ has the full hypercubic symmetry.

In midpoint phases, write $A_{s,\ell}(q)$ for the unitary fine alias rows at $p_\ell=(q+2\pi\ell)/N$. The principal rows satisfy
$$
                      A_{s,0}(q)=NI+O(P|q|^2).                      \tag{2}
$$
Indeed at zero the harmonic coefficient is $N I$ by the flat optimization. Inversion multiplies both link orientations by minus one and sends the midpoint frequencies to their negatives. Thus the principal matrix is even near zero. Its derivatives through second order are bounded by a polynomial by the exponential kernel bounds and the finite unitary change to aliases. Use the crude bound away from zero to cover the whole zone.

## 3. Filtering the longitudinal directions

Use a polynomial $F$ with $F(0)=1$ and zeros at every nonzero value $\lambda_\ell=\omega(2\pi\ell/N)$, $\ell\ne0$. One choice is
$$
 F_0(z)=\prod_{\ell\ne0}
       \left[(1-z/\lambda_\ell)(1-z/16)^{m_0}\right]^2,
 \qquad F(z)=F_0(z)(1-z/16)^m,
 \qquad m_0=\left\lceil16/\min_{\ell\ne0}\lambda_\ell\right\rceil .
$$
All nonzero $\lambda_\ell$ are bounded below by $c/N^2$. On $[0,16]$ every squared bracket is at most one, by $|1-x|e^{-x}\le1$ for $x\ge0$. The degree and derivative bound for $F_0$ there are polynomial, the latter by differentiating one bracket at a time. The final integer $m$ will be sufficiently large and still polynomial.

Set $L=F(GG^*) A_s$. This leaves transverse directions unchanged and multiplies each fine longitudinal direction by $F(\omega(p_\ell))$. The shifted representative is of the form (1) by taking
$$
                 T=T_s+G^*F_1(GG^*) A_s .
$$
Here $F_1(z)=(F(z)-1)/z$ is evaluated as a polynomial. Its norm is polynomial by the derivative bound and it has polynomial range. Its entries have the required row and column bounds by range counting, increasing the polynomial in the exponential weight. This proves the locality assertions before choosing $m$.

## 4. The norm estimate

Write $w=\omega(q)$ and take $q\ne0$. Resolve a unit input as $y=y_T+y_L$ transverse and longitudinal at $q$. Divide all fine amplitudes by $N$. The total squared transverse output is at most
$$
                    (1-w/200)|y_T|^2
$$
by [the transverse bound (1)](WILSON_TRANSVERSE_VELOCITY.md#1-the-spacing-factor-including-all-aliases), since $(1+w/300)^{-2}\le1-w/200$ on $[0,16]$.

In the principal alias the normalized gradient directions at $q/N$ and $q$ in midpoint phases differ by at most $C w$. This follows by dividing $2N\sin(q_i/(2N))=q_i+O(|q_i|^3)$ and its counterpart at $N=1$ by their norms, using the lower chord bounds. Thus by (2) the principal longitudinal amplitude before the last heat factor is at most
$$
                    (1+P_0w)|y_L|+P_0 w |y_T|.
$$
The principal last factor squared is at most $\exp(-mw/(8N^2))$. For $w>0$, split the preceding square by Cauchy with multipliers $1+K w$ and $1+1/(K w)$ respectively. Choose $K\ge4000P_0^2$. The first coefficient before damping is at most $1+P_1w$ on this interval. The second divided by $w$ is at most $P_0^2(w+1/K)$. Taking $m/(8N^2)\ge P_1+1+4000P_0^2$ makes the first coefficient after damping at most $e^{-w}\le1-w/20$ and the second at most $w/2000$. Here $w e^{-a w}\le1/a$.

For the other aliases $\omega(p_\ell)\ge c/N^2$ and $|F_0(\omega(p_\ell))|\le P_2|q|$ by their exact zeros, the derivative bound and the mean value theorem. Hence the sum of their squared longitudinal amplitudes after filtering is at most $P_3 w e^{-cm/N^2}$ by the operator bound on $A_s$. Increasing $m$ polynomially makes this at most $w/2000$. The transverse parts are orthogonal to all these longitudinal parts. Adding the estimates yields (1). At $q=0$ every high alias has zero transverse part and its longitudinal part is killed exactly. The principal row is $NI$.

We can further increase $m$ by any polynomial in $N$ without invalidating (1). This flexibility will be used for the local positive factorization. No power of the polynomial field size is hidden in a bound on absolute **monomial coefficients** of $F$. Only its operator norm and range have been used.
