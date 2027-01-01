# Exterior decoupling for a growing number of Wilson plaquette sums

[Progress](WILSON_MASS_GAP_PROGRESS.md) · [Transport rate](WILSON_QUANTITATIVE_COVARIANCE.md) · [Local rank](WILSON_LOCAL_JACOBIAN.md) · [Finite checks](scripts/wilson_growing_rank.py) · [Record](data/wilson_growing_rank.json) · [Lean](UnifiedTheory/Audit/WilsonGrowingRank.lean)

A collection of real weighted sums can use every face on a slab. Here the **rank of that collection** can also increase as the lattice is refined. The result applies even to a different discontinuous function of those sums at every mesh. The rate is a small existence exponent. It does not provide a practical lattice size for a given target error.

## 1. Laws of the measurements

Use exactly the ordinary periodic $SU(2)$ geometry, input bounds and conventions of [the quantitative covariance estimate §1](WILSON_QUANTITATIVE_COVARIANCE.md#1-quantitative-inputs-and-result). In particular $4\mid n$, $b\asymp\log n$, and the physical reference period is fixed. The argument is conditional on the stated pressure, transfer and prescribed recursion inputs. Let $L$ be a sufficiently large integer with $L^{29}\le b$. Take any deterministic real matrix $A$ of rank $k$ on elementary faces. Put
$$
 X_f=b(1-\tfrac12\operatorname{Tr}U_f),\quad
 Y=A(X-\mathbb E X),\quad
 Z_f(P)=\tfrac12\sum_{c=1}^3((P\xi_c)_f^2-P_{ff}),
$$
where $P$ projects orthogonally onto discrete curls and the $\xi_c$ are independent standard Gaussian face vectors. Let $\mathcal E$ be any information from links at minimum vertex sup distance at least $4L$ from the used faces. With total variation defined as the supremum over tests of modulus at most one, we obtain
$$
 \boxed{\displaystyle
 \mathbb E\big\|\mathcal L(Y\mid\mathcal E)-\mathcal L(AZ(P))\big\|_{\rm TV}
                    \le C k L^{-1/272}.}                           \tag{1}
$$
[Section 3](#3-sharper-rank-dependence-by-a-second-integration-by-parts) improves the right hand side to $C(k^{132}/L)^{1/140}$.

Replacing the second law by $\mathcal L(Y)$ costs at most a factor two by convexity and the triangle inequality. Constants are uniform in all the weights, in $k$ and in the exterior information. They can depend on the input estimates and the physical reference period.

It suffices to prove (1) for $k$ orthonormal rows, since the general matrix factors through such a basis of its row space without introducing new faces. Total variation contracts under deterministic maps. Rank zero is immediate. For orthonormal rows the [transport estimate (3)](WILSON_QUANTITATIVE_COVARIANCE.md#1-quantitative-inputs-and-result) gives
$$
    \mathbb E W_2^2(\mathcal L(Y\mid\mathcal E),\mathcal L(AZ(P)))
                    \le C k L^{-1/4}.                              \tag{2}
$$

## 2. Smoothing with explicit dependence on rank

Do the calculation for $Y$ and then for $AZ(P)$ without conditioning. Use $D_i$ for invariant link derivatives scaled by $b^{-1/2}$, or standard Gaussian coordinate derivatives respectively. Write $V$ for the potential of the probability measure relative to product Haar or Lebesgue measure, $\mathcal L=\sum_i (D_i^2-D_iV\,D_i)$ for its diffusion generator in this section, $J_i=D_iY$, $J=(J_i)_i$ and $M=JJ^{\mathsf T}$. By [integration by parts and the local derivative estimates](WILSON_PLAQUETTE_NONLINEAR.md#4-uniform-smoothing-of-the-conditional-laws),
$$
 \mathbb E\|J\|_{\rm HS}^2+\mathbb E|\mathcal L Y|^2\le Ck,\qquad
               \sum_i\|D_iJ\|_{\rm HS}^2\le Ck
$$
with the last bound pointwise. These are sums of one-row estimates. For the Gaussian case use the three Hessian blocks $P D_{w^a}P$ for each coefficient row $w^a$, and the eigenvalue $-2$ on centered quadratics. By [the local derivative matrix argument](WILSON_LOCAL_JACOBIAN.md), in either case
$$
           \Pr(\lambda_{\min}(M)\le t)
                    \le C k t^{1/16},\qquad 0<t\le1.     \tag{3}
$$

For $0<\tau\le1/4$ choose a smooth $\chi$ on real symmetric matrices with values in $[0,1]$, zero when $\lambda_{\min}\le\tau$ and one when $\lambda_{\min}\ge3\tau$. Give it Lipschitz constant $C/\tau$ in Hilbert–Schmidt norm. Indeed $\lambda_{\min}$ is 1-Lipschitz by its variational formula. Compose it with a linear ramp from $3\tau/2$ to $5\tau/2$ clipped to $[0,1]$, and convolve with a smooth probability density of radius $\tau/4$. Translation averaging preserves the Lipschitz constant in every dimension. For $B=\chi M^{-1}$ extended by zero off this positive region,
$$
        \|B\|_{\rm op}\le 1/\tau,\qquad
        \|dB[H]\|_{\rm op}\le C\tau^{-2}\|H\|_{\rm HS}.
$$
Use the **operator norm** on the output of the derivative, including the term containing $d\chi$.

The vector divergence for the columns $B J_i$ is
$$
           V_* = B\mathcal L Y+\sum_i (D_i B)J_i .
$$
The product rule gives $\sum_i\|D_i M\|_{\rm HS}^2\le C k\|J\|_{\rm HS}^2$. By Cauchy–Schwarz in $i$,
$$
  \Big|\sum_i(D_iB)J_i\Big|\le C\tau^{-2}\sqrt k\,\|J\|_{\rm HS}^2,
         \qquad \mathbb E|V_*|\le C k^{3/2}\tau^{-2}.             \tag{4}
$$
Only links used in $Y$ contribute. Integration by parts holds first with all other links frozen and then by conditioning on $\mathcal E$. For each smooth compactly supported test $\phi$ the conditional integral of $\chi\nabla\phi(Y)$ equals that of $-\phi(Y)V_*$. Thus translating the conditional law weighted by $\chi$ by $hz$ costs at most $h\,\mathbb E(|z\cdot V_*|\mid\mathcal E)$ in total variation. This follows by integrating the identity along the segment and using smooth tests to compute the norm of a finite signed measure.

Let $\rho_h$ be centered Gaussian noise with covariance $h^2 I_k$. Average over a standard Gaussian $z$ independent of all fields. The mean of $|z\cdot V_*|$ at fixed $V_*$ is at most $|V_*|$. Denoting the unweighted conditional law by $\mu_{\mathcal E}$, we have proved
$$
  \mathbb E\|\rho_h*\mu_{\mathcal E}-\mu_{\mathcal E}\|_{\rm TV}
     \le C k\tau^{1/16}+C h k^{3/2}\tau^{-2}.           \tag{5}
$$
The first term pays for the omitted mass twice by (3). The same estimate holds for the Gaussian quadratic target.

For any test bounded by one, its convolution with $\rho_h$ has Lipschitz constant at most $1/h$, by the one-dimensional first absolute moment in each unit direction. Hence (2) bounds the expected distance between the two smoothed laws by $C h^{-1}\sqrt k L^{-1/8}$. Set
$$
       h=\tau k^{-1/2} L^{-1/16},\qquad \tau=L^{-1/17}.
$$
Both smoothing and transport contributions are now $O(k\tau^{-1}L^{-1/16})$, and $\tau^{-1}L^{-1/16}=\tau^{1/16}=L^{-1/272}$. This proves (1) for all sufficiently large $L$.

## 3. Sharper rank dependence by a second integration by parts

The global inverse moment [in (8) of the local calculation](WILSON_LOCAL_JACOBIAN.md#3-from-local-matrices-to-a-growing-set-of-measurements) strengthens the conclusion. For **both** derivative matrices it says
$$
                   \mathbb E\operatorname{Tr} M^{-1/16}\le C k.
$$
We claim that the right side of (1) can be improved to
$$
                 \boxed{C k^{33/35} L^{-1/140}
                        = C(k^{132}/L)^{1/140}.}                   \tag{6}
$$

Use a smooth cutoff $\chi(J)$ equal to zero for $\sigma_{\min}(J)\le\sqrt\tau$ and one for $\sigma_{\min}(J)\ge2\sqrt\tau$, with Lipschitz constant $C/\sqrt\tau$ in **operator norm**. One can convolve a ramp in the smallest row singular value with a smooth probability density of Hilbert–Schmidt radius $\sqrt\tau/8$. Take the ramp between $5\sqrt\tau/4$ and $7\sqrt\tau/4$. Convolution preserves the operator-norm Lipschitz bound by translation. When the derivative of this cutoff is nonzero,
$$
 \sum_i |D_i\chi|^2\le C/\tau .
$$
Indeed $\|\sum_i v_i D_i J\|_{\rm op}\le C |v|$ for any $v$. For any unit vector $u$ of row coefficients the scalar $u^\mathsf T Y$ is a single measurement with coefficient norm one, so its ordered Hessian has Hilbert–Schmidt norm bounded by $C$. This also gives the pointwise matrix inequality
$\sum_i (D_iJ)(D_iJ)^\mathsf T\preceq C I_k$ by testing against each $u$.

On the full row rank set put $R=M^{-1}J$, $Q=J^\mathsf T R$ and $A_*=\chi R$, extending $A_*$ by zero on the excluded region. Here $Q$ is a projection on derivative coordinates. We have $A_*J^\mathsf T=\chi I_k$ and
$$
              D_iR=M^{-1}(D_iJ)(I-Q)-R(D_iJ)^\mathsf T R .
$$
On $\lambda_{\min}(M)\ge\tau$ the sum over $i$ of the squared Hilbert–Schmidt norms for the first term is at most $C\operatorname{Tr} M^{-2}$. For the second term it is at most $C\|R\|_{\rm op}^2\operatorname{Tr}(RR^\mathsf T)$ by the pointwise matrix inequality. Since $RR^\mathsf T=M^{-1}$, the product rule yields
$$
 \begin{aligned}
 \sum_i\|D_i A_*\|_{\rm HS}^2+\|A_*\|_{\rm HS}^2
   &\le C\tau^{-1}\mathbf1_{\{\lambda_{\min}\ge\tau\}}\operatorname{Tr}M^{-1},\\
 \mathbb E\left[\sum_i\|D_i A_*\|_{\rm HS}^2+\|A_*\|_{\rm HS}^2\right]
   &\le C k\tau^{-31/16}.                                         \tag{7}
 \end{aligned}
$$

For a smooth row field $a=(a_i)$ put $\delta a=\sum_i (D_i-D_i V)a_i$, where $D_i V$ acts by multiplication. Twice integrating by parts gives
$$
 \mathbb E(\delta a)^2
 =\sum_{i,j}\mathbb E\left[(D_j a_i)(D_i a_j)
          +a_i a_j D_iD_j V-a_i[D_i,D_j]a_j\right].
$$
The first term costs at most $\mathbb E\|Da\|_{\rm HS}^2$. The potential Hessian has uniformly bounded operator norm by the fixed face incidence and scaling, or is the identity in Gaussian space. The brackets vanish off a common link, and have bounded structure constants on each link. Hence the last term costs at most $C\mathbb E(|a|^2+\|Da\|_{\rm HS}^2)$. For Gaussian space the fields have at most polynomial growth at fixed $\tau,k,n$, so the identities also follow by compact truncation. Sum this inequality over the rows of $A_*$. By (7) the vector divergence has mean norm at most $C\sqrt{k}\,\tau^{-31/32}$.

The conditional translation proof of (5) uses only $A_*J^\mathsf T=\chi I_k$ and the divergence bound. Its omitted mass is at most $C k\tau^{1/16}$ by the inverse moment. Together with (2), the cost for the two laws is therefore at most
$$
 C\left(k\tau^{1/16}+h\sqrt k\,\tau^{-31/32}
                      +h^{-1}\sqrt k L^{-1/8}\right).
$$
Set $\tau=k^{-32/35}L^{-4/35}$ and $h=\tau^{31/64}L^{-1/16}$. Each term equals the rate in (6). The argument gives vanishing total variation whenever $k=o(L^{1/132})$.

## 4. Low energies and rare events

For a slab of width $r$ ticks put $d=n-2r$. Suppose $d\to\infty$ and the tick energy $\theta\ge0$ tends to zero. Choose
$$
 L=\left\lfloor\min\{b^{1/29},\,d/16,\,1/(8\theta)\}\right\rfloor
$$
with $1/0=+\infty$. Take a function of the $k$ sums bounded by one and center it under the ordinary ring law to give $F$. For the signed transfer measure of [the reflected pairing](WILSON_PLAQUETTE_LIMIT.md#4-consequences-for-arbitrary-separated-linear-readings),
$$
            \nu_F(E\le\theta)\le C (k^{132}/L)^{1/140}.            \tag{8}
$$
Indeed with free gap $j=8L$ the other gap $d-j$ is also at least $8L$. Thus the reflected mark is in the distant record. Its sup norm is at most two. Estimate the expected absolute conditional mean of $F$ by twice (6), then multiply the pairing by $e^{j\theta}\le e$. This includes zero and negative transitions. For fixed positive physical separations and bounded physical energies we can take $L=\lfloor b^{1/29}\rfloor$ eventually, so $k=o(b^{1/3828})$ suffices.

A uniform positive lower bound on the ordinary variance makes (8) a vanishing fraction under that rank condition. More generally, uniform integrability of squares after ordinary variance normalization suffices by truncation and conditional $L^2$ contraction. For a Lipschitz function $f$ of a general matrix of measurements, [the transport result](WILSON_QUANTITATIVE_COVARIANCE.md#5-conditioning-on-distant-links) also gives
$$
 \operatorname{Var}(\mathbb E[f(Y)\mid\mathcal E])
             \le C\,\operatorname{Lip}(f)^2\|A\|_{\rm HS}^2 L^{-1/4}.
$$
Compare with the constant Gaussian expectation in each conditional coupling. This permits $k=o(L^{1/4})$ for orthonormal rows and uniformly Lipschitz functions with bounded ordinary variance, using Cauchy–Schwarz in the reflected pairing.

For **stationary** variance normalization there is a stronger consequence. Assume the trace bounds of [Rare observations](WILSON_RARE_BAND.md#1-a-bounded-test-between-two-low-states), $r=o(n)$ and $n\theta=O(1)$. Take $L=\lfloor b^{1/29}\rfloor$ and use (6) at equal gaps $(n-2r)/2$. For every centered unit-variance function $F(Y)$ in the stationary law, [that argument (4)](WILSON_RARE_BAND.md#2-the-stationary-variance-and-arbitrary-amplitudes) gives
$$
  \|\mathsf P_\theta\mathbb E_\infty[F\mid X_r^{\rm cut}]\|_2^2
      \le C\left((k^{132}/L)^{1/280}+\sqrt{r\theta}\right).
$$
Here $X_r^{\rm cut}$ denotes the entire spatial cut, and $\mathsf P_\theta$ uses absolute energies above the Perron state. No uniform integrability is required. The [two-state examples](WILSON_RARE_BAND.md#5-two-limitations-of-the-transfer-argument) explain the restrictions on width and energy convention.

Even at the stronger rate, this leaves untested the general bounded functions of an entire spatial gauge configuration. The argument supplies no common positive continuum mass. The [finite checks](scripts/wilson_growing_rank.py) and [named Lean lemmas](scripts/CheckWilsonGrowingRank.lean) cover arithmetic and finite inequalities in this proof and the quantitative covariance estimate. The analytic estimates require mathematical review.
