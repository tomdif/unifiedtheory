# Signed Wilson counts with a bound on the inverse Laplacian

[Orientation counts](WILSON_ORIENTATION_COUNTS.md) · [Direct mean](WILSON_MEAN_DIRECT.md) · [Finite checks](scripts/wilson_balanced_counts.py) · [Record](data/wilson_balanced_counts.json)

Two estimates control the complete integer count. They use different parts of the Wilson measure. The first applies to signed counts with limited weight at small momenta and arbitrarily many inputs. The second covers **unsigned** counts on arbitrary sparse sets, even at different thresholds. Both estimates compare laws against distant links.

## 1. Setting and statements

Use probability Haar on the ordinary isotropic four-dimensional periodic $SU(2)$ Wilson lattice of side $n$, with $V=n^4$ and density proportional to $\exp(-\sum_f X_f)$, where
$$
 X_f=b(1-\tfrac12\operatorname{Tr}U_f),\qquad B_f=\mathbf 1_{\{X_f\le t_f\}} .
$$
Take $b\to\infty$, $n\ge b$, and all thresholds in a fixed compact subinterval of $(0,\infty)$. For any $m\ge1$ distinct faces with signs $\epsilon_f\in\{-1,1\}$ put
$$
 N=\sum_f\epsilon_f B_f,\qquad S(x)=\sum_{\alpha}\epsilon_{(x,\alpha)} ,
$$
setting unselected coefficients to zero. The index $\alpha$ runs through the six face orientations and $x$ is the lower corner. Let $\mathcal E$ be information in links at minimum vertex sup distance $d$ from the used faces, with $d\to\infty$ in lattice ticks. Use total variation tested against functions of modulus at most one. Write
$$
 \ell=\lfloor (b/2)^{1/29}\rfloor,\qquad
 \widehat S(p)=V^{-1/2}\sum_x e^{-ip\cdot x}S(x),\qquad
 \lambda(p)=4\sum_{a=1}^4\sin^2(p_a/2),\qquad
 \|S\|_{-1}^2=\sum_{p\ne0}\frac{|\widehat S(p)|^2}{\lambda(p)} .
$$
Here the frequencies are the ordinary torus characters. The constant mode is handled separately.

**Balanced counts.** Assume a common threshold and the hypotheses of [Orientation counts §1](WILSON_ORIENTATION_COUNTS.md#1-observation-and-hypotheses), including $4\mid n$, $b^2/n\to0$, the ordinary and diagonal transfer identities, and bounded $H$ for the unmarked rectangles. If
$$
            \|S\|_{-1}^2=O(m),\qquad
            \left|\sum_x S(x)\right|=o(\ell\sqrt m),              \tag{1}
$$
then
$$
 \boxed{\displaystyle
        \mathbb E\|\mathcal L(N\mid\mathcal E)-\mathcal L(N)\|_{\rm TV}
               \ \longrightarrow\ 0 .}                           \tag{2}
$$
There is no restriction to one pair of orientations or one tick of time. The same result holds for a fixed finite list of thresholds if (1) holds separately on each class, with the **total** $m$ in the two bounds.

**Sparse counts.** Without $H$, any tilted transfer or any further assumptions on $n$, take integer $L\to\infty$ with $L\le\ell$ and $4L\le d$. Then (2) holds whenever
$$
                              m=o(L^2).                            \tag{3}
$$
Here the thresholds may vary independently from face to face and all signs can be positive. For example when $d\ge4\ell$, this allows $m=o(b^{2/29})$ anywhere. Furthermore for *any* $m$ and any threshold assignment, (2) holds in mean over independent fair signs on the used faces, with each law in (2) calculated at the given signs. Pairwise independence of the signs suffices.

For a slab of tick width $r$ with $n-2r\to\infty$, (2) implies that every uniformly bounded function of $N$, centered to give $G$, has $\nu_G(E\le\theta)\to0$ for $\theta\downarrow0$ in tick units. Use the [positive reflected pairing](WILSON_PLAQUETTE_COLLECTIVE.md#2-the-positive-mixed-difference) with a free gap $d\to\infty$, $2d\le n-2r$ and $d\theta\le1$. In the sparse case require also $4L\le d$ as in (3). The reflected record is exterior information, so the absolute correlation tends to zero by (2), while the heat factor on this band is at least $e^{-1}$. This includes every fixed physical energy cutoff at a fixed physical side for which the assumptions hold. It gives a fraction bound when the ordinary variance is bounded below.

## 2. Box estimates and the constant mode

Here we only need $n\ge b$. We record the full-volume estimate
$$
       \left\|\frac1V\sum_x (B_{x,\alpha}-\mathbb E B_{x,\alpha})
                      \right\|_{L^2}\le C/\ell                    \tag{4}
$$
for each orientation, even for different thresholds at different sites. The estimate does not give variance of order $V$ for the sum.

First let $A=V^{-1}\sum_f X_f$. The [direct mean estimate (13)](WILSON_MEAN_DIRECT.md#6-a-separate-refinement-from-the-shared-walls) at each coefficient $t$ between $b(1-1/\ell)$ and $b$ gives
$t\mathbb E_t\sum_f(1-W_f)/V\le 9/2+C/\ell$. Indeed $n\ge t$ and the box lengths there are comparable to $\ell$. For $s=1/\ell$, integrate the derivative of $\log Z(t)$ on that interval to obtain
$$
 \log\mathbb E_b e^{sVA}
   =\log Z(b(1-s))-\log Z(b)
   \le V(9/2+C/\ell)(-\log(1-s))
   \le sV(9/2+C'/\ell).
$$
Thus $\Pr(A>9/2+C'/\ell+u)\le e^{-sVu}$ for $u\ge0$. Integrating this upper tail gives
$\|(A-9/2)_+\|_2\le C/\ell$ and $\|A\|_2\le C$.

Use any packing of the [direct mean proof §§2–5](WILSON_MEAN_DIRECT.md#2-one-packing-and-its-free-coordinates) with box length $L\le\ell$ sufficiently large. Let $\mathcal B$ freeze all links except box interiors, $D_L=(3L+1)(L-1)^3$, and $A_*=\mathbb E[A\mid\mathcal B]$. The box laws are conditionally independent. Write $p_j$ for the conditional mass of the admissible chart of box $j$, zero at an inadmissible boundary. The chart contains the entire event of box action at most $L^5$. Each face is in at most four boxes. Hence
$$
                 \sum_j(1-p_j)\le 4V A_*/L^5 .                    \tag{5}
$$
On the chart, the linear curl on variable faces is $z_j+r_j$ with $z_j$ in the three-color Dirichlet curl range of dimension $3D_L$ and $r_j$ the fixed orthogonal shift on those faces. Set $r_j=0$ for inadmissible boxes. The chart comparison gives the following facts.

* Conditional on the chart the density relative to a standard Gaussian on that range, restricted and renormalized on the chart, lies between $e^{-C/L}$ and $e^{C/L}$. A full Gaussian leaves the chart with probability $O(e^{-cL^5})$ and the lost second moment is exponentially small.
* On any subset of variable faces, the sum of prices differs from the sum of $|z_f+r_f|^2/2$ by at most $C/L$. For all variable faces together the sum of the latter equals $(\|z_j\|^2+\|r_j\|^2)/2$ by orthogonality.

These facts follow from the chart bounds with $\sqrt b\ge L^{29/2}$, including the weighted version of [direct mean (7)](WILSON_MEAN_DIRECT.md). In particular, by nonnegativity off the chart,
$$
 VA_* \ge
     \sum_j p_j\left[(1-C/L)(3D_L+\|r_j\|^2)/2-C/L\right].
$$
There are $\lfloor n/L\rfloor^4$ boxes, so the sum of the $3D_L/2$ terms before losses is $(9/2)V-O(V/L)$. Using (5) gives
$$
 \frac1V\sum_j p_j\|r_j\|^2
       \le C\left[(A_*-9/2)_++(1+A_*)/L\right].
$$
By conditional Jensen and the tail estimate, for each translation of the packing we obtain
$$
 \left\|\frac1V\sum_j\left[p_j\|r_j\|^2+L^4(1-p_j)\right]\right\|_2
                                      \le C/L .                    \tag{6}
$$

Call a face deep if all its vertices are strictly interior to a box. At most $CV/L$ faces fail this test. Write $Q$ for the one-color orthogonal projection onto the direct sum of Dirichlet ranges, and $q_f=Q_{ff}$. For a deep face $q_f\ge 1/16$. Indeed a unit field on one of its edges has curl with that face entry of modulus one and squared norm at most $16$. Pair against $Q e_f$ and use Cauchy–Schwarz. Under the full box Gaussian the three-vector $z_f$ has covariance $q_f I_3$.

For such a face put $h_f(u)=\mathbf 1_{\{|u|^2/2\le t_f\}}$. Uniformly in its possible shift $v$,
$$
 \begin{aligned}
 \Pr\!\left(\left||z_f+v|^2/2-t_f\right|\le C/L\right)&\le C'/L,\\
 |\mathbb E h_f(z_f+v)-\mathbb E h_f(z_f)|&\le C\min(1,|v|^2),\\
 \mathbb E|h_f(z_f+v)-h_f(z_f)|^2&\le C\min(1,|v|).
 \end{aligned}                                                     \tag{7}
$$
The first and last follow from bounded Gaussian density and shell volume at bounded radius. For the middle bound translate the Gaussian density. Its first derivative integrates to zero on a centered ball, and the second derivative has bounded $L^1$ norm since $q_f\ge1/16$.

The first two bounds and the chart comparison imply
$$
  |\mathbb E[B_f\mid\mathcal B]-\mathbb E h_f(z_f)|
       \le C[(1-p_j)+L^{-1}+p_j\min(1,|r_f|^2)] .
$$
Use the deterministic reference zero on the other faces. Summing over one orientation and dividing by $V$, (6) bounds the $L^2$ discrepancy of the conditional mean from a deterministic number by $C/L$. The conditional variance of that average is at most $CL^4/V$ by independent interiors, with at most $CL^4$ faces per box. The other faces either depend on one such interior or are frozen. Taking $L=\ell$ proves (4).

## 3. Small nonzero momenta

Now impose the hypotheses for balanced counts, first with one common threshold. Use only the **ordinary** torus for all Fourier matrices in this section. Write
$$
       T(p)=\widehat C(p)-\widehat C^G(p),\qquad
       R(p)=T(p)+\eta_n I\succeq0,\qquad \eta_n\downarrow0,
$$
where $C,C^G$ are the covariances of the Wilson and finite Gaussian bits from [Orientation counts §2](WILSON_ORIENTATION_COUNTS.md#2-comparing-threshold-covariances-with-gaussian-ones). Hats on covariance kernels denote the Fourier multipliers, without a volume factor. The choice of $\eta_n$ follows from (2) there. The diagonal clock and tilted geometry enter through the four-term contrast theorem below. The raw single-face transfer in each coordinate is ordinary.

For every face type $\alpha$ we have
$$
       \sup_p \lambda(p)R_{\alpha\alpha}(p)\ \longrightarrow\ 0 . \tag{8}
$$
Indeed for sequences of momenta with nonzero limit, the raw diagonal residual tends to zero by [Orientation counts §5](WILSON_ORIENTATION_COUNTS.md#5-a-necessary-variance-excess-for-an-unrestricted-count). This part uses no bound on the zero-mode excess. Away from the corners use the summable differences. At a nonzero corner decrease one angle near $\pi$ to a fixed nearby angle, use axial monotonicity and the uniform continuity of the Gaussian multipliers, and then approach that corner. Lower bounds follow from $R\succeq0$.

For convergence to zero momentum, choose a maximizing axis for $u=\sin^2(p_i/2)$. Keep the transverse angles fixed. Write $S_\alpha(u)$ for the raw Wilson Fourier variance as this axial angle varies. For grid values $0<u\le v\le1/2$ we claim
$$
                          uS_\alpha(u)\le 2vS_\alpha(v).
$$
Subtract the contact-independent baseline $S_\alpha(1)\ge0$ at angle $\pi$. The [axial geometric sum](WILSON_ORIENTATION_CURVATURE.md#4-a-bound-on-all-four-dimensional-fourier-modes) gives nonnegative mixtures of
$$
       D_r(u)=\frac{4(1-u)(1-r^n)(1-r^2)}
                    {((1-r)^2+4ru)(1+r)^2},\qquad 0\le r<1.
$$
The equal-eigenvalue terms give zero at positive $u$. Since $u/((1-r)^2+4ru)$ is nondecreasing and $(1-u)/(1-v)\le2$, the claimed inequality holds termwise, and also for the baseline. This includes a face containing the clock axis by its reversal-even one-step insertion.

Along a sequence with $u\downarrow0$ and $u>0$ choose comparison angles converging to a fixed $\delta\in(0,\pi/2)$, so $v\to\sin^2(\delta/2)$. At those angles $S_\alpha(v)$ is bounded in upper limit by a common constant independent of $\delta$, by the nonzero-limit comparison and the summable Gaussian rows. Use $\lambda\le16u$, then let $\delta\downarrow0$. At zero the multiplier in (8) vanishes exactly. This proves (8) by subsequences.

For the seminorm $|a|_R^2=a^*R(p)a$ we also have
$$
         \sup_{p,\alpha,\beta}|e_\alpha-e_\beta|_R^2\to0 .         \tag{9}
$$
For $\alpha=ik,\ \beta=jk$ the four-term theorem [Orientation counts (6)](WILSON_ORIENTATION_COUNTS.md#3-exact-variance-comparison-for-this-contrast) gives the assertion for
$(1+e^{-ip_j})e_\alpha-(1+e^{-ip_i})e_\beta$. Use the conjugate signs in both phases if the opposite Fourier convention is used. Replacing each multiplier by two costs $o(1)$ in seminorm by (8). This argument includes $p=0$ without dividing by $\lambda$. Relabel axes to cover all pairs sharing one direction. For disjoint types use an intermediate type sharing an axis with each, proving (9).

For any real face weights $w$ put $S_w(x)=\sum_\alpha w_{x,\alpha}$. In each mode write $\widehat w=\sum_\alpha\widehat w_\alpha(e_\alpha-e_{\alpha_0})+\widehat S_w e_{\alpha_0}$ with any fixed $\alpha_0$. By the squared triangle inequality, (8), (9), Parseval and the bounded number of orientations,
$$
 w^{\mathsf T}(C-C^G)w
 \le o(1)\big(\|w\|^2+\|S_w\|_{-1}^2\big)
           + C\,\frac{|\sum_x S_w(x)|^2}{\ell^2}.                 \tag{10}
$$
Indeed at zero $R_{\alpha_0\alpha_0}(0)\le C V/\ell^2+\eta_n$ by (4) and positivity of $C^G$. The $\eta_n$ contribution is absorbed by the first term. The $o(1)$ is uniform in $w$.

## 4. From the covariance to the full signed integer

Take $w_f=\epsilon_f/\sqrt m$. Under (1), the upper bound (10) and $T\succeq-\eta_n I$ imply $w^{\mathsf T}(C-C^G)w\to0$. The [box coupling (4)–(5)](WILSON_ORIENTATION_COUNTS.md#2-comparing-threshold-covariances-with-gaussian-ones) therefore gives
$$
      \frac1{\sqrt m}\,\mathbb E W_1\!\left(
                \mathcal L(N\mid\mathcal E),\mathcal L(N)\right)
                  \longrightarrow 0,                              \tag{11}
$$
where $W_1$ is the minimum expected absolute distance. Indeed the conditional law of the centered normalized statistic and its marginal are both close to the same Gaussian-field statistic. The latter statistic is a sum of threshold bits of a Gaussian field and need not itself be normal.

For a fixed finite list of thresholds, use the weights $\epsilon_f/\sqrt m$ restricted to each class. They have norm at most one. Apply (10) separately and use **one** coupling for all classes. In detail, the box law and auxiliary Dirichlet Gaussian in [Orientation counts (4)](WILSON_ORIENTATION_COUNTS.md#coupling-to-the-projection-in-each-fixed-box) are sampled before evaluating any of the thresholds. Retain all boxes used by any class. Average the sum of the nonnegative Gaussian projection losses over packing translations and choose one translation with loss at most that average. For each class the loss tends to zero in the successive large lattice and large box limits by (3) there. The squared error from each centered normalized sum to its auxiliary statistic tends to zero by (4) there and (10) above. The auxiliary statistics together are independent of $\mathcal E$. The triangle inequality on their sum gives (11) also for the complete signed count.

For clarity we give the smoothing step, common to both the balanced and sparse cases. If $m\to\infty$, select a compatible list of $c m$ targets greedily, keeping their face neighborhoods disjoint. Each chosen target discards only a bounded number of other candidates. The target edges are among the measured links. By [the fair-bit availability estimate](WILSON_EXPONENTIAL_TESTS.md#2-many-exceptions-are-exponentially-unlikely) and independent thinning, with probability $1-o(1)$ there are at least $c'm$ fair bits after additional conditioning. This conditioning includes $\mathcal E$ and fixes all other outputs. Each fair bit affects just its assigned summand. Negative signs amount to complementation and translation. A translated binomial law of size $k$ has variation distance from its unit translate at most $C/\sqrt k$ by unimodality. Thus the expected conditional cost of an integer shift $h$ is at most $C|h|/\sqrt m+o(1)$, also valid marginally. The exceptional error is uniform in $h$.

Convolve both laws with the uniform law on $\{0,\dots,h-1\}$ for $h=\lfloor a\sqrt m\rfloor$ and $a>0$ fixed. The sum of their individual smoothing costs is at most $Ca+o(1)$. The expected variation distance between the smoothed laws is at most $2\mathbb E W_1/h$, by coupling and comparing translates of the uniform law. Apply (11), then send $a\downarrow0$. If $m$ is bounded, (11) already gives (2) since the variation distance on integers is at most $2 W_1$. These alternatives suffice by subsequences.

### Examples of the inverse Laplacian condition

* If the positives and negatives pair within a bounded lattice distance, choose shortest paths between their bases. The signed path flow $J$ has divergence $S$ and $\sum_e|J_e|^2=O(m)$, because each edge sees only a bounded number of paths. In general $\|S\|_{-1}^2$ is the minimum such squared flow norm for divergence $S-V^{-1}\sum_x S(x)$. Fourier transformation gives a row of squared norm $\lambda(p)$ for each nonzero mode of divergence. Cauchy–Schwarz gives the lower bound and the adjoint row divided by $\lambda(p)$ attains it. Thus arbitrary signs can also be certified by a flow, without a proposed pairing.
* Opposite signs on arbitrary faces at the same base point have no scalar cost, even if the two orientations are disjoint. A single orientation with alternating signs on a full coordinate line, plane or spatial cut is another example.
* On any one coordinate line of bases $\|S\|_{-1}^2\le C m$ for **all** sign patterns. Write $s$ for the restriction to the line. Then $|\widehat S(p)|=n^{-3/2}|\widehat s(p_1)|$ for the unitary one-dimensional transform. At fixed $p_1$ the sum of $\lambda(p)^{-1}$ over transverse momenta, omitting the full zero, is at most $Cn^3$. The transverse zero costs at most $Cn^2$ when included. At transverse grid radius $j\ge1$ in the maximum norm there are $O(j^2)$ points each costing $O(n^2/j^2)$. Now apply Parseval and $\sum |s|^2\le6m$. Thus the signs can segregate on two macroscopic half-lines, provided their total satisfies (1).

## 5. Sparse counts at arbitrary thresholds

This proof uses the packing of §2 with $4L\le d$. First choose its translation uniformly, as a proof device. At a fixed translation freeze the complement of the interiors of boxes with a deep measured face. This includes $\mathcal E$. The conditional law in each retained box is exactly the law used in §2 because it depends only on its boundary. Estimates involving (6) can therefore be taken in the original marginal law of the boundaries. For a fixed measured face the probability over translations of failing the deep condition is at most $C/L$. For deep faces write $j(f)$ for the box. By (6), translation covariance of the packing, and the bound on the number of faces per box,
$$
 \mathbb E_{\rm tr}\mathbb E
 \sum_{f\ {\rm deep,\ used}}
       \left[(1-p_{j(f)})+\min(1,|r_f|^2)\right]\le Cm/L .          \tag{12}
$$
Indeed the mean over translations for each given face is the mean over all $V$ faces of its type, and $\min(1,|r_f|^2)\le (1-p_j)+p_j |r_f|^2$.

Given the frozen links couple each retained box to a full standard Gaussian on its three-color Dirichlet range. On the chart match its coordinates with the Gaussian by common density, using the conditional density comparison of §2. The match fails with probability at most $1-p_j+C/L$ including the omitted chart. Use independent couplings in different boxes. Thus the $z_j$ together have their fixed product Gaussian law independently of the frozen links. Write
$$
 N_0=\sum_{f\ {\rm deep,\ used}}\epsilon_f h_f(z_f),\qquad
 N_r=\sum_{f\ {\rm deep,\ used}}\epsilon_f h_f(z_f+r_f).
$$
For each fixed translation $N_0$ is independent of $\mathcal E$. On a match an actual bit can differ from the shifted bit only in the first event of (7). No conditioning of the Gaussian on that match is needed for the upper bound. By (7), (12) and the expected number of omitted faces,
$$
            \mathbb E_{\rm tr}\mathbb E |N-N_r|\le C m/L .
$$
By the second bound of (7) the expected absolute conditional mean of $N_r-N_0$, also averaged over translations, is at most $C m/L$.

The remaining *centered* errors need a variance estimate within one box. Here is a Gaussian inequality for any fixed frozen data and any collection of the deep faces. If $a_f(z_f)$ are square-integrable functions then
$$
            \operatorname{Var}\left(\sum_f a_f(z_f)\right)
                        \le16\sum_f\operatorname{Var}(a_f(z_f)).    \tag{13}
$$
Indeed $z_f/\sqrt{q_f}$ are standard three-vectors with cross covariance $\rho_{fg} I_3$, where $\rho_{fg}=Q_{fg}/\sqrt{q_fq_g}$. This correlation matrix is positive semidefinite with operator norm at most $16$ since $q_f\ge1/16$ and $Q$ is a projection. Expand the centered functions in the orthonormal product Hermite basis. A pair of distinct multi-indices has zero cross expectation, and a matching index of total degree $k$ contributes the factor $\rho_{fg}^k$. This follows by multiplying the normal exponential generating functions and taking expectation, which gives $\exp(\rho_{fg} u\cdot v)$. For $k=1$ use the norm bound on $\rho$. For $k\ge2$ the absolute row sums of these powers are bounded by $\sum_g\rho_{fg}^2\le16\rho_{ff}=16$ using $\rho^2\preceq16\rho$. Summing the quadratic forms over the indices proves (13), first for polynomials and then by $L^2$ density.

Use (13) on the signed differences of the shifted and unshifted bits conditional on the frozen links. By the third bound of (7) the expected conditional variance averaged over translations is at most
$$
 C\mathbb E_{\rm tr}\mathbb E\sum_{f\ {\rm deep,\ used}}\min(1,|r_f|)
                           \le Cm/\sqrt L,
$$
by (12) and Cauchy–Schwarz. Combining all three terms proves
$$
        \mathbb E_{\rm tr}\mathbb E|N-N_0|
           \le C\left(m/L+\sqrt m\,L^{-1/4}\right).               \tag{14}
$$
Choose a fixed translation with no larger error. Compare both laws in (11) with the law of $N_0$ at that translation. The right side of (14) is $o(\sqrt m)$ under (3), giving (11) and hence (2). This uses the first-order cancellation in the conditional means separately from the variance estimate.

Finally, for random signs choose the same coupling before the signs are drawn. Let $D_f$ be the difference of the actual and reference bits on each measured face, taking zero as the reference on omitted faces. From the chart error and (7), (12) we have $\mathbb E_{\rm tr}\mathbb E\sum_f D_f^2\le Cm/\sqrt L$. Taking expectation over the signs gives
$$
          \mathbb E_\epsilon\left|\sum_f\epsilon_f D_f\right|^2
                   =\sum_f D_f^2 .
$$
Thus the expected coupling cost divided by $\sqrt m$ is at most $C L^{-1/4}$ for a suitable fixed translation. The same smoothing argument, with the signs held fixed when comparing the conditional and ordinary laws and then averaged, proves the random-sign assertion. It also applies with a sign-dependent exterior record at the stated uniform distance, since every relevant Gaussian reference is independent of the whole distant exterior.

These hypotheses leave the unrestricted positive count on a macroscopic set open. See [count bands](WILSON_COUNT_BANDS.md) for additional geometric cases and [the two-source argument](WILSON_THRESHOLD_INSERTION.md#11-the-whole-signed-count) for a result on particular prescribed histories. In particular (4) still permits an excess much larger than one in the variance per site. A vanishing excess at the constant mode or an alternative control of the corresponding long-distance signal requires additional input.

