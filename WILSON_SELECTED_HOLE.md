# An open energy interval in the unselected hierarchy suffices for the selected theory

26 December 2026 (New York) · Proof for review · Conditional on the continuum data specified below

## 1. The claim and the precise input

Suppose the data of [YM.Spec.Final](https://github.com/yang-mills-group/YM/blob/55ba9fc36293b3f4d52c6b1f813169a0be76ee98/submissions/openai-20261028/submission/YM/Spec/Closed.lean) are available for a particular gauge group and Wilson extraction. Below we use their mathematical contents. We inspected definitions at this revision and do not assert a new build or a verification of the upstream construction. Time is the last coordinate, with positive frequency $e^{isE}$ and continuation to $s+it$ giving $e^{-tE}$.

Write $S$ for the unselected hierarchy, $S_\xi$ for the phase tables, and $*$ for the chosen phase. For a point word $A$ with strictly positive, pairwise distinct Euclidean times, use the OS (Osterwalder–Schrader) reflection $\Theta$ including the label operation. Use all primary labels, with arbitrary fixed positions. Let
$$
 C_A(t)=S((\Theta A)\,\tau_t A)
       =\int_{[0,\infty)}e^{-tE}\,d\mu_A(E),\qquad t\ge0 .
$$
Here $\mu_A$ is finite and positive. Use the OS semigroup in the time direction. Suppose **one common open interval** $I=(a,b)$ with $0\le a<b<\infty$ satisfies
$$
                   \mu_A(I)=0\qquad\text{for every such }A.          \tag{1}
$$
Then in the selected Wightman theory, on the entire orthogonal complement of the vacuum,
$$
             H\ge b,\qquad
             \operatorname{supp}\mathsf P\ \subset\
           \{0\}\ \cup\ \{(p,E): E\ge\sqrt{|p|^2+b^2}\}.            \tag{2}
$$
Here $\mathsf P$ is the joint translation projection measure on the full space. This does not require the absence of additional zero modes of the **unselected** system. In particular we can test (1) without a clustering estimate to fix the vacuum in a mixture.

The same conclusion with $b$ holds if, for every $A$, there is $K_A<\infty$ with
$$
        C_A(n)-C_A(n+1)\le K_A e^{-bn},\qquad n=1,2,\ldots .        \tag{3}
$$
Indeed the left side is a Laplace moment with the additional nonnegative factor $1-e^{-E}$, strictly positive away from zero. Positive mass in any compact subinterval of $(0,b)$ contradicts (3) by taking $n$ large. For this alternative take $a=0$.

## 2. From the mixture to every character

Here are the upstream structures involved, relative to the submission linked above.

* YM/Phase/Mixture.lean, Resolution.Out and Selection.Certificate, supply a compact metric character space, full support, continuous evaluations of the algebra, the whole-word character identity and a hierarchy at each character. Translation of a separated word into a slab and Resolution.barycenter give continuity in $\xi$ and the integral formula for all separated words.
* YM/OS/Schwinger.lean and YM/OS/Dynamics.lean use the reflected point-word Gram kernel and give the coordinate OS contraction semigroups. In particular $C_{A,\xi}(t)$ has a finite positive Laplace measure $\mu_{A,\xi}$ also for phases other than the chosen one. The Gram construction includes complex linear combinations. Only separated words are required in this argument.

For each fixed $A$, push the measures to $x=e^{-E}\in[0,1]$. All nonnegative integer moments are continuous in $\xi$ and integrate to those of the unselected measure, including the zeroth moment. In particular the masses are bounded on the compact phase space. Uniform polynomial approximation therefore gives both statements for every continuous test of $x$. Take a continuous test nonnegative, zero outside $(e^{-b},e^{-a})$ and strictly positive inside. By (1) its integral in each phase is a nonnegative continuous function with zero phase average. By full support it vanishes **at every character**, even one with zero individual probability.

Thus the projection of each OS point-word vector onto $I$ vanishes in each phase. By the projection property the same holds for every mixed matrix element between these words. The empty word is stationary. In particular any strictly ordered list of Euclidean points can be split at any internal gap and read as such a mixed pairing. Move the cutting plane strictly into the gap, reflect the earlier list back with the OS involution, and use the later list as the other word. The order can be restored using permutation symmetry on separated points. Varying the gap by $t\ge0$ inserts $e^{-tH_{\mathrm{OS},\xi}}$. Kernels of these words are continuous on separated configurations, so their norms are bounded on compact sets of spatial variables at the fixed strict times.

## 3. Identifying the real-time spectral test

We give details of the passage to the physical Hilbert space. We do **not** assume a unitary identification of two completions. The selected contour in YM/Boundary/Contour.lean gives a jointly continuous function $F(z,\mathbf x)$ on the ordered imaginary-time tube, holomorphic in the complex times, equal to the selected Schwinger values on the imaginary section. Its boundary on every strictly increasing height ray is the joint tempered distribution $W$ on **all joint Schwartz tests**. The contour takes labels in the union of the field spaces, covered by the pins (YM/Euclid/Union.lean, covered). The quotient map allows representatives among the original primary labels. The selected phase retains the null spaces. YM/Fields/System.lean, Wightman.Realizes, gives covariance, the adjoint identity, the vacuum moments, dense cyclic span, forward spectrum, and uniqueness of the translation-invariant vacuum. We use these properties for words of each length $r\ge2$.

Write $u_j=t_{j+1}-t_j$, $1\le j<r$, and use $t_1$ as common origin. Translation invariance suppresses the origin, so $W$ is constant in that variable in the distributional sense. Let $\widehat W$ be its partial Fourier distribution with synthesis $e^{i u\cdot e}$ in the gaps, keeping the spatial positions. The support in $e$ lies in the closed positive orthant. To see this, translate all the real times strictly to the right of cut $j$ by $s$. This changes exactly gap $j$ by $s$. On product smearings the resulting pairing is a matrix element of $e^{isH}$, by moving the earlier factors to the bra using the adjoint identity and translating the later ones by covariance. Thus integration against $g(s)$ kills it whenever
$$
                 g_+(E)=\int g(s)e^{isE}\,ds
$$
is smooth with compact support in $(-\infty,0)$. This operation is continuous on joint Schwartz tests, since the seminorms of translated tests grow at most polynomially in $s$. Tensor products span a dense subspace. Hence $g_+(e_j)\widehat W=0$ for all these filters, proving the support assertion for each $j$.

For complex gaps $u+ih$, $h_j>0$, the continuation after a compact smooth spatial test $\varphi$ must equal
$$
  \left\langle\widehat W,\ 
              \varphi(\mathbf x)\,\chi(e)
              \exp\{i u\cdot e-h\cdot e\}\right\rangle .            \tag{4}
$$
The Fourier normalization is absorbed in the distribution. Use a product of smooth cutoffs equal to one for each $e_j\ge-1$ and zero if some $e_j\le-2$. The test in (4) is Schwartz, locally holomorphic in the complex gaps, with at most polynomial bounds in the real gaps at every fixed positive height, uniform for heights on compact subsets. Its tempered boundary is $W$, by multiplying the Fourier-transformed joint test by $\chi(e)e^{-h\cdot e}$ and passing to the limit in Schwartz seminorms.

Here is a uniqueness argument so that the polynomial bounds are not additional assumptions on the contour. Fix increasing heights $y$ of the original $r$ times and a smooth compactly supported joint test $\psi(t,\mathbf x)$. Smear $F(t+zy,\mathbf x)$ against it, for $\Im z>0$. Compare to (4) smeared with the same test, using the gap increments of $zy$. Both are holomorphic in $z$ by compact smearing. At $z=s+i\epsilon$ change the real time variables to move $s y$ into a translation of the test. On compact $s$-intervals these translates form a compact family in a single test space of fixed compact support. Boundary convergence as $\epsilon\downarrow0$ is uniform on this family. Indeed the pairings are continuous functionals on this Fréchet space, pointwise bounded by convergence and interior continuity, hence equicontinuous by uniform boundedness. The same holds for (4). The difference thus extends continuously to zero values on the real axis. Schwarz reflection and uniqueness imply that it vanishes in the upper half-plane. At $z=i$ this proves equality of distributions at height $y$. After compact spatial smearing both functions are continuous in real times, hence agree at every real time. Every strictly positive set of gap heights occurs this way.

## 4. Cutting one gap and taking the boundary

Fix positive imaginary gaps $h$, a cut $j$, and real spatial positions. At the imaginary section split strictly inside gap $j$, as in §2. Increase just this complex gap by $z$ with $\Im z>0$. On $z=it$ for $t>0$ the value equals the corresponding OS pairing with $e^{-tH_{\mathrm{OS},*}}$. By one-variable uniqueness it equals the pairing with $e^{izH_{\mathrm{OS},*}}$ on the upper half-plane and by continuity on its real edge. The edge stays strictly inside the original ordered tube. This pairing is bounded uniformly along the real edge for spatial positions in any fixed compact set, by the two fixed OS norms.

Now take $g_+$ smooth with compact support in $I$. Integrate in the real increment $s$ against $g(s)$ and against $\varphi$ in space. The result is zero by §2. In (4) this operation simply inserts $g_+(e_j)$, valid by polynomial growth and Schwartz decay. We have obtained a holomorphic function of **all** gaps which vanishes when they are all purely imaginary with positive imaginary parts. Successive one-variable uniqueness gives zero throughout the product of upper half-planes. Taking its distributional boundary,
$$
                        g_+(e_j)\,\widehat W=0.                      \tag{5}
$$
This holds for every cut, every number of fields and every list of labels. Passing to the boundary here uses only Schwartz convergence of the damped tests as in (4), with one additional smooth multiplier. In particular one has not interchanged a noncompact real translation integral with an uncontrolled boundary limit of the original contour.

For smeared word vectors $\Psi,\Phi$, (5) says $\langle\Psi,g_+(H)\Phi\rangle=0$ by exactly the real translation calculation in §3. Pairings involving the empty word vanish because $g_+(0)=0$. The operator is bounded, so the dense cyclic span gives $g_+(H)=0$ and hence $\mathbf1_I(H)=0$.

## 5. Why the lower edge can be positive

By the group law and uniqueness of the Fourier transform of finite measures, Lorentz transformations transport the joint translation spectrum by the dual action. The support is invariant. In the Euclidean dual-coordinate convention of YM/Mink/Geometry.lean the dual action has the same boost orbits as the ordinary action, with the corresponding sign choice of the rapidity. Each nonzero forward vector of mass $\mu$ has an orbit reaching **every** energy strictly above $\mu$. For example a timelike vector can be put at rest and then boosted to $\mu\cosh r$. For a null vector a parallel boost multiplies its positive energy by $e^r$. Thus any nonzero support point with $\mu<b$ would yield one with energy strictly between $\max(a,\mu)$ and $b$, contradicting (5). Energy zero implies spatial momentum zero, and the joint zero subspace is the vacuum line by the uniqueness axiom. This proves (2).

Nothing in the argument constructs the interval (1). A test of a few channels, a small numerical signal, or a missing interval that shrinks to a point would not be the stated premise. The theorem applies to a specified reconstructed theory. The transfer estimates elsewhere in this series are principally for $SU(2)$.

