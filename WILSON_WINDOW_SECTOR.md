# A prescribed terminal momentum with more widely spaced aliases

I checked §§1–6 of [the continuum report](wilson_swarm/results/continuum-20261231T204955432517Z.md), referred to as R below. The absolute-sector argument survives the audit. Its filter can be sharpened on the actual mesh sequence. The improvement concerns what it would suffice to bound. An infrared upper bound for Wilson theory is still missing.

## 1. Statement

Use the funded construction and a reconstructed character as in R. Let \(P\) be the retained physical period, \(D\) the full mesh denominator and \(L=PD\). Use the ordinary transfer at this pair's coefficient, normalized by its Perron value, with \(Q_t=Q^{tD}\), energies \(E_i=-D\log\lambda_i\) on the positive spectrum, \(Z=\mathrm{Tr}\,Q_P\) and spatial labels \(m_i\in(\mathbb Z/L)^3\). Include all electric sectors. Write \(m\) for the bottom of the positive energy spectrum of the character. For an integer \(M\mid D\), put

\[
 z_{v,M}(s)=\sum_{m_i\equiv v\pmod{PM}}e^{-sE_i},\qquad
 \rho=\frac P{1+\|v\|_\infty}.
\]

Use a small integer representative \(v\in\mathbb Z^3\). Suppose \(\rho\to\infty\) and \(M\le C\rho^\gamma\) for any fixed finite \(\gamma\ge0\). Then for \(s\sim\alpha\log P\), \(\alpha>0\), \(sD\) even, and \(0<\delta\le1\),

\[
 \boxed{\quad \log(1+z_{v,M}(s))\le P^{1-\delta+o(1)}
       \quad\text{cofinally}\quad\Longrightarrow\quad m\ge 3\delta/\alpha.\quad}       \tag{1}
\]

Cofinality requires arbitrarily large retained periods and arbitrarily late full meshes there. All conditions on the witnesses must hold jointly. Ordered lower bounds apply beyond a period threshold and then beyond a mesh threshold depending on that period. A single prescribed diagonal need not meet them.

For example take \(v=(1,0,0)\) and \(M\) the largest construction denominator \(D_j\le(P/2)^\gamma\). It divides every subsequent \(D\). For fixed \(\gamma>0\) one has \(M=P^{\gamma+o(1)}\). Indeed \(D_{j+1}/D_j\) is the block factor bounded by \(\widehat\beta_j=\mathrm{bar}+\mathrm{slopeConstant}\log D_j\) by the funded log budget. See the upstream YM files `Lattice/Scale.lean`, `RG/History.lean` and `OPE/Log/Plans.lean` (`LogPackage.money`, `OnBudget.mesh`). Thus (1) needs only one odd class whose physical momentum aliases are spaced \(2\pi M\) apart. In R the spacing was \(2\pi\). The fine label still ranges over \((D/M)^3\) possibilities. Setting \(M=D\) throughout an ordered tail is unjustified.

## 2. Construction input and checks

The exact input needed for the finite argument is the following. For fixed \(m<a_0\) and arbitrarily large **fixed** integer \(d\), there must be real gauge-invariant local readings \(G\), bounded by one, of fixed support in a unit time slab. They must be normalized \(d\)-fold unit differences along each spatial axis of uniformly bounded local readings. For the slab insertion \(B\) require on the ordered tails

\[
 \sum_{0<E_i-E_j<a_0}
 Z^{-1} e^{-(P-2)E_j}|B_{ij}|^2\ge c>0.                         \tag{2}
\]

The one-tick modulus used for R's relative-momentum result is unnecessary here. Constants may depend on the detector.

I checked the interfaces used to obtain (2) against the local upstream sources under `tmp/ym-20261028-upstream/submissions/openai-20261028/submission/YM`. This takes the upstream construction and reconstruction theorems as inputs. The following qualifications matter.

* `R2I/Campaign/Accepted.lean` supplies `Broad.logBudget` and `Broad.refine` on the same family, with `Ordered` on the full mesh and retained periods. The `Origin` approximation in `Next/UV_STRESS/Atom.lean` needs the stock and scrim from that package via `OPE/Rough/Factory.lean`. A bare limiting table would not supply it. In `MergeProof/South/FinalG.lean`, `inTime` allows an arbitrary order. First fix a sufficiently fine reference level for all real labels and all strict margins, then use `Stock.Tabs.opened` for the intermediate level and choose the accuracy. The cap is uniform only **after** fixing the accuracy.
* The small-time density argument uses bounded narrow letter slabs with **fixed** internal margins from `OS/Slabs.lean`. Vary their positive free gaps, including the gap at the reflecting plane. Analyticity in those gaps propagates orthogonality on an open box to every positive placement. The widths can be taken small enough for each word separately. On positive energies the boost argument in R excludes the countable coordinate planes killed by the unit differences. Smooth strict smearing preserves a nonzero filtered vector. Full support, continuity and the same-table barycenter in `Phase/Mixture.lean` transfer the squared norm to the ordinary hierarchy by polynomial approximation in \(e^{-H}\). These steps use the character reconstruction with forward spectrum and boosts.
* For the regulator passage use **independent** smearing variables for each copy. Integer-delay moments of the original readings converge in the ordered sense. For a fixed continuous compact filter in \(x=e^{-(E_i-E_j)}\), a failure on cofinal pairs would give pairs matching the first \(n\) moments within \(1/n\) for each successive \(n\), still failing the filter. A weak subsequential limit on \([0,\infty)\) has the same moments by the next-moment bounds. Their boundedness forces support in \([0,1]\), where they determine the measure. This avoids assuming any uniform convergence in the delay.
* For bounded substitution use the alternating line of interior tiles in `Cells/Certificate.lean` and `Cells/Tiling.lean` as in R §3. With \(l=D/D_J\), \(K=PD_J\) even, the line gives the normalized Schatten \(K\)-norm bound for an error insertion on \(l-1\) ticks padded by half a tick on each end. The unused tiles carry one. The error is bounded by its root test. A **single** approximation at accuracy one first bounds the root norms of the original letters by the triangle inequality. This keeps the subsequent telescoping constant independent of the possibly divergent caps at smaller accuracies. Transfer Hölder applies since \(Kl=L\) and the fixed strict margins accommodate the padded letters. The reflected norm controls the norm after positive band projection. Normalize by the final fixed cap only after preserving positive weight. No rate for the cap or the ordered limit is used.

## 3. Finite estimates being used

Take the grid \(\Omega\) of R §4, with \(J\asymp P\) sites in each spatial axis at fixed sufficiently large integer spacing. For even \(k\ge8\) and \(d>3k\), average over **all** ordered tuples in \(\Omega^k\), including repetitions. Write \(B_x\) for the insertion of \(\prod_{r=1}^k G_{x_r}\). Let \(\nu\) average the positive weights \(Z^{-1} e^{-(P-2)E_j}|(B_x)_{ij}|^2\) at \(\omega=E_i-E_j\), restricted to \(m_i\equiv v\pmod{PM}\). Write \(A(t)=\int e^{-t\omega}d\nu\). Let \(C(h,t)\) be the unrestricted transform with the terminal factor \(e^{2\pi i m_i\cdot h/P}\). For allowed tick counts and \(2(2+t)+1\le P\), R gives

\[
 0\le C(h,t)\le C_k[(1+|h|_\infty)^{-d/2}+P^{-k/2}],
 \qquad C(0,t)\ge c^k e^{-ka_0t}.                                 \tag{3}
\]

Here and below distances are periodic and physical. I checked the following potential sources of loss in (3) and the concentration estimate.

1. The facing translation occurs on one kernel. In the resulting positive shifted integral the tuple sum is \(X^k\), where \(X=|\Omega|^{-1}\sum_zG_z(A_1)G_z(A_2)\) in reflected window coordinates. At zero shift the law has mass one, so (2) and Jensen give the lower bound at **all** gaps directly. At zero delay the facing identity is a positive gluing measure. Equivalently use the gauge-invariant space, with positive blank margins on the windows. Kernel domination gives \(A(P-2)\le1\) by the reversed square.
2. In R (9) Cauchy–Schwarz spends \(2(2+t)+1\) units of time and removes the source phase. The trace has four lists with \(2k\) independent base centers before averaging. In a maximal displacement axis an isolated mark at distance \(R\) costs \(O((1+R)^{-d})\) by R (8) and Cauchy estimates on the two adjacent gaps. The one-sided padding in (8) follows from interpolation at \(2/q\) with the **same** full trace at the Hilbert–Schmidt boundary. Clusters of coincident marks are bounded insertions. Below the displacement scale every short nearest-neighbor arrow goes to a different base index with one of two offsets. Deleting one arrow per cycle leaves at most \(k\) roots. The short-distance fraction is at most \(C_k((1+R)/P)^k\), also for fractional offsets since only child grid counts enter. Dyadic summation and the square root give (3).
3. Under independent window marginals \(\mu\otimes\mu\), R (12) gives \(\Pr(|X|\ge x)\le C e^{-c'P x^{2/3}}\). In the \(2n\)-th moment keep two differences at isolated rows. The complex displacement radii can be a small constant times each nearest row distance simultaneously, since both neighbors spend only that fraction of their common gap. Squaring the three alternative axial estimates and taking their geometric mean yields exponent \(4/3\) per coordinate distance. Summing the nearest-neighbor forests with \(b\le n\) roots costs at most \(\sum_b {2n\choose b}(2n)^{2n-b}J^b C^{2n}\le(C'nJ)^n\) per axis for \(n\le J\). Division by \(J^{6n}\) after all three axes gives the stated tail by Markov.
4. The projected kernel \(\Pi_{v,M} Q_t\) is a character average over \((M^{-1}\mathbb Z/P\mathbb Z)^3\) with absolute coefficient sum one. Consequently the complex measure of R §6 has variation at most one and either marginal charges an event \(B\) at most \(\sqrt{\mu(B)}\) by splitting off \(Q_{P/2}\) and using the ordinary reflected square. Its kernel Hilbert–Schmidt norm squared for the facing factor is exactly \(z_{v,M}(2t)\). For event probability \(p\) under independent marginals, cut the exterior at \(H=P^{-1}\log(1/p)\), with \(e=P-2-t\ge3P/4\). The high part costs at most \(\sqrt{z_{v,M}(2t)/Z}\,e^{-(e-P/2)H}\). For the low part, with window path measure \(W(dx,dy,dA)\), use \(a(x)^2=Q_P(x,x)/Z\), \(g=Q_1a\), \(d\sigma=a(x)g(y)dW\). The low density relative to \(\sigma^{\otimes2}\) has norm at most \(e^{(P-e)H}\sqrt{z_{v,M}(2t)}\) in \(L^2\), since integrating \(a(x)dW/g(y)\) leaves Haar measure in \(y\). On both windows restrict \(d\sigma/d\mu\le p^{-1/8}\), charging the complement by the **unsplit** marginal estimate. This gives variation at most \(2p^{1/16}+2p^{1/8}\sqrt{z_{v,M}(2t)}\). No positivity is needed for the spectral truncations.

Integrating the last estimate on the level sets of \(|X|\), splitting at \(Px^{2/3}\) a sufficiently large multiple of \(1+\log(1+z_{v,M}(2t))\), yields

\[
 A(t)\le C_k\left[\frac{1+\log(1+z_{v,M}(2t))}{P}\right]^{3k/2},
 \qquad 0<t\le P/8.                                                \tag{4}
\]

All constants are independent of \(M\). This step concerns absolute terminal momentum. Translating the entire second window instead would project the difference of two momenta.

## 4. The finer projection

Fix \(m<a_0<a\), set \(b=a/(a-a_0)\), and choose fixed even \(k\ge8\) and fixed integer \(d>3k\) with

\[
 k/2-3>3\gamma b,\qquad d/2-3>3\gamma b.
\]

Fourier inversion gives
\[
 P^3 A(t)=M^{-3}\sum_{h\in(M^{-1}\mathbb Z/P\mathbb Z)^3}
      e^{-2\pi i v\cdot h/P} C(h,t).
\]
Thus \(P^3 A(0)\le C_k\) by (3). For \(R=\rho/24\) the cosine is at least \(1/2\) on \(|h|_\infty\le R\). Retain the origin, use nonnegativity on the rest of this ball and bound the outside by (3). Counting in shells with the volume element \(M^{-3}\) gives
\[
 P^3 A(t)\ge c^k M^{-3} e^{-ka_0t}
              - C_k(R^{3-d/2}+P^{3-k/2}).                           \tag{5}
\]
The loss \(M^{-3}\) at the origin cannot simply be dropped.

Choose a large fixed \(B_0>0\) and use the finite-regulator delay
\[
 t_0=\left\lceil\frac{3\log M+B_0}{k(a-a_0)}\right\rceil.
\]
It is \(O(1+\log P)\). In (5) the first term is at least a fixed positive constant times \(M^{-3b}\). Both error terms are \(o(M^{-3b})\) by the strict exponent inequalities. The part of \(P^3 A(t_0)\) from \(\omega\ge ka\) is at most \(C_k e^{-kat_0}\), at most one quarter of the first term for large enough \(B_0\). The part with \(\omega<-P^{-1/2}\) is bounded by \(P^3 e^{-(P-2-t_0)/\sqrt P}\) using \(A(P-2)\le1\). On the remaining interval the delay multiplier is at most \(e^{t_0/\sqrt P}\le2\). Hence
\[
 \nu([-P^{-1/2},ka])\ge c' P^{-3} M^{-3b},\qquad
 A(t)\ge c'P^{-3}M^{-3b}e^{-kat}                                   \tag{6}
\]
for every admissible nonnegative delay. Only (2) is extracted from the continuum. No growing delay passes through the continuum limit.

Combining (4) and (6) at \(t=s/2\) proves
\[
 1+\log(1+z_{v,M}(s))\ge c'' P^{1-2/k}M^{-2b/k}e^{-as/3}.             \tag{7}
\]
If \(m<3\delta/\alpha\), fix \(m<a_0<a<3\delta/\alpha\), then enlarge the fixed even \(k\) until \((2+2\gamma b)/k<\delta-\alpha a/3\), choosing \(d\) afterwards. Since \(M\le CP^\gamma\), (7) contradicts the cofinal upper bound in (1).

This leaves a specific missing inequality on the actual Wilson family. Neither the construction's stress signal nor positive transfer alone bounds the finer absolute-sector trace from above. The relative fine momentum test and sparse-wall claims of R §§8–9 are separate and were not used here.
