# Bounding the Wilson covariance on rare measurement records

30 December 2026 (New York) · Proof for review · [Original test](WILSON_NOISY_BANDS.md) · [Earlier first loops](WILSON_FIRST_BINARY_LOOPS.md) · [Late probes](WILSON_DENSE_PROBE_TAILS.md) · [Lean](UnifiedTheory/Audit/WilsonProbeTails.lean) · [Finite tests](scripts/check_wilson_probe_tails.py) · [Record](data/wilson_probe_tails.json)

## 1. Results for the beginning of the sum

Let $\mu$ be the ordinary isotropic $SU(2)$ Wilson measure on the four-dimensional periodic cube of integer side $r\ge6$, with weight $\exp(b\sum_f W_f)$, $W_f=\operatorname{Re}U_f$ the half-trace. Write $V=r^4$, $d=16V$. Put the four real coordinates of each positive link into $Y$. Use the same $Y$ for all trials. A trial independently draws a uniform coordinate $a$ and records it with a sign having conditional mean $Y_a/2$. Let $L_j$ be the first $j$ trials and $\Sigma_j=\operatorname{Cov}(Y,Y\mid L_j)$.

For $0<\theta\le1$ write $U_\theta$ for the mean on the largest probability mass $\theta$, splitting ties, and $\ell=\log(1/\theta)$. Put
$$
       C_\theta[i,n)=\frac1d\sum_{j=i}^{n-1}
                            U_\theta(\|\Sigma_j\|_{\rm op}).
$$
All results hold also for the smaller [orbit covariance](WILSON_NOISY_BANDS.md#2-an-exact-variance-calculation-for-one-trial). The direction realizing the norm may vary with every record.

**Direct Wilson bound.** For $b\ge0$, $Z\ge1$, $J=\lfloor r^3 Z\rfloor$,
$$
 \boxed{\displaystyle
 C_\theta[0,J)\le C\left[
   \frac{Z}{r}(1+Z^4+\ell)
        +Z^4\left(\frac1{(1+b)^2}+\frac{\ell}{r^4}\right)\right].}   \tag{1}
$$
Here $C$ is numerical. In particular, for $b\asymp\log r$ and $\theta=r^{-a}$ with fixed $a>0$, the cost is $o(1)$ for $1\le Z=o(\sqrt b)$, and $o(\log r)$ for $1\le Z=o(b^{3/4})$. This part uses the [simultaneous face Laplace inequality](WILSON_FACE_LAPLACE_ORDER.md#1-bound) and no chart or reconstruction assumptions.

**A longer interval with the project's analytic inputs.** Write $B=\sqrt b$, $t_B=B^{1/100000}$ and $S=\exp(t_B)$. Suppose $b\to\infty$ and $r\ge\exp(t_B^3)$. Under the finite chart and local interpolation estimates in §5, for any fixed $a>0$,
$$
 \boxed{\displaystyle
    Z=S^3 b^{2/5},\qquad J=\lfloor r^3 Z\rfloor,\qquad
        C_{r^{-a}}[0,J)=O_a(b^{-19/100}).}                          \tag{2}
$$
These earlier analytic estimates are research arguments for review. The proof below uses them in ordinary conditional Wilson integrals only. In particular it does not assume that arbitrary rare records have the Wilson law, reflection positivity, or uniformly good boundary links.

Compared with the [first prediction estimate](WILSON_FIRST_BINARY_LOOPS.md#1-a-weak-coupling-result-before-most-links-have-been-seen), (2) reaches beyond every fixed multiple $r^3 b^c$ for fixed $c$. It estimates the actual sum of upper averages. Its endpoint still has $J/d\to0$. The [remaining interval](#6-the-remaining-interval) is essential.

## 2. A finite estimate using local predictions

For each face $f$ choose an open cube of $D$ vertices per side about it, by translation for each orientation, containing the face, $2\le D\le r/20$. Define $g_f(Y)$ to be the ordinary Wilson prediction of $W_f$ when all links **except** the internal links of that cube are given. It is a function of the exterior collar by the plaquette action. We also allow $D=1$, meaning that no integration is performed and $g_f=W_f$. For a constant $c\in[-1,1]$ define
$$
  A_D(\ell,c)=
       \sup_{\nu:\,D_{\rm KL}(\nu\Vert\mu)\le\ell}
           \frac1{6V}\sum_f\mathbb E_\nu(g_f-c)^2 .
$$
The kernels defining $g_f$ always use $\mu$, including in this supremum. With $z=j/r^3$ we have
$$
 \boxed{\displaystyle
    U_\theta(\|\Sigma_j\|_{\rm op})
       \le C\left[D^4(1+z^4+\ell)+r z^3 A_D(\ell,c)\right].}         \tag{3}
$$
In particular
$$
       C_\theta[0,J)\le C\left[
          \frac{ZD^4}r(1+Z^4+\ell)+Z^4 A_D(\ell,c)\right].          \tag{4}
$$
Use $j\le r^3 Z$ in (3) and $J/d\le Z/(16r)$ for (4). We first prove two ingredients for (3).

### Random link multisets with a charge on selected records

The law of any record can be weighted by $0\le w(L_j)\le 1/\theta$ with $\mathbb E w=1$. The supremum of such weighted means is $U_\theta$ by sorting the values. The weighted joint law $\mathbb Q$ of field, design and answers has entropy at most $\ell$ relative to the original joint law, since $\log w\le\ell$ wherever $w>0$. Its field marginal $\nu$ has the same upper bound by Jensen.

Consider a family of multisets $H$ of $k$ positive links each, with disjoint supports. Write $I_H$ for the event indicator that the visits in the design cover the multiset including multiplicities. Given $Y$, any $m$ prescribed such events have joint probability at most $p^{km}$, $p=j/(4V)$. Assign distinct trials to the $km$ required occurrences, using at most $j^{km}$ assignments. The selected links are uniform with replacement. Repeated requirements at one link cause no problem.

For any weights $0\le a_H(Y)\le1$, expand the product of $1+(e^{a_H}-1)I_H$ and use $e^x-1\le2x$ on $[0,1]$. This gives
$$
       \mathbb E\left[
         \exp\left(\sum_H a_H I_H-2p^k\sum_H a_H\right)
                                              \,\middle|\,Y\right]\le1.
$$
Apply the entropy inequality $\mathbb E_{\mathbb Q} X\le\ell+\log\mathbb E e^X$, immediate by Jensen with the likelihood ratio. Thus
$$
      \mathbb E_{\mathbb Q}\sum_H a_H I_H
              \le \ell+2p^k\mathbb E_\nu\sum_H a_H .               \tag{5}
$$
We use only families that split into a bounded number of disjoint-support classes. For $k=3$ take each of the four choices of three sides of a square. For $k=4$ take all connected multisets of total size four, with links adjacent by a shared endpoint. Each link belongs to only a bounded number of patterns in either family, by the degree-eight vertex graph and fixed sizes. Coloring the intersections greedily suffices. Let $H_4$ be the number of covered patterns in the latter family. Then
$$
                   \mathbb E_{\mathbb Q}H_4\le C(\ell+z^4)          \tag{6}
$$
by (5) since $Vp^4=z^4/256$. No union bound over possible records is taken.

## 3. From the query graph to the operator

Fix the record $L_j$. Consider the connected components of the queried graph on vertices, including isolated vertices. Count trials with multiplicity in each component. Call a component large if it has at least four trials. Every link in such a component occurs in a covered connected multiset of size four. Indeed start at one occurrence and extend through adjacent occurrences until there are four. Consequently at most $4H_4$ distinct links and $8H_4$ vertices are in large components.

Let $O=[Y]$ be the orbit under vertex gauge transformations. Given $O$, independent Haar rotations at all vertices generate the field. The likelihood from the signs factors by component, so the vertex rotations in distinct components remain independent given $O,L_j$. Write $\bar Y=\mathbb E[Y\mid O,L_j]$. The raw covariance splits as
$$
 \Sigma_j=\mathbb E[\operatorname{Cov}(Y,Y\mid O,L_j)\mid L_j]
                          +\operatorname{Cov}(\bar Y,\bar Y\mid L_j).
$$
In the first term two link blocks have zero covariance unless their two lists of endpoint components intersect. Each component has at most $4+8H_4$ vertices and each vertex has eight incident links. The block norms are at most one by Cauchy–Schwarz on unit quaternions. Thus the first term has operator norm at most $C(1+H_4)$ by row and column sums of block norms. This bound includes unqueried links with endpoints in different components.

For the second term perform the following reductions.

* A link joining distinct components has zero $\bar Y_e$ by multiplying the rotations of one component by the central minus sign. A queried link in a tree has a record-dependent mean independent of the orbit, since the tree links have independent Haar values before the sign tilt at fixed orbit.
* Links internal to the large components number at most $64H_4$, so their combined contribution as a separate vector has covariance trace at most $64H_4$. The other components have at most three trials and are trees. The only potentially varying remaining mean is on an unqueried link closing a three-edge path. A shorter path cannot close in this lattice, and a four-cycle is a square for $r\ge6$. Such a component has exactly three links, each probed once. There is at most one closing link in it.
* For this link the vector mean has the exact form $\bar Y_e=u_e W_f/512$ with $u_e$ a signed real coordinate unit vector specified by the indices, orientations and answers. Indeed an additional sign on $e$ has mean $\pm W_f/1024$ for the one matching coordinate, with sign fixed by the orientation and parity, and zero for the other three. This is the [square formula (4)](WILSON_FIRST_BINARY_LOOPS.md#2-integrating-out-the-vertex-frames) divided by the probability $2^{-3}$ of the three recorded answers and summed against the last sign. Each sign has half the link coordinate as conditional mean. Other components use independent frames given the orbit.
* Discard also the closing faces whose prediction cube or one-face collar meets a queried link in a large component. There are at most $C D^4 H_4$ such faces by counting offsets. Their vector has covariance trace at most this count. For $D=1$ this extra exclusion may be omitted.

Write $\mathcal F$ for the retained closing faces. To compute the conditional law of their traces, integrate out all vertex rotations in the sign likelihood. The resulting orbital tilt is a product of functions of the links of large components only, times a constant, because every other component is a tree. Each factor can be computed on the original links by integrating rotations of its own vertices. Thus for invariant quantities we may integrate against the ordinary Wilson law multiplied by this tilt and normalized. Denote that law by $\widetilde\mu_L$. Under it, the conditional law in each retained cube given its exterior is unchanged, despite the signs recorded on the three links. Also $g_f$ is invariant by equivariance of its Wilson integral.

Decompose $W_f=(W_f-g_f)+g_f$. For any two retained faces with disjoint, separated cubes and collars, the residuals have zero covariance under $\widetilde\mu_L$. Indeed one is exterior measurable for the other and the latter has zero conditional mean. The covariance matrix of residuals has row sums of absolute values at most $C D^4$ since only that many nearby centers can remain and each entry is bounded. For $D=1$ the residual is zero. The predictor vector has covariance norm at most its trace, bounded by $\sum_{f\in\mathcal F}\mathbb E_{\widetilde\mu_L}(g_f-c)^2$. For the variance of any linear combination, use $\operatorname{Var}(X+Z)\le2\operatorname{Var}X+2\operatorname{Var}Z$ here and when adjoining the discarded blocks. Distinct retained means sit in distinct link blocks, so inserting $u_e/512$ cannot increase the operator norm. We have proved
$$
      \|\Sigma_j\|_{\rm op}\le
           C D^4(1+H_4)+C\sum_{f\in\mathcal F}
                         \mathbb E[(g_f-c)^2\mid L_j].              \tag{7}
$$
The last conditional expectation is for the actual experiment, by invariance. The estimate holds separately for each record.

Multiply (7) by $w$ and average. In the last term enlarge the sum to all covered three-side patterns. Use (5) with $a_H=(g_f-c)^2/4$, then (6) and $Vp^3=r z^3/64$. The conditional expectation in (7) can be removed before this step because $w$ and the membership indicators are record measurable. This proves (3). In particular random locations of closing faces cannot be treated as independent of the field **after** selecting rare outcomes. Equation (5) accounts for that dependence.

## 4. An estimate without chart assumptions

Use $D=1,c=1$. For $b\ge1$ put $X_f=b(1-W_f)$. For any list of $m$ distinct faces the [Laplace estimate](WILSON_FACE_LAPLACE_ORDER.md#1-bound) at $u=1/4$ gives
$$
       \Pr(X_f>x_f\text{ for all listed } f)
             \le 2^{3m/4}\exp(-\textstyle\sum_f x_f/4)
                     \qquad (x_f\ge0).
$$
Integrate against $\prod_f 2x_f\,dx_f$ to get $\mathbb E\prod X_f^2\le(32\cdot2^{3/4})^m$. Since $0\le (1-W_f)^2/4\le1$, expand the product of $1+(\exp((1-W_f)^2/4)-1)$ and bound the second term by $(1-W_f)^2/2$. Hence
$$
       \log\mathbb E_\mu\exp\left(\tfrac14\sum_f(1-W_f)^2\right)
                                                        \le CV/b^2.
$$
The same entropy inequality as in (5) gives $A_1(\ell,1)\le C(b^{-2}+\ell/V)$. For $0\le b<1$ use the deterministic bound four. Equation (4) proves (1).

## 5. Changing the field law in the longer interval

Use the parameters of (2), $N=\lceil t_B^4\rceil$, $D=\lfloor S^{3/2}\rfloor$, and $R=2^T$ the largest dyadic with $C_0(N+1)^2R\le D$. Take $C_0$ sufficiently large for all interior margins, with each face centered in its cube up to rounding. We use these project inputs.

1. The [finite chart probability (1)](WILSON_FINITE_WILSON_CHARTS.md#1-result) for every law $\nu$ on the ordinary cube.
2. The local [single-face interpolation](WILSON_JOINT_FUTURE_EQUATION.md#1-the-identity) with the [growing-order bounds (2)](WILSON_UNIFORM_JOINT_ITERATION.md#1-setup) on the internal Wilson integral and its cutoff derivative, as used in the [terminal mark calculation](WILSON_STRETCHED_PRICE_PREDICTION.md#2-proof). We need the local estimates with fixed exterior pins and the actual conditional cutoff probability. In the earlier-time proof the bounds on auxiliary moments are conditional on a fixed log field, all variations have interior support and only the final cutoff support is integrated against the Wilson probability. This is the use at moment one with the exterior fixed. No uniform smallness of that probability is required.

Here are details of the consequence needed from the second input. Put $X_f=b(1-W_f)$, and write $K_f$ for integration in the internal links at a given exterior. Use a smooth cutoff $\chi$ equal to one whenever the chart bound of input 1 holds, supported where both scaled norms are at most $B^{1/10}$. Put $q_f=K_f\mathbf1_{\chi<1}$. There is a number $m_T$ independent of the exterior and the center such that
$$
       |K_f X_f-m_T|
         \le C B^{1/5}R^{-4}+C(1+T)e^{-t_B^3}
                               +C(1+T)B^2 D^6 q_f .                \tag{8}
$$
To verify this, integrate the derivative of the cutoff mark through time $T$. Input 2 bounds the error by $T(e^{-t_B^3}+2BD^6 q_f)$, including the direct cutoff derivative. At time zero the Taylor remainder on the cutoff is at most $C^{N+1} B^{-N-1+(N+3)/10}\le e^{-t_B^3}$ eventually. Dropping the cutoff on $X_f$ costs at most $2b q_f$.

At time $T$ the nonconstant part beyond the quadratic mark has conditional expectation bounded by $B^{-1/2}R^{-4}$. In the remaining $\tfrac12|(dY_T)_f|^2$, here $d$ denotes the lattice curl and $Y_T=M_T a+\eta_T$ denotes the auxiliary field of the interpolation. Integrating the centered independent Gaussian leaves a deterministic number plus $\tfrac12|(dM_T a)_f|^2$. Since $a=d^*\Theta$ with $\|\Theta\|_\infty\le B^{1/10}$ on the cutoff, the absolute second-difference sum of the [filter](WILSON_SMOOTH_LINK_SHELLS.md#2-bounds) bounds this last square by $C B^{1/5}R^{-4}$. Take $m_T$ to be the constant of the terminal polynomial plus the Gaussian number. All stencils fit and we take identical placements up to coordinate permutations. This constant is bounded by the [coefficient estimates (2)](WILSON_QUANTITATIVE_JOINT_FLOW.md#1-quantitative-claim) and the order-zero covariance formula. Indeed at order $1\le n\le N$ the coefficient with its prefactor is at most $2 B^{-n}(C(3+n+T))^{300(n+1)}$, summable since $C(3+N+T)\le B^{5/100000}$ eventually. Dropping the cutoff on the constant costs $O(q_f)$. This proves (8) without applying an infinite-volume prediction theorem to a finite torus.

For $\nu$ with entropy at most $a\log r$ use the [averaged specification comparison (1)](WILSON_AVERAGED_WILSON_SPECIFICATION.md#proof) on the event of chart failure. Under $K_f$ this includes the event $\chi<1$. For each orientation the cubes are translates. Input 1 therefore gives
$$
 \frac1{6V}\sum_f\mathbb E_\nu q_f
 \le 2e^{-t_B^3/4}
       +C D^4 S^{50000}\left(\frac{a\log r}{V}+\frac1r\right)
 \le e^{-t_B^3/5}
$$
eventually. This uses $\log r\ge t_B^3$, not an upper bound on $r$. It is an estimate of a spatial mean after changing the law. A pointwise estimate for an adversarially selected face would require a different argument.

Take $c$ to be $1-m_T/b$ clipped to $[-1,1]$. Use $g_f=1-K_f X_f/b$ and $q_f^2\le q_f$ in (8). The factors polynomial in $B,T,D$ multiplying the exceptional terms have logarithm $O(t_B+\log B)$. Thus
$$
 \begin{aligned}
     A_D(\ell,c)
       &\le C b^{-9/5}R^{-8}+e^{-t_B^3/10}\\
       &\le C b^{-9/5+64/200000} S^{-12}+e^{-t_B^3/10}.
 \end{aligned}
$$
In the second line use $R^{-8}\le C (N+1)^{16}D^{-8}$. Multiply by $Z^4=S^{12}b^{8/5}$ in (4). The remaining exponent of $b$ is $-1/5+64/200000<-19/100$. The first term in (4) is smaller than every inverse power of $b$ because $\log r\ge t_B^3$. This proves (2).

## 6. The remaining interval

There is an improvement in the coefficient of the test, valid for **every** prior in this binary experiment. Keep the notation of the [variance calculation](WILSON_NOISY_BANDS.md#2-an-exact-variance-calculation-for-one-trial), with $m_i=\mathbb E[Y_i\mid L_j]$, $D_j=\operatorname{diag}(4-m_i^2)$ and $L=\|\Sigma_j\|_{\rm op}$ at the current record. For a unit direction $x$ put $y=x^t\Sigma_j x$ and $v=\sum_i x_i^2(1-m_i^2)$. Since $\operatorname{Var}(Y_i\mid L_j)\le1-m_i^2$, Cauchy–Schwarz twice gives
$$
           y\le \left(\sum_i |x_i|\sqrt{1-m_i^2}\right)^2\le d v.
$$
The same bounds apply to the orbit covariance by total covariance. Consequently
$$
       \frac{\lambda_j}{d}
        =\sup_{\|x\|=1}\frac{y}{d(3+v)}
        \le\frac{L}{3d+L},\qquad
       \lambda_j=\|D_j^{-1/2}\Sigma_j D_j^{-1/2}\|_{\rm op}.          \tag{9}
$$
The right side is increasing and concave in $L$. With $v_j=\mathbb E\operatorname{Var}(f\mid L_j)$ for $|f|\le1$, take $v_j\ge\theta$. Use the conditional variance divided by $v_j$ as the probability weight. By (9), Jensen and the exact one-bit update,
$$
       v_{j+1}\ge\frac{v_j}{1+U_\theta(L)/(3d)} .
$$
When using the orbit covariance require $f$ to be invariant. If $v_j$ drops below $\theta$, use the same first crossing argument as in the [earlier proof](WILSON_NOISY_BANDS.md#3-allowing-exceptional-transcripts). For $i<n$ this gives
$$
 \boxed{\displaystyle
           e^{-C_\theta[i,n)/3}\,v_i\le\max(v_n,\theta) .}          \tag{10}
$$
Only the inequality $\log(1+x)\le x$ is needed after (9). In particular at the endpoint of (2) the variance explained for any such bounded reading is at most $O_a(b^{-19/100})\operatorname{Var} f+r^{-a}$, by (10) from zero. This is uniform over functions fixed before observing the data.

**Bare case.** Use the [physical hypotheses of the original bare test](WILSON_NOISY_BANDS.md#5-two-routes-back-to-the-physical-test), including the common tuning and the prescribed selection. For fixed sufficiently large $P$ put $u=140\log P$, $\theta=r^{-2}$ and take its same number $k$ of cuts. Use $M_*=\lceil 2^{16}b d\rceil$ and the [new terminal estimate](WILSON_DENSE_PROBE_TAILS.md#5-use-in-the-variance-argument). Choose $J$ from (2) with those analytic hypotheses or, for example, $J=\lfloor r^3 b^{1/3}\rfloor$ under just $b\asymp\log r$ by (1). Either choice costs $o(1)$ in its regime. Then a sufficient bound becomes
$$
 \boxed{\displaystyle
   \limsup_{\rm mesh}
   \left(C_{r^{-2}}[J,M_*)-6\log\frac r{\log r}\right)
                  <-3\log(256\cdot 1024^2u^2).}                     \tag{11}
$$
In fact use (10) starting at zero so $v_0=\operatorname{Var}f$. The rate $\gamma=e^{-C_\theta[0,M_*)/3}$ then exceeds $256u^2/k^2$ for fine meshes by $k\ge r/(1024\log r)$. The variance allowance and terminal error divided by $\gamma$ tend to zero. The [covariance comparison (6)](WILSON_NOISY_BANDS.md#4-from-many-noisy-measurements-to-the-unobserved-band-law) now gives the two quarter tests with the same stated implications. The old factor $7/8$ is unnecessary in (11).

**Sampled case.** The early bound (4) with $D=1,c=0$, $A_1\le1$ uses only gauge invariance and unit links. Hence $C_\theta[0,J)=o(\log r)$ for $Z=(\log r)^{1/8}$, $J=\lfloor r^3Z\rfloor$, $\theta=r^{-132}$. With the [specified fixed-level assumptions and terminal time $M$](WILSON_NOISY_BANDS.md#5-two-routes-back-to-the-physical-test), the sufficient condition on the actual sampled field becomes
$$
                C_{r^{-132}}[J,M)\le (6-\zeta)\log r               \tag{12}
$$
at a sufficiently large admissible size with fixed $\zeta>0$ and the requisite fine-mesh control. Indeed (10) gives $\gamma\ge r^{-2+\zeta/6}$ eventually, absorbing the early cost into half the slack. This dominates the required $256u^2/k^2$ and makes the variance allowance sufficiently small. With the other physical hypotheses the implication is the same selected mass lower bound $1/(60P)$. In a gapless selected theory satisfying them the corresponding lower limit for the ratio of the sampled sum to $\log r$ therefore rises from $11/2$ to at least six. The bare stopping time and the chart comparison in §5 are not used on the sampled action.

**Open step.** The [balanced patch lower bound](WILSON_BALANCED_PATCH.md) rules out the **raw** (11) at $b\asymp\log r$ and the raw (12) under (1) of that proof for sufficiently large level coefficient and terminal density. With a fixed one-link density bound, the [local trace construction](WILSON_ORBIT_PATCH.md) also rules out the orbit version of (12) in that regime. The [local staple proof](WILSON_STAPLE_SIGN.md) rules out the orbit version of (11) at $b\asymp\log r$ for every fixed positive tail exponent. The [typical-history argument](WILSON_TYPICAL_ORBIT.md) rules out the corresponding orbit path test. The [two-band alternative](WILSON_REMOTE_PROBES.md) and the [distant estimate on shorter probe histories](WILSON_PAIRED_PROBE_DECAY.md#the-remaining-interval-with-a-fixed-amount-of-slack) remain open. In particular, even in (2) the included fraction of trials before $M_*$ is only of order $S^3/(r b^{3/5})$. No interpolation between (7) and a dense conditional estimate has been justified. The original unobserved four-dimensional continuum mass gap does not follow from the endpoint bounds.
