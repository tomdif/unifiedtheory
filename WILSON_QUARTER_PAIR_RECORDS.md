# Finite records for the quarter-period comparison

30 December 2026 (New York) · Proof for review · [Two-slice theorem](WILSON_QUARTER_PAIR.md) · [History inputs](WILSON_CUT_PARTITIONS.md) · [Numerical record](data/wilson_quarter_pair.json)

## 1. Two sufficient tests with a rough trace bound

Use the [notation for the two slices](WILSON_QUARTER_PAIR.md#2-an-inequality-for-a-positive-transfer) with $l=s/4$. Thus $x_i=q_i^{s/4}$, $Z=\sum_i x_i^4$, and the desired excess is $U=\sum_{i>0}x_i^2$. Assume a known $B\ge1$ with
$$
                    \sum_i x_i=\operatorname{Tr} Q^{s/4}\le B .
$$
The exact second moment test in the main note needs no $B$. The two statistics below use it to control errors in ordinary probabilities. Total variation means the supremum over events.

Let $V$ be the joint law of two records, with product of marginals $V_0$. Independent channels applied to the two records give a law $\widetilde W$ within total variation $\delta$ of the true pair $W$. For $A\ge1$ use
$$
 \mathcal D_A(V)=\sup_{|g|\le A}
       \left(2\mathbb E_V g-\mathbb E_{V_0}g^2-1\right).
$$
Any one row below gives $U<.09590$ and hence the [same Wilson implications](WILSON_QUARTER_PAIR.md#5-return-to-the-wilson-problem) for the indicated cubes.

| Statistic on the records | Error allowed in regeneration | Additional condition |
|---|---|---|
| $\mathcal D_A(V)\le .0915$, $A=(10^7 B)^4$ | $\delta\le 1/(4\cdot10^6 A)$ | The regenerated marginals equal $\pi$ |
| $\mathcal D_A(V)\le .0500$, $A=(100 B)^4$ | $\delta\le 1/(1000 A)$ | The regenerated marginals equal $\pi$ |
| $\mathrm{TV}(V,V_1\otimes V_2)+\delta\le .00044/B^2$ | Included in the inequality | Any product law $V_1\otimes V_2$ on the records |

For finite records write $v_{ij}$ for a cell probability, $w_{ij}$ for the product probability and skip zero product cells. The first two rows are finite computations. Set $g_{ij}=\min(A,v_{ij}/w_{ij})$ and sum $2v_{ij}g_{ij}-w_{ij}g_{ij}^2$, then subtract 1. This is the supremum by completing the square. In particular the ordinary $\chi^2$ of the records is an upper bound. The last row permits less accurate regeneration at large $B$ and requires a stronger independence estimate. All three tests remain open for physical-scale records on the weak-coupling family.

## 2. Proof of the bounded statistic test

Write $A=(\rho B)^4$ with $\rho=10^7$ or $100$ in the respective rows. The statistic cannot increase under independent channels. Pull back an output test by conditional expectation and use Jensen for its square under the product law. Since the regenerated and true marginals agree, the true pair satisfies
$$
 \mathcal D_A(W)\le\mathcal D_A(V)+4A\delta\le t_*,
 \qquad t_*=.091501\ \text{or}\ .054\ \text{respectively}.
$$
The factor 4 accounts for the prefactor 2 and the oscillation of the test. It multiplies only the joint error.

Put $r=Z^{1/4}/(\rho B)$ and $I=\{i:x_i\ge r\}$. This set is finite and contains 0 because $Z\le B$. Write $K_{j,I}=\sum_{i\in I}q_i^j f_i\otimes f_i$. On the diagonal the identity $\sum_i x_i^4 f_i^2=Z$ gives $K_{s/4,I}\le Z/r^3$ and $K_{3s/4,I}\le Z/r$. Thus the finite kernel $C_I=K_{s/4,I} K_{3s/4,I}/Z$ (pointwise product) has diagonal at most $Z/r^4=A$. It is positive semidefinite, hence $|C_I|\le A$ everywhere up to null sets. By [the Gram comparison](WILSON_QUARTER_PAIR.md#2-an-inequality-for-a-positive-transfer),
$$
 \|C_I\|_2^2-1\le 2\langle C,C_I\rangle-\|C_I\|_2^2-1
          \le\mathcal D_A(W)\le t_* .                           \tag{1}
$$
This uses a test depending on the unknown transfer to prove the implication. Computing the score on the records needs no spectral data.

The two omissions in the [weighted row argument](WILSON_QUARTER_PAIR.md#3-count-the-coincident-products-before-applying-cauchy) have simple bounds. Set $p_{\rm out}=Z^{-1}\sum_{j\notin I}x_j^4 f_j^2$. Then
$$
 U-u\le r B,\qquad
 e=\int\Big(\sum_{i\in I}x_i^2 f_i^2\Big)p_{\rm out}\,d\pi
        \le r^{-2}\sum_{j\notin I}x_j^4\le r B.                     \tag{2}
$$
We must first bound $Z$ to use this error. Since $rB=Z^{1/4}/\rho$, $Z\le1+u+rB$ and $Z\ge1$, we have $rB\le(1+u)/99$. Use (8) of the main note with $\lambda=1,d=0,c=1/(1+u/2)$, before imposing the upper restriction on $t+2e$. We get
$$
 (1-.091501)u/2\le .091501+2(1+u)/99.
$$
This forces $u<1/3$, hence $Z\le(1+u)100/99<(11/10)^4$. Thus $e,U-u<1.1/\rho$. In the first row use the looser error $10^{-6}$, in the second $.011$. Apply (7) of the main note with $d=1/2$ and $a=t_*+2e$ to obtain, respectively,
$$
             U\le\frac{.091503}{1-.091503/2}+10^{-6}<.09590,\qquad
 U\le\frac{.076}{1-.076/2}+.011<.09590 .
$$

## 3. A total variation test with the optimal power of the earlier trace

There is a short proof for the total variation row. For **any** lag $1\le l<s$ the affinity of $W$ with any product probability is at most $1/\sqrt Z$. Indeed, let $a,b$ be the square roots of the densities of the absolutely continuous parts of its factors relative to the reference measure. The singular parts do not contribute. By Cauchy and the transfer norm,
$$
 \int \sqrt{\frac{Q^l(X,Y)Q^{s-l}(X,Y)}{Z}}\,a(X)b(Y)\,d\mu(X)d\mu(Y)
 \le\sqrt{\frac{\langle a,Q^l b\rangle\langle a,Q^{s-l} b\rangle}{Z}}
 \le Z^{-1/2}.
$$
This extends the basic [opposite-cut affinity estimate](WILSON_ANTIPODAL_INFORMATION.md#1-two-sided-estimates) to unequal arcs. The integral of the minimum of two densities is at most their affinity. Independent channels take a product to a product and contract total variation. Consequently, for $\eta=\mathrm{TV}(V,V_1\otimes V_2)+\delta<1$,
$$
 Z-1\le (1-\eta)^{-2}-1 .
$$
At the quarter period Hölder on the excited modes now gives
$$
 U^3\le\left(\sum_{i>0} x_i\right)^2\sum_{i>0} x_i^4
       \le (B-1)^2[(1-\eta)^{-2}-1].
$$
When $\eta\le .00044/B^2$ the last bound is at most $.00088/(1-.00044)^2<.09590^3$. The power $B^{-2}$ cannot generally be replaced by $B^{-p}$ with $p<2$, even when the marginals are known, as shown next.

## 4. What rare events can hide

These are transfer examples. They make no assertion about realizability by a local Wilson action.

**Uniform example.** Fix $c>0$. On $n=N+1$ states take $Q^{s/4}=P+a(I-P)$ with $P$ the uniform projection and $a=\sqrt{c/N}<1$. The positive integer root at a tick has the same form with parameter $a^{4/s}$. We have $U=c$, $Z=1+c^2/N$ and $\pi$ uniform. The likelihood on the diagonal is
$$
 C_d=\frac{(1+Na)(1+Na^3)}{Z},
$$
and off the diagonal it is $(1-a)(1-a^3)/Z$. Hence $\mathrm{TV}(W,\pi\otimes\pi)=(C_d-1)/n\to0$, while $\chi^2=(C_d-1)^2/N\to c$. All fixed likelihood moments of orders strictly between one and two tend to 1. Taking $N$ large and then $c$ small proves sharpness of the linear coefficient in (2) of the main note.

**Rare labels.** Instead take $Q^{s/4}=\operatorname{diag}(1,a,\ldots,a)$ with $N$ copies of $a$. The same $U,Z$ hold and $B=1+\sqrt{cN}$. Both observations now give the very same label, of probabilities $1/Z,a^4/Z,\ldots,a^4/Z$. Consequently
$$
 \mathrm{TV}(W,\pi\otimes\pi)=1-\sum_j\pi_j^2\le 2c^2/N .
$$
For this diagonal law $1+\chi^2=\sum_j\pi_j^2/\pi_j^2=N+1$. In particular with $N=1$ and $a\downarrow0$, the earlier trace tends to 1 while $\chi^2$ stays at 1.

A product approximation can hide any fixed $c>.09590$ at errors of order $B^{-2}$. Also $\mathcal D_A(W)\le4A\,\mathrm{TV}(W,\pi\otimes\pi)$, so a cap $o(B^2)$ cannot suffice for a fixed positive score threshold. The sufficient cap in §1 grows as $B^4$, leaving a gap between these two powers. Strictly positive kernels are obtained by perturbing the one-tick matrix with a positive multiple of $P$ and normalizing its top eigenvalue. At each $N$ choose the perturbation by continuity so that the displayed asymptotics persist.

## 5. Finite labels at fixed physical size

The following uses additional analytic hypotheses. At physical side $P$ take $s=P D_N$ divisible by 12. With the [common rectangular extraction, pressure and spectral hypotheses](WILSON_BULK_TRACE.md#1-normalization-and-main-estimate), at fixed $P$ with $P/4$ above the reference threshold, the limiting log trace at $P/4$ is at most $(4+6/4)C_0 P^2$. Thus $B=\exp(C_*P^2)$, $C_*>5.5 C_0$, suffices eventually on the extraction. A direct bound on the earlier finite traces would do as well.

Use separately the [history and strip regeneration hypotheses](WILSON_CUT_PARTITIONS.md#2-a-separate-channel-for-each-cut) with separation $\sigma=P/4$. For any fixed target $0<\delta\le1$ take an intermediate level $h$ so that two disjoint strips of half-width at most $\sigma/4$ independently regenerate the fine cuts with their exact marginals and joint error at most $\delta/2$, uniformly over finer depths. Indeed the errors per step $i>h$ have the summable upper bound
$$
 C_1(1+P D_h u)^C
     \exp[-c_1\sigma D_h u^{1/4}/(1+\log D_h)^{80}],
 \qquad u=D_{i-1}/D_h\ge 3^{i-1-h}.
$$
This uses the actual joint strip law. The power of the logarithm and the separation estimate come from the cited history input.

Here is an explicit rounding step preserving the marginals. Let $m$ be the total number of links on the two strips. Assume conditional on all predictors the independent last link noises have log densities with chordal Lipschitz constants bounded by $K_h$ at this level. For a translated normalized noise proportional to $\exp(\kappa\operatorname{Re}(UQ^{-1}))$ one can take an upper bound for $|\kappa|$. Round each unit quaternion to a cell of chordal diameter at most
$$
              \varepsilon=\frac{\delta}{8m(1+K_h)},\qquad 0<\delta\le1.
$$
A grid on the four ambient coordinates uses at most $(C_2/\varepsilon)^4$ labels per link. Given the two lists of labels, independently draw each strip from its **own true marginal conditional on its list**. The joint strip density varies by a factor at most $e^{mK_h\varepsilon}$ inside each product cell, since this holds for each component of its mixture. The product of the marginals has the same bound. The regenerated likelihood relative to the product is the cell average of the original likelihood, which varies by at most $e^{2mK_h\varepsilon}$. Thus the extra total variation is at most $e^{\delta/4}-1\le\delta/2$. Composition with the fine channels preserves the two marginals and gives the claimed total error. The alphabet is independent of the later fine depth at fixed $P,h,\delta$.

This yields a question about probabilities of finite lists at one retained level. No estimate here controls their dependence at weak coupling. The level, alphabet and constants can be very large, and the pressure and history inputs must hold on the same family for this application.

## 6. An upper bound in the fixed-coupling intervals

There is a converse estimate for the bounded statistic, valid without any regeneration assumption. In the full pair law put $\beta=\sum_{i>0}x_i$, $V_6=\sum_{i>0}x_i^6$. Then
$$
 \boxed{\begin{aligned}
 \mathcal D_A(W)&\le (2\beta^2+\beta+\beta^3)^2+2A\beta^4,\\
 \mathrm{TV}(W,\pi\otimes\pi)&\le (2\beta^2+\beta+\beta^3+\beta^4)/2 .
 \end{aligned}}                                                     \tag{3}
$$
In particular these bounds are uniform in the number of slice degrees of freedom at fixed $\beta$ and $A$. They apply to the actual slices and their independent local processings.

To see this write the two conjugated kernels in §2 of the [main note](WILSON_QUARTER_PAIR.md#2-an-inequality-for-a-positive-transfer) as $F+E$ and $F+H$, with $F=f_0\otimes f_0$. All products below are pointwise. By orthonormality, $\|E\|_2=\sqrt U\le\beta$, $\|H\|_2=\sqrt{V_6}\le\beta^3$. The diagonal identity gives $f_0^2\le Z$, hence $\int f_0^4\,d\pi\le Z$. Consequently
$$
 \|F^2/Z-1\|_2^2\le 2-2/Z\le2\beta^4 .
$$
Split $C-1=L+N$ with $L=F^2/Z-1+F(E+H)/Z$ and $N=EH/Z$. We have $\|L\|_2\le 2\beta^2+\beta+\beta^3$ and $\|N\|_1\le\beta^4$. For the optimal test $g=\min(C,A)$ put $h=g-1$, so $|h|\le A$. Complete the square in $2\langle L,h\rangle-\|h\|_2^2$ and bound $2\langle N,h\rangle\le2A\|N\|_1$. This proves the first bound. The second follows by the triangle inequality. Rare diagonal labels explain why this proof retains $A$.

Use the [fixed-coupling graph and pressure bounds](WILSON_FRACTIONAL_INTERVALS.md#4-an-actual-two-cube-estimate-in-these-intervals) for $F_{\rm cube}(n)=\log Z_{\rm cube}(n)-n^4 f\le(56/15)e^{-gn}$. For $s=4n$ with $n\ge6$, monotonicity of the pressure and $p(\infty,s,s,s)\ge f$ give
$$
 \log(1+\beta)=ns^3[p(n,s,s,s)-p(\infty,s,s,s)]
       \le 64 F_{\rm cube}(n)\le(3584/15)e^{-gn}.                 \tag{4}
$$
If $gn\ge12$ this gives $\beta<1/600$. Thus the bound $B=2$ is valid, and (3) gives $\mathcal D_{200^4}(W)<.025$. If $gn\ge14$ then $\beta<1/5000$ and the total variation in (3) is below $.00011=.00044/2^2$. These estimates use the observed pair itself as the records, with $\delta=0$.

| Assumed coefficient range | $g$ per tick | Sufficient $s$ for $\mathcal D_{200^4}<.025$ | Sufficient $s$ for total variation $<.00011$ |
|---|---:|---:|---:|
| $0<b\le1.020$ | .59162 | 84 | 96 |
| $0<b\le1.02328535$ | .00966 | 4980 | 5808 |

Use any multiple of 12 at least the indicated side. The [rational check](scripts/check_wilson_quarter_pair.py) bounds the exponential comparisons by finite Taylor sums. The coefficient ranges inherit the cited graph and propagation assumptions. This is an application of an existing pressure estimate to the probability observable. It does not extend those coefficient ranges, give a bound on the uncapped $\chi^2$, or establish the required estimate as $b$ grows on a refining trajectory.

## 7. Equivalence after increasing the side by a fixed factor

Assume the finite Wilson transfer and fractional shift comparisons in the [two-cube theorem](WILSON_FRACTIONAL_SHIFTS.md). At the same bare coefficient consider two tests.

* At a multiple $n$ of 60 require $d_2(n)=16\log Z_{\rm cube}(n)-\log Z_{\rm cube}(2n)\le.19337$.
* At a multiple $s$ of 12 require **both** $\operatorname{Tr}Q^{s/4}\le2$ on the spatial cube of side $s$ and $\mathcal D_{200^4}(W)\le .05$ on the ordinary pair.

Success of the first at $n$ implies success of the second at $s=972n$. Indeed the first supplies the early exponent $g=.08413863/(1.7n)$ starting at side $1.7n$. By the [pressure telescoping estimate](WILSON_FRACTIONAL_INTERVALS.md#4-an-actual-two-cube-estimate-in-these-intervals), $F_{\rm cube}(m)\le(56/15)e^{-gm}$ for $m\ge 1.7n$. At $m=s/4=243n$ we have $gm>12$, so (3) and (4) give even $\mathcal D_{200^4}(W)<.025$. Conversely the second test gives $U_{s/2}<.09590$ by §2 with no regeneration error. The [forward implication](WILSON_QUARTER_PAIR.md#5-return-to-the-wilson-problem) gives success of the first at $n=120s$.

Thus on any fixed sequence of meshes the existence of successful boxes of **bounded physical size on infinitely many meshes** is equivalent for these two tests. This comparison uses no graph estimate or rectangular continuum extraction. The factor 972 is a sufficient enlargement, with no claim of optimality. The reverse implication concerns a bounded score with a trace ceiling. The rare-label example prevents an analogous deduction for the uncapped second moment from arbitrary small trace excess alone.
