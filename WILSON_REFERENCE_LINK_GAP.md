# A one-link variance test on the reference geometry

28 December 2026 · Conditional mass criterion for review · [Proof map](WILSON_MASS_GAP_PROGRESS.md) · [Wave estimate](WILSON_LINK_WAVE_CONE.md) · [Unweighted calculation](WILSON_PATCH_PROFILE_BOUND.md) · [Previous two-input criterion](WILSON_TYPICAL_PATCH.md)

**No Wilson lower bound at the required strength is proved here.** This argument removes a separate assumption on long stochastic times from a patch criterion, using a local repair input and information through a shell. Its quantitative test is a mean conditional variance on a single reference geometry.

## 1. The local test

Use the ordinary refining isotropic four-dimensional $SU(2)$ Wilson laws. Take the reference and analytic inputs 1–3 of [the reference patch argument](WILSON_REFERENCE_PATCH_GAP.md#1-one-choice-of-parameters). Here the reference side $r$ can be any multiple of 16 at least 64. The larger size in that note was only to fit its window. As there, the local operations need only one reference copy at a time. All tests use the actual same coefficient at the given depth as the ambient cubes, including any dependence on the volume label. All field approximation and continuum identification requirements remain separate.

Take **one fixed integer** $4\le a\le r/2-2$, $d=D_N$ ticks per physical unit and $L=ad$. In the reference cube take the links $U$ with at least one endpoint in a translate of $\{1,\ldots,L-1\}^4$. Let $Z$ contain the other links in the plaquettes meeting those links. For real $|h(U,Z)|\le1$ use the expectation $\sigma$ on the actual reference cube. Write
$$
   V(h)=\mathbb E_\sigma\operatorname{Var}_\sigma(h\mid Z),\qquad
   E_w(h)=\sum_{e\in U} w(e)
            \mathbb E_\sigma\operatorname{Var}_\sigma
                         (h\mid\text{all links except }e) .
$$
One **open** input is
$$
       \boxed{\displaystyle
          \sup_{|h|\le1}\left\{V(h)-\frac{L^2}{b}E_w(h)\right\}
                          \longrightarrow0 .}                      \tag{1}
$$
Here $b$ is a dimensionless rate coefficient, unrelated to the bare coupling. The limit is through refinement at fixed ambient period, for each sufficiently large period, or a common upper bound tending to zero in that order. In particular we require vanishing at each of these fixed periods before taking the period limit. The rate need not be uniform in $h$ beyond the displayed supremum. Each single-link term has rate one before multiplying by its weight.

Use **any one** row. The last column is a lower bound on the selected physical gap conditional on (1) and the other inputs.

| Weights | $b$ | Allowed coefficient $c$ in (2) below | Conditional mass |
|---|---:|---:|---:|
| All one | $10$ | $1/3$ | $\sqrt{2}/(3a)$ |
| All one | $9.443$ | $.0002$ | $\sqrt{.0004/3}/a$ |
| Profile below | $2$ | $.56$ | $\sqrt{1.12/3}/a$ |
| Profile below | $1.8$ | $.00005$ | $\sqrt{.0001/3}/a$ |

For the last two rows use precisely [the original weights](WILSON_PATCH_GAP.md#1-a-concrete-sufficient-inequality), with the vertex function zero outside the interior, $1/L+\prod_{j=1}^4 f(x_j/L)$ inside, $f(t)=2t(1-t)[1+4t(1-t)]$, and the average of the endpoint values on each link. The floor matters for the local inequality. One cannot remove the weight by using its maximum and keeping the same $b$ in the conclusion. The earlier [short-scale obstruction](WILSON_PATCH_EXIT.md#8-a-wilson-counterexample-when-the-patch-is-small-compared-with-the-coupling) also warns against extrapolating this weighted test to arbitrary cutoff scales.

## 2. How the one-cube inequality is used

Let $Q_e$ omit one link by conditional integration subtracted from identity and $B=L^2\sum_e Q_e$ on all links of an ambient torus. Under (1) we have for real $|h|\le1$
$$
          \boxed{\displaystyle
             \|Bh\|^2\ \ge\ c\langle h,Bh\rangle-\eta_{P,d},
              \qquad \lim_{d\to\infty}\eta_{P,d}=0
                        \text{ for each fixed large }P .}          \tag{2}
$$
Indeed, condition the deficit in (1) on $Z$. Its positive part is at most one and has reference mean at most the displayed supremum, by multiplying $h$ by the indicator where the **conditional** deficit is positive. Both the variance and all the one-link terms commute with this restriction in the sense of [the boundary argument](WILSON_REFERENCE_PATCH_GAP.md#2-moving-a-signed-inequality-without-changing-its-coefficient). This uses only nonnegative weights in the test. The patch and collar fit in a block of side $r/2$. By [the one-block comparison](WILSON_LOCAL_RECTANGLE_COPIES.md#1-the-inequality) the ambient deficit is bounded by a fixed constant times the sixteenth root of the reference error. Exterior substitution by a seed conditional on the collar gives the same bound for full-field tests. Denote this new error by $\delta$. Translation gives one uniform error without summing over locations yet.

For the unweighted rows apply [the finite sine multiplier](WILSON_PATCH_PROFILE_BOUND.md#2-summing-the-translated-forms). For the weighted rows use the same upper bound with the original vertex function. Adding $1/L$ on the interior indicator leaves (3) of that proof unchanged at leading order. Indeed the squared first difference of this added part at offset $u$ has sum $O(L |u|)$ for $1\le |u|=o(L)$, and Cauchy–Schwarz controls the cross term. For the lower bound the generator now agrees with the weight used in the test. Complete the square there with $\kappa=b/L^2$, giving
$$
       \sum_z\|H_z h\|^2\ge (b/L^2)S\langle h,Hh\rangle
                                            -(b/L^2)^2 V_{\rm sites}\delta .
$$
In the notation $I,M,J$ of the multiplier proof, the coefficient limit is $(b I-J/8)/M$. Here $I=(3/5)^4$, $M=(146/315)^4$ and $J=4(164/35)(146/315)^3$ by integration. The critical coefficient is $255195152/141776649<1.8$. For either choice the loss in (2) is at most $C(V_{\rm sites}/L^4)\delta$. The volume factor is bounded at each fixed $P$. The order of limits is essential in this step.

## 3. Removing an atom without assuming stochastic memory loss

Use any real uniformly bounded local $f$ in a fixed open positive-time box and $F=(f-\tau_2 f)/2$, taking $|f|\le1$. Work with iterated weak limits of spectral measures of $B$ on $[0,\infty]$, extracting first through refinement for each fixed period and then along increasing periods. For any such limiting diagonal measure $\rho_F$,
$$
                        \rho_F([0,c))=0 .                          \tag{3}
$$

For the open interval apply (2) to $e^{-tB}F$, still bounded by one since the heat is a Markov average. For every fixed $t>0$ the limiting integral of $x(x-c)e^{-2tx}$ is nonnegative. The integrand is continuous with value zero at infinity. Any positive mass on a compact interval of $(0,c)$ contradicts this at large $t$, since the positive part is $O(e^{-2tc})$ for $t\ge1$. This is the [open-interval argument](WILSON_TYPICAL_PATCH.md#4-what-could-still-carry-the-signal). It gives no statement at zero.

For zero take $G_s=(1+sB)^{-1}F$ for $s>0$. It is bounded by one by the exponential time average. We have $\langle G_s,BG_s\rangle\le1/(4s)$ by the spectral theorem. The transported variance estimate (1) on any one patch gives
$$
       \mathbb E\operatorname{Var}(G_s\mid\text{outside that patch})
                     \le(1+1/L)/(4bs)+\delta .
$$
At sufficiently fine mesh every cube of radius $.92$ fits in such a patch since $a\ge4$. Thus first through refinement, then large volume, then $s\to\infty$, the maximum error for omitting one such cube vanishes. The [one-center argument](WILSON_REFERENCE_PATCH_GAP.md#3-from-a-missing-unit-cube-to-any-fixed-missing-cube) applies in these three limits. For any fixed $R$ and any proposed nonzero error it uses a finite number of repairs with bounds independent of $s,P,d$. It therefore gives the vanishing error for omitting $Q_R$ as well. Now (4) of [the sign comparison](WILSON_REFERENCE_PATCH_GAP.md#4-testing-the-residual-against-the-physical-field) bounds the remaining pairing with $F$ by a quantity tending to zero with $R$. Consequently
$$
           \rho_F(\{0\})=\lim_{s\to\infty}
              \int(1+sx)^{-1}\,d\rho_F(x)=0 .
$$
This argument is at growing volume. It does **not** assert the vanishing memory hypothesis at each fixed physical volume of the earlier criterion. It supplies what is needed with the ordered limits used here.

## 4. Physical decay

For fixed positive integer $k$ take the signed cross measure of $B$ at $\Theta F$ and $\tau_k F$. Invariance of $B$ under these symmetries and spectral Cauchy–Schwarz give domination by the diagonal measure of $F$ in total variation, also after taking weak limits. Thus (3) excludes the whole interval $[0,c)$ for this cross measure. The two sets of link midpoints have time separation at least $k d-O(1)$ ticks on sufficiently large periods. Apply [the wave bound (2)](WILSON_LINK_WAVE_CONE.md#1-a-limiting-matrix-element) to obtain
$$
     \overline{\lim}\ |\langle\Theta F,\tau_k F\rangle|
                    \le 2\exp(-k\sqrt{2c/3}/a).
$$
All extractions can be made on sequences approaching the ordered upper limit, with $k$ held fixed. The constants are independent of $k$.

In the **physical transfer** variable $x=e^{-\Delta E}$ the pairing is the integral of $x^k(1-x^2)^2/4$ against the positive reflected measure of $f$. On any compact positive band $[u,v]$ below $\sqrt{2c/3}/a$, this integrand is at least $e^{-kv}(1-e^{-2u})^2/4$. Sending $k\to\infty$ excludes the band. The proof works for arbitrary fixed positive-time bounded support with the corresponding margins in the sign argument. Complex readings follow by real and imaginary parts and positivity. [The selected-field passage](WILSON_LOCAL_TO_SELECTED.md#1-statement) gives the claimed conditional mass under its additional assumptions.

## 5. What is proved by the checks

The [rational and spectral controls](scripts/wilson_wave_cone_checks.py) and [record](data/wilson_wave_cone_checks.json) verify constants, midpoint counts, some finite propagation cases and a continuum test measure. They do not test (1) on the refining Wilson family. The [earlier exact overlap checks](scripts/wilson_patch_gap.py) concern the original profile. The [combined replay](scripts/check_wilson_invariant_return.py) includes the finite controls for this series of arguments. No analytic construction of four-dimensional interacting fields or unconditional mass follows from these checks.

## 6. Two checks on the hypotheses

**If the local rate holds with no additive error on the ambient law.** In the special case that (1) holds with zero error there for each sufficiently fine mesh, the operator argument through (2) gives an actual gap of at least $c$ for $B$ above constants. Indeed apply the homogeneous inequality by scaling bounded tests, then by density at each fixed cutoff. The kernel consists of constants because the finite Wilson density and its reciprocal are bounded against product Haar, and being independent of each single coordinate then implies constancy. In this case the reflected two-point estimate of §4 needs no coupling, history or cell analysis. For $F$ of mean zero the diagonal measure is already supported on $[c,\infty]$ before extraction. This observation does not remove the field hypotheses in a continuum interpretation.

**Unweighted control with a massless scalar.** Replace links by scalar sites at $\{1,\ldots,L-1\}^4$ with nearest-neighbor Gaussian energy, pins held fixed and precision $Q=-\Delta_D+(\mu a/L)^2$. Take single-site conditional updates at unit rate. By [the Gaussian calculation](WILSON_GAUSSIAN_PATCH_OBSTRUCTION.md#2-linear-sector), the linear-sector generator in whitened coordinates is $Q/(8+(\mu a/L)^2)$. Its lowest eigenvalue times $L^2$ tends to
$$
       b_{\rm scalar}=\lim_L L^2\frac{8(1-\cos(\pi/L))+(\mu a/L)^2}
                                  {8+(\mu a/L)^2}
                       =\frac{\pi^2}{2}+\frac{(\mu a)^2}{8}.
$$
The tensor argument there gives the same minimum above constants on all functions. In particular (1) fails with either unweighted coefficient at $\mu=0$, even with the additive error. To see this directly, let $Y$ be the unit normal first eigenfunction after conditional centering and use $h=\sin(Y/2)$. Its variance is $(1-e^{-1/2})/2$. By the conditional two-copy formula and the Lipschitz constant $1/2$, its energy is at most one quarter that of $Y$. Thus at zero mass the limiting deficit is at least $(1-e^{-1/2})/2-\pi^2/(8b)>0$ for $b\ge9.443$. This check is for the scalar comparison only. It also illustrates why positivity of all finite patch gaps is too weak to supply (1).

