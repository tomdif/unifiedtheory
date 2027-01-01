# Recovering the Wilson heat spectrum from two measured bands

25 December 2026 AST · Proof for review · [Pressure of bands](WILSON_COARSE_PRESSURE.md) · [Two-sided sampling](WILSON_PIN_SCREEN.md) · [Finite measurements](WILSON_SYM27_FINITE_TEST.md) · [Route B Hunt 2C](mass_gap_swarm_20261221/route_b_affinity/MECHANISM_HUNT2C_APE2_RP_COARSERP_AND_RUNNING_CASCADE.md)

## 1. A comparison on one space

Use the original finite periodic spatial lattice and the Wilson transfer in Perron coordinates. Thus $Q$ on $L^2(\pi)$ is positive self-adjoint, $Q1=1$, $k_u$ is the kernel of $Q^u$ in stationary probability and $z(u)=\operatorname{Tr}Q^u$. The eigenvalues are $e^{-E_j}$ with ground energy zero, counted with multiplicity. A zero eigenvalue can be omitted or represented at infinite energy.

Take a periodic time length $n=2a$. Use the entire fine cuts $X,Y$ at $0,a$. Obtain records $A,B$ on the bands of radii $w$ about those cuts, $0\le 2w<a$, by identical rules related by time translation and independent auxiliary seeds in each band. The rule may use any raw links in the band, including temporal links and the two spatial boundary cuts. It may be anisotropic. Let $p$ be the **joint law of all four variables** on the time ring. Consider the approximation
$$
    p_{\leftarrow}(dx,du,dy,dv)=q(du,dv)\,\kappa_u(dx)\kappa_v(dy),
      \qquad q=\mathcal L(A,B),\qquad
           \delta=\|p-p_{\leftarrow}\|_{\rm TV},                     \tag{1}
$$
where $\kappa$ is a separate decoder, for example the conditional law of $X$ given $A$ on this ring. Variation uses the supremum over events. The record must be retained in this comparison. The conditional tests of [§2 of the band test](WILSON_PIN_SCREEN.md#2-additive-bounds) give
$\delta\le T(X;Z_X\mid A)+T(Y;Z_Y\mid B)$ for the actual conditional decoders.

Let $M$ have kernel the **entrywise** square root of the joint density $q$ in the same product reference on the two copies of the alphabet. For a finite alphabet simply take $M_{uv}=\sqrt{q_{uv}}$ in counting measure. It is symmetric with nonnegative entries and $\|M\|_{\rm HS}=1$. It may have negative eigenvalues. Define
$$
 \begin{split}
   u&=\frac{z(n-4w)}{z(n)},\\
   \epsilon&=\sqrt{2(1-1/u)}+\sqrt{2\delta}.
 \end{split}                                                       \tag{2}
$$
There are isometries $I$ from the fine space and $J$ from the alphabet space to a **common** $L^2$ space on one pair $(x,A)$ for which
$$
    \boxed{\displaystyle
       \left\| I\,\frac{Q^a}{\sqrt{z(n)}}\,I^*
                            -J M J^*\right\|_{\rm HS}\le\epsilon.}    \tag{3}
$$
Neither isometry mixes distinct values of its own variable. For a multiplication operator by any bounded function $F(x)$ on the common space,
$$
       I^* F I=F,\qquad J^* F J=\operatorname{diag}\kappa(F).        \tag{4}
$$
One can always take the alphabet marginal as reference and drop null letters. The comparison holds for standard Borel observations. For the uses below all channels have densities, deterministic coarse bins on the cut being allowed as well.

This is a finite periodic statement, independent of any renormalization estimates. The first term of (2) measures the cost of receiving data from a finite band instead of just a cut. The second term measures the remaining uncertainty about the opposite side after receiving the record. In particular it does not require an eigenfunction bound depending on the smallest value of the Perron vector.

## 2. Width of the bands

Take as reference two independent stationary path segments from $-w$ to $w$, including the conditional internal link bridges and the local seeds. Denote their middle cuts by $x,y$. The two endpoints of each segment are independent $Q^w$ draws given its middle. This uses reversibility. Set $g=a-2w$. For the two gaps between segments let $D_1,D_2$ be the two $k_g$ values between the facing endpoints. Under the reference conditional on $x,y$, they are independent identically distributed with mean $k=k_a(x,y)$. The density of the time-ring law of the segments is $D_1 D_2/z(n)$ by composition around the ring. The comparison density $k^2/z(n)$ keeps the correct law of $x,y$ and uses independent stationary segments given those cuts.

The affinity of these two laws is
$$
       z(n)^{-1}\int k\,(\mathbb E[\sqrt{D_1}\mid x,y])^2\,
                                                        d\pi^2 .
$$
Write $l=\mathbb E[D_1^2\mid x,y]$. By Hölder,
$k^3\le(\mathbb E[\sqrt{D_1}\mid x,y])^2 l$. Consequently the affinity is at least
$$
     z(n)^{-1}\int k^4/l\,d\pi^2
        \ \ge\ \frac{(\int k^2d\pi^2)^2}{z(n)\int l\,d\pi^2}
        \ =\ \frac{z(n)}{z(2g)}.                                   \tag{5}
$$
Indeed the two endpoints used by $D_1$ are independently stationary before conditioning. Zero-over-zero contributions can be set to zero. Project to $(X,A,Y,B)$, increasing affinity. Denote the resulting comparison law by $p_{\rightarrow}$. Its channels $\lambda_x(du)$ from $x$ are the laws of the record in a stationary band conditional on the center. In particular they do not use the period $n$ beyond the choice of band.

For probability densities write $H(p,p')=\|\sqrt p-\sqrt{p'}\|_2$, with square twice one minus the affinity. We have $H(p,p_{\rightarrow})\le\sqrt{2(1-1/u)}$ and $H(p,p_{\leftarrow})\le\sqrt{2\delta}$ by (1). In particular the distance between the two comparison square roots is at most $\epsilon$.

Use as the common one-side reference the sum of the probabilities $\pi(dx)\lambda_x(du)$ and $q_A(du)\kappa_u(dx)$. Let $I$ multiply a function of $x$ by the square root of the first density relative to that reference. Let $J$ multiply a function of $u$ by the square root of the second density, using $q_A$ as alphabet reference. These are the asserted isometries, with (4). A density relative to a product of two references is unitarily converted on its support to the same kernel in this new convention by multiplying square roots. Thus the two kernels in (3) are exactly the square roots of $p_{\rightarrow},p_{\leftarrow}$ in the common product reference. This proves (3). In finite counting measure on the alphabet, additionally divide the alphabet functions by $\sqrt{q_A(u)}$ in $J$.

We will use two variants. First, the two unit Hilbert–Schmidt vectors in (3) make an angle at most $\arccos(1/u)+\arccos(1-\delta)$ by (5) and the spherical triangle inequality. Second, if the actual conditional decoders are used and $I_{\rm loss}=I(X,A;Y,B)-I(A;B)$ is finite, one may replace $1-\delta$ in the angle by $e^{-I_{\rm loss}/2}$ whenever larger. Indeed the relative entropy from $p$ to $p_{\leftarrow}$ is exactly $I_{\rm loss}$, and Jensen bounds the affinity. The difference here is equivalently the sum of two conditional informations, avoiding subtraction of divergent quantities.


## 3. A trace bound without a width assumption

Even if the first error in (2) is large, a finite message in (1) gives
$$
                  \boxed{\displaystyle
                       z(n)\le K/(1-\delta)^2 }                    \tag{6}
$$
for $K$ the number of possible first messages and $\delta<1$. This conclusion only needs variation error $\delta$ **after dropping the records**, and only a mixture of $K$ product measures is required. The loss can be arbitrarily close to one at fixed $K$ as long as it stays bounded away from one on the sequence being compared.

Indeed the decoded cut law is $p'=\sum_{j=1}^K c_j\alpha_j\otimes\beta_j$ with probability weights. For the product probability
$$
                  \nu= (K^{-1}\sum_j \alpha_j)
                                  \otimes (\sum_j c_j\beta_j),
$$
we have $p'\le K\nu$. Thus the affinity of the true cut law $p_f$ with $\nu$ is at least $K^{-1/2}$ times its affinity with $p'$, hence at least $(1-\delta)/\sqrt K$. The maximum affinity with any product probability is the operator norm of $Q^a/\sqrt{z(n)}$, namely $1/\sqrt{z(n)}$. This last assertion is simply the variational formula on square roots of product factors, since the kernel is nonnegative, with singular factors treated in a common reference. It proves (6). The same proof works for a truncation to $K$ messages of high probability, increasing the variation budget by the discarded probability.

To apply this at a shorter clock $n_0<n-4w$ on the **same spatial lattice**, convexity of $\log z$ gives
$$
       0\le\log u\le\frac{4w}{n-n_0}\log z(n_0)
       \le\frac{4w}{n-n_0}
                  \big[\log K_0-2\log(1-\delta_0)\big].             \tag{7}
$$
Thus (6) at one shorter clock suffices for a dimension-independent width estimate at longer clocks if the earlier number of messages is bounded through refinement. In (6) the error is multiplicative in the bound for $z$, which matters when $K$ is very large.

## 4. Recovering levels, degeneracies and Gibbs weights

Let $\lambda_j=e^{-aE_j}/\sqrt{z(n)}$ be in decreasing order. Let $s_j$ be the positive eigenvalues of $M$ in decreasing order with zeros appended, $M_+$ its positive part and $s_0=\|M\|_{\rm op}>0$ its largest eigenvalue. A symmetric nonnegative kernel has the latter equality by taking absolute values in its variational formula. Then
$$
 \begin{split}
    \sum_j(\lambda_j-s_j)^2+\|M-M_+\|_{\rm HS}^2&\le\epsilon^2,\\
    \sum_j |e^{-nE_j}/z(n)-s_j^2|&\le2\epsilon .                    \tag{8}
 \end{split}
$$
One may also use the decreasing singular values in the second line. Indeed removing the negative part can only reduce squared distance to a positive operator, by at least the squared norm removed. For positive compact operators their Hilbert–Schmidt pairing is at most the dot product of the ordered eigenvalues. Expand in the two eigenbases and note that the squared overlap matrix has row and column sums at most one. An initial rectangle of $h$ rows and $k$ columns therefore has mass at most $\min(h,k)$. Layer the two decreasing sequences by their initial segments and apply monotone convergence. For singular values use the same comparison with the absolute value of the symmetric operator. Cauchy on the difference of squares gives (8).

In particular $1/\sqrt{z(n)}\in[s_0-\epsilon,s_0+\epsilon]$. When $s_0>\epsilon$,
$$
       \frac{(s_j-\epsilon)_+}{s_0+\epsilon}
             \le e^{-aE_j}\le
          \min\left(1,\frac{s_j+\epsilon}{s_0-\epsilon}\right).
                                                                    \tag{9}
$$
Repeated eigenvalues are included. A gap estimate needs the **second** eigenvalue, including multiplicity of the first. For an observed table with certified variation error $\delta'$ in place of the exact $q$, the perturbation of its entrywise square root in Hilbert–Schmidt norm is at most $\sqrt{2\delta'}$. Symmetrize the table by exchanging the two records before use. For (8)–(9) this simply adds $\sqrt{2\delta'}$ to the budget.

The comparison also controls vectors in the common space. If a unit vector is an eigenvector of the first operator in (3) of eigenvalue $\lambda>0$, its norm outside the $J$ range is at most $\epsilon/\lambda$. More generally its squared norm on any spectral set of $J M J^*$ at distance at least $\rho>0$ from $\lambda$ is at most $\epsilon^2/\rho^2$ by applying $J M J^*-\lambda$. For an orthonormal list of such eigenvectors these estimates with a common lower bound on the distances hold even for the **sum** of squared errors, by the Hilbert–Schmidt bound. The roles of the operators can be exchanged. If a finite symmetry acts on the records and cuts and the laws and channels intertwine that action, the common-space measures are invariant. One can make the same comparisons separately on each symmetry sector with squares summing to at most the common squared error. In a sector the largest eigenvalue of the whole table, not a separate sector maximum, sets the energy normalization.

## 5. An entire heat operator and cut insertions

Set $S=M_+/s_0$. This matrix is a positive contraction. It need not be entrywise nonnegative. Put $b_0=\sqrt{z(n)}$ in this section only. A convenient uniform error is
$$
                e_0=(b_0+b_0/s_0)\epsilon .
$$
Indeed by (3), (8) and removal of the negative part,
$$
       \|I Q^a I^*-J S J^*\|_{\rm HS}
         \le b_0\epsilon+|b_0-1/s_0|\|M_+\|_{\rm HS}\le e_0.
$$
For any real $t\ge a$ one has
$$
        \|I Q^t I^*-J S^{t/a}J^*\|_{\rm HS}\le (t/a)e_0 .           \tag{10}
$$
For two positive contractions expand the difference of their powers between their two eigenbases, completing the bases at zero. Each entry of the difference is multiplied by a divided difference of $x^{t/a}$ on $[0,1]$, of modulus at most $t/a$. This proves (10) including noninteger exponents. At $t\ge2a$ split at $t/2$ and use the trace norm inequality for products of Hilbert–Schmidt operators, obtaining
$$
       \|I Q^t I^*-J S^{t/a}J^*\|_1
                   \le (t/(2a))(b_0+1/s_0)e_0 .                    \tag{11}
$$
For a list of $l\ge2$ cuts with $t_i\ge a$ and $|F_i(x)|\le1$,
$$
 \left|\operatorname{Tr}\prod_i (F_i Q^{t_i})-
       \operatorname{Tr}\prod_i
             \big(\operatorname{diag}\kappa(F_i) S^{t_i/a}\big)\right|
          \le \max(b_0,1/s_0)\,e_0\sum_i(t_i/a).                   \tag{12}
$$
Use (4) and telescope inside the common trace. Pair each difference in (10) with any other heat factor in Hilbert–Schmidt norm, bounding everything else in operator norm by one. The same method treats one insertion at $t\ge2a$ by (11). Formulas (10)–(12) use the decoder for **one fixed calibration ring** even when the final period changes. To compare normalized expectations also apply the estimate to the identities. Both denominator traces are at least one. These statements concern time-separated multiplication operators and give no multiplicativity of the decoder at coincident times.


## 6. Consequence using the proposed sampling estimates

Here we add hypotheses. Use the [exact flow](WILSON_SYM27_EXACT_FLOW.md), [reverse sampling](WILSON_SYM27_REVERSE_TV.md) and [finite measurement estimates](WILSON_SYM27_FINITE_READOUT.md), including their analytic and geometric assumptions. They have not been completely verified. The ordinary finite results above do not depend on them.

Write $D=2^k$, take spatial side $mD$ and time $ND$, and fix the positive integers $m,N$. Assume the run through level $k$ ends in the prescribed fixed high interval and is admissible both at $N$ and at a fixed shorter $N_0<N$, with the same bare coefficient at both sizes. All minimum period and divisibility conditions of the sampling estimates are retained. For a sufficiently large fixed $h\le k$ use level $i=k-h$. Its coefficient is comparable to $1+h$. Take radius $r=\lceil C_0(1+h)\rceil$ in level-$i$ cells and the polynomial emissions on bands of radius $2r$ on that level, centered on the two full cuts. Enlarge $C_0$ as needed. There are bounds, uniform in $k\ge h$ for all sufficiently large $h$,
$$
    \delta\le C m^3 e^{-c_1 h},\qquad
    \log K\le C m^3 8^h(1+h)\log(2+h),\qquad
    w\le C D(1+h)2^{-h}.                                          \tag{13}
$$
Here $c_1$ can exceed any fixed constant by increasing $C_0$. Use the same measurement prescription at $N_0$, where an independently chosen sufficiently large $h_0$ will suffice.

We specify the dependence on $h$ since the [fixed-$h$ version](WILSON_SYM27_FINITE_TEST.md#2-obtaining-the-two-channels) alone would not suffice. At reverse depth $v$ the input parameter is at most $C(1+h+v)$. In [one reverse step (4)](WILSON_SYM27_REVERSE_TV.md#2-one-reverse-step) the collar is $C'b$ plus $q_v$ and the cost prefactor per input cell is polynomial in $b$. Use $q_v=\lceil c_0 r(1+v)^2\rceil$. In level-$i$ units the total collar is at most
$$
          \sum_{v\ge0} 2^{-v}[q_v+C'(1+h+v)]\le r/2
$$
by small $c_0$ then large $C_0$. As in the composition proof there, separation leaves both restricted computations disjoint. Dividing the error by the number of target cells bounds it by
$$
     C(1+r)^4 \sum_{v\ge0}16^v(1+h+v)^p e^{-c c_0 r(1+v)^2}
                                                       \le C'e^{-c' r}
$$
with exponent independent of sufficiently large $C_0$. Removing the extended records by the posterior estimate over the additional collar costs a polynomial times $\exp[-c(r-C'\log(2+h))]$ per original target cell. The [two-channel argument](WILSON_SYM27_FINITE_TEST.md#2-obtaining-the-two-channels) keeps both observed records, as required in (1). There are $(m2^h)^3$ target cells per side. This proves the first bound of (13). The other bounds use the $C(1+h)^{3/2}$ possible letters per positive link and the local dependence of the **forward** sampling rules. A fixed local extension at each earlier grid has bounded total radius in level-$i$ units by the dyadic sum. This uses the measurement rule with local forward decisions, not the much larger reverse collar.

Choose $h_0$ fixed so that $\delta_0\le1/2$. By (6), $z(N_0D)$ is bounded by a constant depending on the fixed geometry, uniformly in sufficiently fine cutoffs. This proof of the trace bound only uses one imperfect finite decoding. It does not need the [high-temperature asymptotic](WILSON_WIDE_COUNT.md#3-arbitrarily-fine-cutoffs-at-fixed-physical-size). By (7) and (13), at $n=ND$,
$$
                    \epsilon\le C_{m,N,N_0}\sqrt{(1+h)2^{-h}} .     \tag{14}
$$
In particular $s_0$ is bounded away from zero at fixed geometry for $h$ large. Equations (8)–(12) approximate all heat levels of bounded $D E_j$ including multiplicities, all Gibbs weights in summed absolute error, and the longer heat kernels with cut insertions. No cutoff-dependent waiting time for a small spectral residue is needed. The table size for fixed accuracy is independent of $k$, though very large. There is no bound here uniform in growing $m,N$ on the constant in (14).

**Local insertions.** The conditional decoder in (4) can be made spatially local for $|F|\le1$ depending on a subset of the fine cut. Take the projected support $C$ of that subset in level-$i$ cells. Use only the emission letters on $C^{+2r}$ in the band. The conditional mean of $F$ there differs from $\kappa(F)$ in $L^1(q_A)$ by at most $C|C|e^{-c r}$ with the choices of (13). Indeed the single-set reverse kernel on $C^{+r}$ works jointly with all emissions given the extended history. The posterior estimate on $C^{+r}$ conditioned on $C^{+2r}$ separates it from the entire exterior including the remaining band emissions. For a bounded variable the corresponding change of conditional mean in $L^1$ costs at most twice the conditional variation. Apply the same estimate to the marginal small region and use the triangle inequality. This proves the assertion with adjusted constants.

To insert the approximation in (12), for a diagonal error $d$ and $v\ge1$,
$$
      \|\operatorname{diag}(d) S^v\|_{\rm HS}^2
         \le s_0^{-2}\sum_u |d(u)|^2 q_A(u)
         \le 2s_0^{-2}\|d\|_{L^1(q_A)} .
$$
Indeed $S^{2v}\preceq M^2/s_0^2$ and the latter has diagonal $q_A/s_0^2$ in counting measure. Telescope and use a second heat factor as in (12). The spatial enlargement tends to zero in $D$ units. This bounds matrix elements involving all bounded cut readings through their local predictions. A proof of continuum locality of unbounded renormalized fields would require further estimates.

An unconditional application at smaller blocking depths is also available. In the range of [the pin cascade (1)](WILSON_PIN_CASCADE.md#1-statement) use its two-arm estimate for each conditional cost below (1) with records on the final grid. Take a fixed collar to contain the forward dependencies. The joint decoding error is then at most $C M_{\rm sp}e^{-c r/(1+j)}$ for bands of radius $r$ in final steps, with $M_{\rm sp}$ the final spatial site count. The remaining width term can be evaluated at the original two nearby periods. This does not by itself give a small error for every geometry or for a stack of exponential stride in the coupling.

## 7. What the four-observable fit can certify

The stationary time-plane compression in [Hunt 2C §2.1](mass_gap_swarm_20261221/route_b_affinity/MECHANISM_HUNT2C_APE2_RP_COARSERP_AND_RUNNING_CASCADE.md#21-theorem-mh2c-3-exact-coarse-to-fine-transfer-compression--two-sided-sandwich) has the [conditional-cut interpretation](WILSON_PIN_REFLECTION.md#3-what-reflection-gives). On the full future range use $J^*Q^D J$ with $J$ the average over the plane noise. For non-gauge-invariant plane readings the fine transfer acts on the whole cut space and annihilates the gauge complement, or one includes gauge projection in the map to the invariant fine space. The positive spectrum is the same in both conventions. At positive final noise the future range can also have a nullspace for **one forward step**. For example an individual entry of one observed spatial link has positive plane norm while its conditional mean has zero gauge projection. The stationary interpretation of the reflected Hilbert space should be kept separate from the Gibbs ring with two reflection cuts. 

Section 3.3 uses $\rho(A;B)\le T(A;B)$ for maximal correlation and variation from independence. This inequality fails even at two opposite cuts of a positive transfer. For a Bernoulli probability $\pi=(1-p,p)$ take
$$
 q_{ij}=(1-\rho)\pi_i\pi_j+\rho\,\pi_i{\bf1}_{i=j},
                         \qquad 0<p,\rho<1.
$$
The maximal correlation is $\rho$ since the centered spaces are one-dimensional. In contrast $T=2\rho p(1-p)$. At $p=10^{-3},\rho=9/10$ this is $0.0017982$. The matrix $M_{ij}=\sqrt{q_{ij}}$ is positive definite since $q_{00}q_{11}>q_{01}^2$. It has positive entries and $\operatorname{Tr}M^2=1$. Thus $M^{1/a}$ is a positive-definite transfer with positive entries for every integer $a\ge1$ and it realizes exactly $q$ at opposite cuts of the $2a$ ring. Positivity of its off-diagonal entry follows from the positive divided difference of the power on its two eigenvalues. No general ordering of the two dependence measures is used here.

A bounded pair of readings does give
$$
 T\ \ge\ \frac{2|\operatorname{Cov}(F,G)|}
                      {\operatorname{osc}(F)\operatorname{osc}(G)}
$$
for positive oscillations, by centering at the midranges. In particular a correlation coefficient requires the standard deviations as well as the ranges to give this lower bound on $T$. Small observed correlation alone gives no upper bound.

Even on a stationary chain, the maximum lag-one normalized correlation in a finite span of centered readings is a **lower** bound on the maximal correlation. Taking minus its logarithm gives an **upper** bound on the full gap when the positive transfer interpretation applies. For an exact example take five independent symmetric two-state chains, each with stationary probabilities $(1/2,1/2)$ and transition entries $(1\pm\lambda)/2$ on and off the diagonal, respectively. Set $\lambda=1/20$ on four coordinates and $\lambda=999/1000$ on the fifth. Reading the first four signs gives canonical correlation $1/20$ and fitted gap $\log20$, whereas the full gap is $-\log(999/1000)$. All transfer eigenvalues are positive. Even perfect measurement of the chosen four channels misses the last state. This example concerns the inference rule. It does not estimate the actual $SU(2)$ value. On a short periodic ring there is the additional complication of signed differences of transfer energies. Bounds such as (3) require explicit coverage of all sectors and a decoding estimate.

The missing infrared estimate is a bound on the **actual** measured law at sufficiently large physical sizes that rules out a second thermal level close to the first. Neither finite output count nor a fit on a few observables supplies that bound.


## 8. Finite checks

The [replay](scripts/wilson_band_spectrum.py) verifies the two-state variation and correlation by rational arithmetic, checks five transfer roots numerically, and computes the five-coordinate example with the full 32-state matrix. It then constructs the bands by summing over triplets of cuts in each of 210 seeded finite examples, implements both common-space embeddings and checks (3), (6), (8), (10), (11) and a three-insertion form of (12). In 69 of the examples the entrywise square root of the observed table has an eigenvalue below $-10^{-10}$. On tests directly reading the middle cuts, the largest discrepancy of the reconstructed first excited to vacuum ratio from the true ratio was $2.46\cdot10^{-13}$ rounded. The [record](data/wilson_band_spectrum.json) gives representative rows. The floating-point tests are consistency checks on the finite identities.

