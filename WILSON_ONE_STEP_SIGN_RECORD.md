# One time step of noisy signs suffices for the Wilson trace test

30 December 2026 (New York) · Proof for review · [Original test](WILSON_VARIATIONAL_SIGN_TEST.md#6-a-shorter-experiment-and-a-bound-on-both-ends-of-the-sum) · [Regenerating the slab](WILSON_SLAB_REGENERATION.md) · [Earlier Poisson wall](WILSON_FINITE_WALL.md#2-sampling-a-record) · [Shorter lists](WILSON_SPATIAL_TOKENS.md) · [Stopping](WILSON_LATE_RECORD_BOUND.md) · [Checks](scripts/check_wilson_one_step_sign_record.py) · [Record](data/wilson_one_step_sign_record.json) · [Lean](UnifiedTheory/Audit/WilsonOneStepSignRecord.lean)

The [fixed-period argument](WILSON_LOOP_CONCENTRATION.md) and [box boundary estimate](WILSON_BOUNDARY_RECORD_GAIN.md) give longer initial intervals under their stated hypotheses. A [joint estimate on shifted sectors](WILSON_SHIFTED_SECTORS.md#5-what-this-changes-for-the-sign-test) increases the sufficient allowance in §6 to $.04540$ and gives the corresponding conditional rate. The [.04082 comparison](#6-the-remaining-loss-on-the-shorter-interval) below uses the earlier half shifts.

## 1. The shorter experiment

Use the ordinary periodic four-dimensional $SU(2)$ Wilson law, positive coefficient $b$ multiplying each plaquette half-trace, all electric sectors included. Spatial sides are $2N$, the short time period is $N$ divisible by four, $m=N/2$ and the long time period is $L=N^2$. Use the same coefficient on both. Write $S=(2N)^3$, and let $Q$ be the positive gauge-projected transfer on a complete spatial cut divided by its Perron root. Use $z(t)=\operatorname{Tr}Q^t$ and $Y(t)=\log z(t)$.

Probe **only** the two steps $[0,1]$ and $[m-1,m]$, independently in design and private coins. One step includes both sets of $3S$ spatial links and the $S$ intervening time links. One trial chooses uniformly with replacement one of their $d=28S$ real coordinates. Its answer is a sign of conditional mean half that coordinate, precisely the original observation rule. Put
$$
      D=4096b+1024\log N,\qquad n=\lceil d D\rceil,\qquad
                         \epsilon=224N^{-15}.                        \tag{1}
$$
Write $p$ for the two lists with $n$ trials each on the short ring, $r$ for the two lists on the long ring and $v$ for the product of the two long marginals. All include designs. For any product law $q$ of the two lists the affinity obeys
$$
             \boxed{\mathcal A(p,q)\le z(N)^{-1/2}+2\sqrt\epsilon.} \tag{2}
$$
The proof needs no bound on an earlier trace. For the long product we also have
$$
  0\le Y(N)+E-\mathcal C,\qquad
  e^{-(Y(N)+E)/2}\le e^{-\mathcal C/2}\le\mathcal A(p,v),\qquad
  \mathcal C=D_{\rm KL}(r\Vert p)+D_{\rm KL}(r\Vert v),
  \quad E=(16/N+2N/L)Y(N/4) .                                      \tag{3}
$$
Take $N\ge16$. The conservative coefficient in $E$ permits using the same calculation for any placements inside the two edge strips of width one.

At $b\asymp\log N$ the number of trials per list is $O(N^3\log N)$. The previous $O(N^3(\log N)^2)$ endpoint sampled uniformly through a slab of logarithmic width. This improvement changes the design. Section 5 also gives a terminal estimate for the **original** uniform design. No bound on the total loss at the required small constant follows just from shortening the experiment.

## 2. A product of two signs measures a two-link path

The quaternion basis is $e_0=1,e_1=\mathbf i,e_2=\mathbf j,e_3=\mathbf k$. For target coordinate $a$, there are four pairs $(i,j)$ with $e_i e_j=\pm e_a$, one for each $i$ and one for each $j$. Choose such a pair uniformly, write its sign as $\tau$, and take independent raw observations of coordinates $i,j$ on two oriented links $U,V$. Negate the imaginary-coordinate answers on any link traversed backward. For $D_a$ equal to $\tau$ times the product of the two answers,
$$
             \mathbb E[D_a\mid U,V]=
                 \tfrac14\sum_{i,j:e_i e_j=\pm e_a}
                                  \tau\,\frac{U_i V_j}{4}
                         =\frac{(UV)_a}{16}.                       \tag{4}
$$
Either input coordinate requested by this procedure is uniform even at a prescribed $a$. Each use consumes fresh observations. The procedure never reads the actual link matrix.

Orient every spatial edge from an even to an odd vertex according to the parity of the sum of the three spatial coordinates. All spatial periods are even. In the two slices write the corresponding edge variables as $X_e,Y_e$ in this orientation. If $e$ goes from $i$ to $j$, let $T_i,T_j$ be the two positive temporal links. Use
$$
             x_e=X_e T_j,\qquad y_e=T_i Y_e .
$$
Then $x_e\cdot y_e$ is the real part of the temporal plaquette. Every $x_e$ uses only an **odd** temporal link and every $y_e$ uses only an **even** one. This separation holds simultaneously for every edge, even though six temporal plaquettes meet each time link.

## 3. From the answers to an exact observation of a crossing

For now give each raw coordinate an unlimited sequence of independent answers conditional on the field. The following algorithm is private to one step.

1. For each of the $3S$ spatial edges independently draw a Poisson number of proposals of mean $2048b$.
2. For each proposal choose a uniform output coordinate $a$. Apply (4) independently on $x_e,y_e$, using four raw signs. When the two output signs agree, increment the count $\ell_{e,a,\sigma}$ of their common sign $\sigma$. Otherwise do nothing.
3. Output just the array $\ell$.

Put $\rho=1/16$. Given the underlying links the counts are independent Poisson variables, of respective means
$$
  \lambda_{e,a,\sigma}
       =\frac{2048b}{4}\frac{1+\sigma\rho x_{e,a}}{2}
                         \frac{1+\sigma\rho y_{e,a}}{2}
       =128b(1+\sigma\rho x_{e,a})(1+\sigma\rho y_{e,a}).            \tag{5}
$$
This is ordinary Poisson splitting, obtained by expanding the probability generating function of a single proposal and exponentiating. Let $\nu$ be the product Poisson law with mean $128b$ in each slot, independent of any field. Write
$$
           F_\ell(U)=\prod_{e,a,\sigma}
                     (1+\sigma\rho U_{e,a})^{\ell_{e,a,\sigma}} .
$$
Since $\sum_{a,\sigma}(\lambda_{e,a,\sigma}-128b)=b x_e\cdot y_e$, the exact conditional density is
$$
       \boxed{\displaystyle
        \frac{d\Pr(\ell\mid X,Y,T)}{d\nu}
          = e^{-b\sum_e x_e\cdot y_e}\,F_\ell(x)F_\ell(y).}         \tag{6}
$$
The no-event probabilities cancel the whole temporal interaction. As in the [finite wall](WILSON_FINITE_WALL.md#2-sampling-a-record) and the [plaquette observation calculation](../yang_mills_mass_gap/circle/plaquette_gap_20261211/physical/swarm/sign/synthetic.md#1-poisson-observations-on-single-plaquettes), the remaining positive factors can separate the two fields. The point here is to generate a symmetric wall from the prescribed sign channel, without exact links, cell locations or field-dependent proposal probabilities.

### The gauge projection on the two sides

Let $M$ multiply by the exponential of one half the spatial action, $\Pi$ be spatial gauge averaging in product Haar, and $\Lambda$ be the Perron root before normalization. With the temporal links integrated, the unmarked kernel is $Q$. It obeys $\Pi Q=Q\Pi=Q$. Indeed the temporal Haar integral is invariant under independent gauge changes at the ends. Equivalently it is the projection of the kernel $M(X)e^{b\sum X_e\cdot Y_e}M(Y)/\Lambda$.

Multiplying the marked law by the kinetic factor and using (6) leaves the two independent temporal integrals
$$
      \Lambda^{-1}
          M(X)(\Pi_{\rm odd}F_\ell)(X)\,
          M(Y)(\Pi_{\rm even}F_\ell)(Y).
$$
The first average acts by right multiplication at every odd vertex, the second by left multiplication at every even vertex. Inversion of a Haar variable does not affect either integral. Neither partial average individually is claimed to be the full projection. Let $A$ have kernel
$$
             A(X,\ell)=\Lambda^{-1/2} M(X)(\Pi F_\ell)(X)
$$
from $L^2(\nu)$ to spatial Haar space. After one projects **both outer ends** of the marked step its kernel is $A(X,\ell)A(Y,\ell)$. This replacement is valid inside the ring if at least one unmarked step separates successive marks. Integrating out $\ell$ recovers the unmarked projected kernel. In particular
$$
         AA^*=Q,\qquad H=A^*A,\qquad
         H^k=A^* Q^{k-1} A,\qquad \|H\|=1.                         \tag{7}
$$
The equality $AA^*=Q$ is pointwise from the integral, including on the diagonal. At fixed lattice the integrals are finite by the exponential moments of Poisson counts and boundedness of all spins. The diagonal integral gives the Hilbert–Schmidt norm squared of $A$. Thus $H$ is positive trace class on the countable label space with a nonnegative kernel, and its nonzero spectrum with multiplicity is the one of $Q$.

Marks at step starts separated by $k$ ticks, with $k,N-k\ge2$, have short-ring density with respect to $\nu\otimes\nu$
$$
        \frac{H^k(\ell,\ell')H^{N-k}(\ell,\ell')}{z(N)} .        \tag{8}
$$
Here $k=m-1$ for §1. Against any product law on the labels take its two marginal square roots $u,v$ relative to $\nu$. The unnormalized affinity numerator is at most
$$
   \sqrt{\langle u,H^k v\rangle\langle u,H^{N-k}v\rangle}\le1
$$
by Cauchy–Schwarz and (7). For exactly opposite steps the pointwise square root of (8) is $H^m/\sqrt{z(N)}$. The proof of the ceiling does not require exactly opposite steps.

## 4. Obtaining the counts from finitely many uniform observations

Make a queue of the observed signs for each positive coordinate. Draw the complete proposal schedule and the two random pairs of basis indices for each proposal independently of these queues. The requested slots do not depend on any answers. If the requests fit, take each requested answer from the head of its queue and remove it. Otherwise output the all-zero array. This is one randomized map on the measured list for every law.

For a fixed raw coordinate the request count $R$ has a Poisson law. Its mean is $2048b/4$ for a spatial coordinate, and six times that for a time coordinate. Each proposal uses a given link at most once and the individual requested coordinate is uniform by (4). Different coordinates need not have independent request counts. The available count $C$ for this coordinate is independent of $R$ and binomial of mean $u\ge D$. In particular $\mathbb E R\le3072b\le3u/4$. Hence
$$
       \Pr(R>C)\le\mathbb E(8/7)^{R-C}
           \le \exp\left(\frac{\mathbb E R}{7}-\frac u8\right)
           \le e^{-u/56}\le N^{-18}.                              \tag{9}
$$
For the binomial factor use $1-x\le e^{-x}$. Union over $28S=224 N^3$ slots proves the failure bound $\epsilon$ for one step. More generally (9) works with any additional independently chosen indices so long as the count is binomial with the required mean, or a sum of independent Bernoulli variables with that mean.

Extend each queue with unused independent answers in the coupling only. Given the field and design this gives exactly the unlimited experiment in §3. The probability of a mismatch on either list is at most $2\epsilon$ uniformly in the field. This does not assume that the proposal process given success still has a Poisson law.

Pass $p,q$ through the two separate randomized maps. Affinity can only increase by Cauchy–Schwarz and the image of $q$ remains a product. Restoring the ideal law on the $p$ side changes affinity by at most $\sqrt{2\cdot2\epsilon}$ from the $L^2$ distance of the density square roots. Apply (8) to get (2). The map uses just the measured indices, signs, geometry, coefficient and private randomness.

## 5. What can be removed at the upper endpoint

Use any two observation channels restricted to $[0,w]$ and $[m-w,m]$, with $w\le N/16$, and independent private randomness and designs between lists. Include the designs in the observations. Let $p,r,v$ have the meanings in §1 at this width. Write $\mathcal C_{\rm full}$ for the cost using all the slab fields. By data processing and [the two-period calculation](WILSON_VARIATIONAL_SIGN_TEST.md#4-why-the-longer-period-choice-is-accurate),
$$
  -2\log\mathcal A(p,v)\le \mathcal C
        \le \mathcal C_{\rm full}
        \le Y(N)+E_w,\qquad
  E_w=\left(\frac{16w}{N}+\frac{2N}{L}\right)Y(N/4).                \tag{10}
$$
Indeed Jensen under $r$ gives the first bound. In the long ring, putting $H_j^{\rm log}=\mathbb E_L\log Q^j(X_0,X_j)$, the two remaining differences after the $Y(L)$ cancellation are $H_{m-2w}^{\rm log}-H_m^{\rm log}$ and $2(H_{L-m}^{\rm log}-H_{L-w}^{\rm log})$. The first uses at most $2w$ differences of size at most $8Y(N/4)/N$, the second at most $2m$ of size at most $2Y(N/4)/L$, by the bridge monotonicity argument there. This proves (3) at $w=1$.

Let $\mathcal C_{\rm step}$ denote the cost using (1) on any one step in each slab. The spacing of their starts is between $m-2w+1$ and $m-1$, so (2) is still valid. For any record containing these step answers and any additional measurements of the two slabs with independent private channels, including reusing the field for arbitrarily many more trials, we have
$$
 \boxed{\displaystyle
   0\le\mathcal C_{\rm more}-\mathcal C_{\rm step}
       \le E_w+2\log\left(1+2\sqrt{z(N)\epsilon}\right).}           \tag{11}
$$
Use (2) and (10) to lower bound $\mathcal C_{\rm step}$ and the full fields to upper bound the extension. The difference on the left is the expected sum of the two conditional divergences over **all the added trials** on genuine long-ring histories. For independent private channels the full product comparison uses one independent long field per slab and the same channel as under the other priors. No extra oracle is being supplied to the forecasts.

Under $Y(N/4)=O(1)$, $w=o(N)$ this is $o(1)$. For the exact bounded loss $B=1-\mathcal A(p,v)$,
$$
  B_{\rm step}=1-z(N)^{-1/2}+O(E_w+\sqrt\epsilon),\qquad
  0\le B_{\rm more}-B_{\rm step}\le 2\sqrt\epsilon+E_w/2 .          \tag{12}
$$
This follows from (2), (10) and $1-e^{-x}\le x$. The increment is the loss of the suffix **weighted by the earlier product of affinities** in the generated history. A bound on this increment alone would not control the unweighted suffix on histories where that product is tiny.

### The original uniform slabs

For the original lists with $w=2\lceil128\log N\rceil$ use $d_s=4S(4w+3)$. Keep their uniform designs unchanged. After
$$
                          n_{\rm unif}=\lceil d_s D\rceil            \tag{13}
$$
trials per slab, just the queues from one fixed interior step have the same individual supply bound (9). Every other answer can be ignored for (2). Thus (11)–(12) hold with the records at (13) in place of the step records, for all their extensions. They also bound the total contribution from the other steps if the queues from the chosen step are revealed first with all designs retained. The random lengths and the design together are harmless since all designs are independent of the fields.

The uniform count (13) still has order $N^3(\log N)^2$. To save the factor $\log N$ in the **total** count one directs the new measurements to the chosen steps. Alternatively keep any earlier genuine sparse prefix of both uniform slabs, then append the $n$ directed trials per list. This gives (11)–(12) for that whole procedure since it contains the directed subrecord. In particular the original Gaussian comparison for the early prefix can be kept exactly as stated. The later predictions then use this prefix and the new locations. The two orderings or designs need not have the same conditional predictions.

## 6. The remaining loss on the shorter interval

Interleave the one-step lists in rounds. At each trial use the short forecast from the whole prefix, the long forecast from its own list only, and the rule proportional to the geometric mean of the two binary probability vectors. Call the resulting history law $J$ and the binary affinities $a_t$. For any $0\le j\le n$,
$$
 \begin{aligned}
  1-\mathcal A(p,v)
       &=1-\mathcal A(p_j,v_j)+
         \mathbb E_J\left[\left(\prod_{t\le2j}a_t\right)
                        \left(1-\prod_{2j<t\le2n} a_t\right)\right]\\
       &\le 1-\mathcal A(p_j,v_j)+B_{j,n},\qquad
           B_{j,n}=\mathbb E_J\left[1-\prod_{2j<t\le2n}a_t\right].
 \end{aligned}                                                     \tag{14}
$$
This uses the prefix identity from [the variational test](WILSON_VARIATIONAL_SIGN_TEST.md#2-pointwise-comparison-along-the-generated-history). Its first term is $o(1)$ for $j=o(S^{3/4}\sqrt{1+b})$ at $b\asymp\log N$ by the spanning-tree proof in §6 there. The one-step graph has $2S$ vertices, $7S$ positive links, bounded degree and all of its short contractible loops can be filled in the ambient Wilson lattice. No earlier trace bound is needed at this shorter prefix.

### Keeping the larger sparse prefix on a single step

Under the extra hypotheses of [the six-link calculation](WILSON_SIX_LINK_LABELS.md#1-the-claim-and-its-scope), take $32\mid N$ and now use
$$
            j=\lfloor S^{7/8}\rfloor,\qquad K=S(j/S)^6 .
$$
The same formula [for the Gaussian mixtures (14)](WILSON_SIX_LINK_LABELS.md#8-the-early-loss-without-a-concentration-hypothesis) holds for the one-step prefix, with the **new** rates
$$
       (c_1,c_2,c_3)=\frac{(15,60,20)}{4\cdot7^6},\qquad
         I_i=\frac{c_i}{2^{32}-1}.                                 \tag{15}
$$
For clarity, denote by $\mathsf P,\mathsf V$ the laws of two independent Gaussian noises of covariance $\operatorname{diag}(1/I_i)$ added respectively to two copies of a common short vector $\sqrt K\,X$, or to two independent long vectors $\sqrt K\,Y,\sqrt K\,Y'$. The vectors before scaling are the three spatial averages of six-link half-traces on one cut of [§7 there](WILSON_SIX_LINK_LABELS.md#7-a-single-spatial-slice-and-a-quantitative-restriction-on-failure).

Here are the changes needed in that proof.

* The graph and the moment bounds through seven trials are unchanged. For the component counts use $S$ as size parameter. Two independent prescribed connected components have the same spanning-tree upper bounds with that substitution. The larger-component divergence starts at $O(S(j/S)^8/b^2)$. For random placement, fix **all** the time positions of the current component and translate only in space. At least $S-O(j)$ translations survive, since the number of conflicting vertices per other trial is bounded. The earlier responses and the good event are independent of this move as before.
* There are $O(S)$ designated roots, even after a fixed enlargement, and the line and transfer comparisons use only the ambient rectangle. With $R=\lfloor S^{1/4} b^{1/2}\rfloor$, $a=b^{1/4}$ the sum in the good event is bounded by $Ca S/R$ with probability tending to one, by the same box comparisons. The square and six-cycle charges in (5)–(6) there use $S$ in place of $V$ throughout. They remain $o(1)$, including $O(b^{-1})$ for the quadratic square term and $O(b^{-1/4})$ for the line averaging term. Quantize at mesh $1/S$. The condition $K/N\to0$ still permits the replacement by the one-cut vectors.
* Count rooted words by their time span in ticks. For rectangles, the ordered long and short axes have respectively $6,3,3$ choices for spans $0,1,2$, with twelve words per choice including the possible starts and reversals. In the three-axis shapes exactly one of the four axis triples is purely spatial, and every other triple has span one. Thus the counts at spans $0,1,2$ are $(72,36,36)$, $(144,432,0)$ and $(48,144,0)$. A span-zero word has two time placements and a span-one word has one. Divide by twelve to get $15,60,20$ unoriented cycles per spatial site. Each is informative with probability $(j)_6(7S)^{-6}(1-d_e/(7S))^{j-6}/4$ where $d_e$ counts its incident links within the step. All $d_e$ are bounded. Overlapping neighborhoods give only $O(K)$ in the second moment estimate. Hence the count ratios tend to (15). The seven-trial plug-in error still costs $O(S(j/S)^7/K)=o(1)$, so the count and Gaussian simulations work in both directions.

Consequently $1-\mathcal A(p_j,v_j)=1-\mathcal A(\mathsf P,\mathsf V)+o(1)$. No concentration of the three averages is required for this equality. The remaining sufficient bound becomes
$$
 \boxed{\displaystyle
    \limsup_{\rm mesh}
      [1-\mathcal A(\mathsf P,\mathsf V)+B_{j,n}]\le0.04082.}       \tag{16}
$$
Here the charged interval for the new experiment is from order $N^{21/8}$ to order $N^3\log N$. The former $V^{7/8}$ prefix of the thick slabs instead reaches order $N^{21/8}(\log N)^{7/8}$ and is available in the hybrid design of §5 using the **original** Gaussian rates.

Even without the sparse hypotheses, a direct upper limit $0.04082$ for $1-\mathcal A(p,v)$ on the two single steps would suffice by (2). With the uniform common-coefficient and reconstruction assumptions of [the conditional mass implication](WILSON_PAIRED_SLAB_INFORMATION.md#6-the-conditional-mass-implication), either test yields selected mass at least $0.01645/P$. The calculation uses $(1-0.04082)^2(1+0.08698)>1$ and the half-shift argument there. The value of (16) for Wilson remains open. The simulation controls the loss **after** the new terminal record, and supplies no construction of a nontrivial continuum theory.

## 7. Verification

```sh
OPENBLAS_NUM_THREADS=1 VECLIB_MAXIMUM_THREADS=1 python3 -B -W error scripts/check_wilson_one_step_sign_record.py | diff -u data/wilson_one_step_sign_record.json -
OPENBLAS_NUM_THREADS=1 VECLIB_MAXIMUM_THREADS=1 python3 -B -W error scripts/check_wilson_one_step_sign_record.py --lean
```

The checks include 10,240 four-sign cases, 80 intensities, 384 projected columns and 25 orbit pairs on the quaternion group of order eight, 114 affinity comparisons, 32 supply comparisons and enumeration of the six-cycle rates. Lean checks 190 named deductions across eleven files, including 22 here. These verify finite steps. The integral identities, asymptotic comparisons and physical hypotheses require separate review.
