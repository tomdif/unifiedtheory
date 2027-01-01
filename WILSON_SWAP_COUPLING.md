# Testing Wilson purity by swapping two opposite cuts

[Explicit finite-size thresholds](WILSON_FINITE_ENTROPY.md#1-statement) · [Asymptotic implication](WILSON_ENTROPY_SEED.md) · [Two-band comparison](WILSON_COARSE_PRESSURE.md) · [Finite checks](scripts/wilson_swap_coupling.py) · [Record](data/wilson_swap_coupling.json)

## 1. What a score certifies

Take the periodic four-dimensional isotropic $SU(2)$ Wilson law on $(n,2n,2n,2n)$ in ticks, even $n\ge4$, with coefficient $b\ge0$ multiplying the sum of real parts of unit plaquette quaternions in the log weight. Use probability Haar and all electric sectors. Let $p$ be the joint density of the two complete spatial link configurations at times $0,n/2$. For any two-record density $q(x,y)$ put
$$
 \begin{aligned}
  S(x,y,x',y')&=(x,y',x',y), & A(f,g)&=\int\sqrt{fg},\\
  F&=q\otimes q, & B(q)&=A(F,F\circ S).
 \end{aligned}
$$
Here the product reference repeats across copies. By [the four-cycle identity](WILSON_COARSE_PRESSURE.md#2-which-comparison-bounds-the-pressure-from-above),
$$
       B(p)=\mathcal P_n=
       \frac{Z(2n,2n,2n,2n)}{Z(n,2n,2n,2n)^2}.                     \tag{1}
$$
In fact the pointwise square root of $p$ is the transfer kernel at time $n/2$ divided by its Hilbert–Schmidt norm. The four factors in the affinity compose around the doubled ring.

We give a bounded score from finite batches of **forward samples** whose expected value is a lower bound converging to (1) at fixed lattice size. The direct construction in §3 uses one sweep on each cut of an equilibrium Wilson ring. It requires neither a blocking theorem nor the marginal likelihood of any cut. Section 4 gives coupling bounds and §5 a separate test combining a mutual information upper bound with one sign. No smallness assumption is proved here for the actual sequence of Wilson integrals.

One can also take $q$ to be the joint law of two sampled bands. Suppose there are separate channels on its two records which produce a joint density $p'$ with $\|p'-p\|_1\le\varepsilon\le2$. In the direct construction take $q=p$ and $\varepsilon=0$. For any $0\le B\le B(q)$,
$$
       \boxed{\sqrt{1-\mathcal P_n}\le \sqrt{1-B}+2\sqrt\varepsilon.}       \tag{2}
$$
Indeed the product of the four decoding channels commutes with $S$, so affinity increases by Cauchy–Schwarz and $B(p')\ge B(q)$. For $d(f,g)=\|\sqrt f-\sqrt g\|_2=\sqrt{2(1-A(f,g))}$,
$$
 d(p^{\otimes2},(p')^{\otimes2})^2=2(1-A(p,p')^2)\le 2\varepsilon
$$
by the pointwise square-root inequality. Use the triangle inequality at both ends of the swap. All comparisons work in a common dominating product reference. At target $\tau=0.9369$ the sufficient score condition is
$$
              \sqrt{1-B}+2\sqrt\varepsilon\le\sqrt{1-\tau}.          \tag{3}
$$
The [entropy argument](WILSON_ENTROPY_SEED.md) provides $\gamma(L)\ge 1/(60n)$ for $L\ge2n$ at sufficiently large $n$ under (3). A uniform physical conclusion also requires $n$ bounded in physical units along refinement and the reconstruction hypotheses there. A test at one fixed cutoff cannot certify that limit.

## 2. Two batches give a convergent lower bound

Suppose a latent input $Z\sim\nu$ gives a normalized output density $k_Z(x,y)$, with $q=\mathbb E k_Z$. We need to draw inputs and conditional outputs and evaluate $k_Z$ at specified outputs. No density for $\nu$ is required. Use two independent batches of $M$ independent inputs each. Form
$$
   q_M=\frac1M\sum_{i=1}^M k_{Z_i},\qquad
   r_M=\frac1M\sum_{i=1}^M k_{Z'_i},\qquad
   F_M=q_M\otimes r_M,\qquad G_M=F_M\circ S .
$$
Draw one output from each batch by choosing an index uniformly and using its conditional law, independently. Swap the second records with probability $1/2$. On the resulting quadruple $W$ return
$$
              U_M=\frac{2\sqrt{F_M(W)G_M(W)}}{F_M(W)+G_M(W)}\in[0,1] .     \tag{4}
$$
Set the score to zero on the null set with zero denominator. The four mixture evaluations cost $4M$ conditional density evaluations. Conditional on the batches the mean score is $A(F_M,G_M)$. By independence $\mathbb E F_M=F$, and joint concavity of affinity gives
$$
  \mathbb E U_M\le B(q),\qquad \mathbb E U_M\le\mathbb E U_{M+1}.            \tag{5}
$$
For the second inequality delete one independent uniform index from each larger batch. The conditional means of both products are the larger-batch products. Apply concavity again. Reusing a single empirical law in both factors would generally introduce a diagonal bias.

Put $J=\int\mathbb E[k_Z^2]/q$ with the integrand zero where $q=0$. If the reference is probability and $k_Z\le H$ a.s., then $1\le J\le H$. We have
$$
                0\le B(q)-\mathbb E U_M
                     \le 2\sqrt{2(J-1)/M}.                           \tag{6}
$$
Indeed $\mathbb E d(q_M,q)^2\le\mathbb E\int(q_M-q)^2/q=(J-1)/M$. By multiplication of affinities, the squared distance of products is at most the sum of the two squared distances. The affinity changes by at most $d(F_M,F)+d(G_M,F\circ S)$ by Cauchy–Schwarz, proving (6). Its dimension dependence matters.

For $R$ **independent repetitions of the whole experiment**, a one-sided lower confidence bound at error probability $\alpha$ is
$$
         B=\max\left\{0,\ \overline U_M-\sqrt{\log(1/\alpha)/(2R)}\right\}
$$
by Hoeffding's inequality. This statement concerns a preselected experiment with exact independent draws and exact or downward-bounded scores. Reusing one batch for many output draws does not supply these repetitions. Independent draws from a common approximate input law within total variation $\eta$ of $\nu$ can instead be treated as defining a different $q$, with $\varepsilon$ in (2) increased by at most $2\eta$ by contraction. An unassessed Markov chain run supplies no such error guarantee. A confidence bound is distinct from a deterministic proof of the required population inequality.

## 3. Two Wilson implementations

Identify $SU(2)$ with unit quaternions in $\mathbb R^4$. Write
$$
    Z_1(t)=\int_{S^3}e^{t u_1}\,du,\qquad
    k_h(u)=\frac{e^{h\cdot u}}{Z_1(|h|)},\qquad
    H_1(t)=e^t/Z_1(t).
$$
The last function is nondecreasing on $t\ge0$ since $(\log Z_1)'\le1$.

**Complete cuts.** The input $Z$ is an equilibrium draw of the whole Wilson ring. In a fixed order replace each spatial link on the first cut once by its full one-link conditional, then do the same in the same spatial order on the second cut. No plaquette meets both active cuts. For each link the six incident plaquettes contribute $h\cdot u$ plus constants as functions of the new quaternion $u$, with $h$ the sum of six staples times $b$ and $|h|\le6b$. This follows by cyclic permutation, conjugating an entire plaquette if necessary, and $\operatorname{Re}(u v^{-1})=u\cdot v$. Every step preserves the joint Wilson law by conditional expectation. Thus the output pair has law $p$.

For a proposed output, multiply the $k_h$ along this order. Compute each staple from earlier **proposed** links and all remaining old links in $Z$. Each replaced link is retained as output, so there are no hidden updates to integrate out. In particular computation of the swapped density uses the swapped proposals in the prefixes. The fields $h$ need not be independent. For $d=6(2n)^3$ output links across both cuts of one ring,
$$
                           H=H_1(6b)^d                                      \tag{7}
$$
works in (6). At finite volume exact equilibrium draws exist, for instance by product Haar rejection with acceptance $\exp[-b\sum_f(1-\operatorname{Re}U_f)]$ over all plaquettes $f$. The acceptance is positive but can be very small. One sweep preserves equilibrium and does not produce it from arbitrary initial data. Even given equilibrium samples, (7) is an exponential worst-case bound at fixed $b>0$.

**Sampled bands.** Under the [actual last step D71](../yang_mills_mass_gap/circle/plaquette_gap_20261211/physical/thermo/pins.md#3-a-posterior-at-one-link), take $Z$ to be the complete predictions on the two observed lists immediately before the independent last link draws. Generate the predictions from the original Wilson box, using the prescribed shared tags and preceding draws. With $a=\beta_{h+1}\kappa_{h+1}\ge0$ at this step and $d$ links across both lists,
$$
                k_Z(w)=\prod_{e=1}^d k_{a Z_e}(w_e),\qquad H=H_1(a)^d.
$$
The predictions can be arbitrarily dependent. To deduce a **fine** lower bound one still needs the inverse estimate of §1, for example [the separate reconstruction channels and (10)](WILSON_COARSE_PRESSURE.md#4-obtaining-the-two-channels-on-the-actual-histories). That application needs the posterior hypotheses on this exact rectangle, at this same coefficient, with the indicated calendar, divisibility, buffers and limits. If those estimates do not apply, (5) tests only the observed law. An independently tuned coarse torus has no automatic identification with the prediction law.

## 4. Couplings of inputs also suffice

Let $z=(z_1,z_2)$ be the two independent latent inputs for two replicas, with law $\nu^{\otimes2}$, and $L_z=k_{z_1}\otimes k_{z_2}$. For any coupling of $z,w$ both with this same pair law,
$$
                 B(q)\ \ge\ \mathbb E A(L_z,L_w\circ S).                  \tag{8}
$$
This is joint concavity once more. In a finite batch of iid pairs one may match the rows by a data-dependent permutation and average the right-hand scores. A uniform row before and after permutation has the required marginals after averaging over the batch. The lower bound is on the expectation of that average.

For the independent final noises in §3, $L_w\circ S=L_{S w}$. For one link with predictions $u,v$, the affinity is exactly $Z_1(a|u+v|/2)/Z_1(a)$. With $g(x)=\log Z_1(2\sqrt x)$ we have
$$
   e^{g(x)}=\sum_{j\ge0}\frac{x^j}{j!(j+1)!},\qquad
   g'(x)=\mathbb E_x\frac{1}{j+2}.
$$
The series follows by integrating the exponential against the first-coordinate law $(2/\pi)\sqrt{1-u_1^2}\,du_1$ on $[-1,1]$ using the beta integral. The expectation uses the normalized series weights. Its derivative for $x>0$ is the covariance with $j$ divided by $x$, hence nonpositive. Thus $g$ is concave, $g(0)=0$ and $g'\le1/2$. Because $|u+v|^2/4=1-|u-v|^2/4$, the one-link log affinity is at least $-(\log Z_1(a))|u-v|^2/4$. Multiplying, then using Jensen in (8), gives
$$
       B(q)\ge \exp\left[-\frac{\log Z_1(a)}4
           W_2^2(\nu^{\otimes2},S_*\nu^{\otimes2})\right].                  \tag{9}
$$
Here $W_2^2$ minimizes the expected **sum** of squared chord distances over all output links of both replicas. No per-link normalization is present. At zero recovery error the product of $\log Z_1(a)$ with that transport cost need only be at most $-4\log\tau>0.26071$.

For the adaptive sweeps, $\Phi(h)=\log Z_1(|h|)=g(|h|^2/4)$ has
$$
       \nabla^2\Phi=\tfrac12g'I+\tfrac14g''hh^\top\preceq I/4 .
$$
Consequently
$$
       A(k_h,k_{h'})=e^{\Phi((h+h')/2)-(\Phi(h)+\Phi(h'))/2}
                             \ge e^{-|h-h'|^2/32}.                         \tag{10}
$$
A direct use of (8) can integrate over a third sweep. Order the four proposed cut blocks identically in both likelihoods, which is valid since the two active cuts have no common plaquette. For each link compute $h,h'$ with the shared proposed prefix, using the old rings $z,w$ respectively and exchanging the source replicas for the second cut in $w$. The normalized geometric mean of the two conditional densities is $k_{(h+h')/2}$. Therefore the conditional affinity in (8) is the expectation, under the sweep with these midpoint fields, of the product of the exact factors in (10).

A bound using only old fields is also possible. Let $D_e(z,w)$ sum the chord differences between corresponding **old** links of the two source configurations in the six staples at step $e$, with multiplicity. Omit already proposed links and use the same exchange of source replicas. Each staple difference is at most the sum of its three link differences by invariance of chord length under quaternion multiplication and inversion. Hence $|h-h'|\le bD_e(z,w)$ uniformly in the shared prefix. Equations (8) and (10) with Jensen give the direct sufficient estimate
$$
               \mathcal P_n\ge
               \exp\left[-\frac{b^2}{32}\,\mathbb E\sum_e D_e(z,w)^2\right].       \tag{11}
$$
The sum runs over both cuts of both replicas. This estimate can lose much more than the mixture test (4). Finding a coupling with small total cost is itself a nontrivial problem.

## 5. A mutual information budget and a fair sign

Write $Q=q_X\otimes q_Y$ and suppose $I=\mathrm{KL}(q\|Q)\le I_0$ in nats. We have
$$
           B(q)\ge A(q,Q)^4\ge e^{-2I_0}.                                 \tag{12}
$$
Indeed $B(q)$ is the fourth power of the Schatten 4-norm of the pointwise square-root kernel. Its operator norm is at least the matrix element against the two unit marginal square roots. Jensen gives the second inequality. A coarse measurement can sharpen this particular use of Jensen.

For any finite partition of the pair of records let $p_j,q_j$ be the probabilities under $q,Q$, omitting cells with $p_j=0$. Put $c_j=\log(p_j/q_j)$. With $L_j=\mathbb E_q[\log(dq/dQ)\mid j]$, conditional relative entropy gives $L_j\ge c_j$, and $\sum p_j L_j\le I_0$. Conditional Jensen gives $A(q,Q)\ge\sum p_j e^{-L_j/2}$, also when $Q$ has mass outside the support of $q$. Choose $\lambda$ so that $\sum p_j\max(c_j,\lambda)=I_0$. Then
$$
             A(q,Q)\ge \sum_j p_j\exp[-\max(c_j,\lambda)/2].               \tag{13}
$$
Indeed the right-hand choice minimizes the sum under these constraints. Take tangents of $e^{-x/2}$ at $\max(c_j,\lambda)$. Where $c_j>\lambda$ the displacement is nonnegative and the tangent slope is at least the common slope at $\lambda$. The weighted sum of displacements is nonpositive and the common slope is negative. This proves (13), strictly improving the Jensen bound if any retained $c_j>I_0$.

In particular consider one fair sign on each cut and let $s$ be their agreement probability. Under $Q$ agreement has probability $1/2$. On the ordinary Wilson cuts one example is the sign of the real trace of a straight loop winding once around a chosen spatial direction. Multiplying that direction's links across one periodic seam at all times by $-1$ preserves every plaquette and flips the loop sign. The zero-trace event has probability zero by absolute continuity. For sampled records fairness must be checked or imposed separately.

For $I_0=0.04$ and $s\ge0.6$, $\log(2s)>I_0$ and $s<1$ by the information budget. The two-cell version of (13) gives
$$
       A(q,Q)\ge \sqrt{s/2}+(1-s)\exp\left[-\frac{I_0-s\log(2s)}{2(1-s)}\right].
$$
This increases in $s$ in the stated range. Writing $m=(I_0-s\log(2s))/(1-s)$ and $d=\log(2s)-m>0$, its derivative is $e^{-m/2}(e^{-d/2}+d-1)/2>0$. Evaluating at $0.6$ gives $B(q)>0.93739887$, sufficient in (3) even with $\varepsilon\le 2.4\cdot10^{-7}$. For a rational check of the lower bound use $0.5477225575<\sqrt{0.3}$, the first 12 alternating terms for $\log(1+1/5)$ in $-m/2=\tfrac34\log(6/5)-1/20$, then the exponential series through degree six. The full information **upper** bound is essential here. A sign alone only supplies a lower bound on information by data processing.

## 6. Scope of the checks

Run `python3 scripts/wilson_swap_coupling.py` for the [stored output](data/wilson_swap_coupling.json). The checks enumerate finite mixtures, compare the swap score and affinity, test the one-link inequalities and the staple conventions, and evaluate the numerical thresholds. They do not estimate the Wilson purity, verify posterior hypotheses, or certify that any of these sufficient conditions holds along refinement.
