# Information remaining after logarithmically many alternating cut updates

30 December 2026 (New York) · Conditional argument for review · [Progress](WILSON_MASS_GAP_PROGRESS.md) · [Binary observations](WILSON_LOG_TIME_MEMORY.md) · [Cut sweeps](WILSON_TEMPORAL_HEAT_SWEEP.md) · [Free scalar test](WILSON_GAUSSIAN_CUT_MEMORY.md) · [Counting alternative](WILSON_INVARIANT_SLOW_COUNT.md#6-a-version-on-alternating-cuts)

## 1. A scalar target on the unmodified four-cube

Take the ordinary Wilson four-cube of physical side $P$, $d$ ticks per physical unit. Choose a fixed positive integer $a$ with $P$ a multiple of $2a$ and $4\mid Pd$ on the family in question. One may take $a=1$ for the sufficiency statement. When choosing a larger spacing for the baseline bound below one must have the reconstruction on those same periods. Use the one-reference pressure and cell continuation assumptions of [the sign estimate](WILSON_INTERIOR_SIGNS.md#1-a-prediction-cost), and the transfer, sampling and reconstruction hypotheses of [the local-to-selected theorem](WILSON_LOCAL_TO_SELECTED.md#1-statement). Always take the mesh upper limit first.

Use the full spatial cuts at times $0,a,2a,\ldots,P-a$. Write $X$ for all the even cuts, $Y$ for all the odd cuts. Start at the true marginal $X_0$. In one sweep draw $Y$ given $X_j$, then $X_{j+1}$ given this $Y$, independently of the earlier states conditional on the indicated inputs. Each conditional draw is a product of [two-sided bridges](WILSON_TEMPORAL_HEAT_SWEEP.md#1-the-test). Define
$$
          I_j=I(X_0;X_j),\qquad m=\lceil c\log P\rceil,\quad c>0 .
$$
These are finite for $j\ge1$ at every cutoff since the cut densities are continuous and strictly positive. $I_j$ is in nats. For some fixed $\beta>0$ assume the following **open** bound.
$$
              \limsup_{d\to\infty} I_m
                              \le P^{4-\beta+o(1)} .                \tag{1}
$$
Then the proposed selected gap is
$$
          \boxed{\displaystyle
             m_{\rm selected}\ge
                     \frac1a\operatorname{arcosh}\exp(\beta/(4c)).} \tag{2}
$$
In particular, no hypothesis about the acceleration of single-link heat with $d$ is used. The sweep is an exact stationary operation on an auxiliary list of physical cuts of the original field. No estimate for a separately tuned marginal action is assumed.

**Further result.** The [three-slice argument](WILSON_THREE_SLICE_ENTROPY.md#1-a-static-inequality-with-a-spatial-error-allowance) proves (1) from a fixed positive power saving on a static conditional information inequality. Its [fixed-sweep passage](WILSON_THREE_SLICE_ENTROPY.md#4-from-a-vanishing-spatial-density-to-a-positive-energy) gives a mass implication even without a rate on the vanishing spatial error density. The static inequality remains unproved for the weak-coupling Wilson trajectory.

## 2. The baseline and the missing loss of information

Write $Q$ for the spatial transfer in Perron units, $z(s)=\operatorname{Tr}Q^s$, $h=ad$ and $n=P/a$. Use the Haar reference on each cut. The joint density of all $n$ cuts is the cyclic product of $Q^h(x_i,x_{i+1})$ divided by $z(nh)$. The positive kernel inequality
$$
             |Q^h(x,y)|\le\sqrt{Q^h(x,x)Q^h(y,y)}
$$
follows from the Gram representation of the positive transfer power. Compare the joint law to the product of the probability densities $Q^h(x_i,x_i)/z(h)$. Its likelihood ratio is at most $z(h)^n/z(nh)$. The relative entropy to this product dominates $I(X;Y)$ by the chain rule, and $z(nh)\ge1$. Data processing yields
$$
                 I_j\le I(X;Y)\le n\log z(h)-\log z(nh)
                                     \le (P/a)\log z(h)\quad(j\ge1).
                                                                    \tag{3}
$$
For $a$ at or above the fixed reference length for the [rectangular pressure estimate](WILSON_TIME_EXTERIOR.md#2-one-common-observer-for-order-r-time-layers), $\limsup_d\log z(ad)\le C_a P^3$. Thus the available bound is $O_a(P^4)$ independently of the refinement. This use of the short clock is separate from (1). When that clock is not covered, no such uniform baseline is inferred here.

There is an exact way to express the additional contraction that would suffice. For $I_j>0$ put
$$
         r_j=\frac{I(X_0;X_j\mid X_{j+1})}{I_j}
                               =1-\frac{I_{j+1}}{I_j} .
$$
The identity uses the Markov property. If $I_j=0$ all later terms are zero. Under the baseline in (3), a lower bound $\sum_{j=1}^{m-1}r_j\ge(\beta-o(1))\log P$ through refinement suffices for (1), since $1-r\le e^{-r}$. The exact threshold uses the accumulated sum of $-\log(1-r_j)$ against $\log I_1-(4-\beta)\log P$. This tests only the laws starting from the actual stationary pair. The positive average loss is not obtained from the chain rule.

One can bound the **absolute** losses from above. In a stationary extension write $\Delta_j=I_j-I_{j+1}=I(X_{-j};X_0\mid X_1)$. Conditional on $X_1$, the variables $X_0,X_{-j},X_{-j-1}$ still form a Markov chain in that order. Indeed the past before $-j$ is independent of the future given $X_{-j}$. Conditional data processing gives $\Delta_{j+1}\le\Delta_j$. Consequently
$$
         0\le \Delta_j\le \frac1j\sum_{i=1}^j\Delta_i
                  =\frac{I_1-I_{j+1}}j\le\frac{n\log z(h)-\log z(nh)}j .
$$
This forces a small loss per unit volume at the logarithmic clock under the pressure hypothesis. It supplies no lower bound on the fractional loss $\Delta_j/I_j$.

There is also an exact transfer identity. Write $A_i$ for cut $i$ under the cyclic law. Integrating out either parity replaces adjacent pairs of $Q^h$ by $Q^{2h}$. Dividing by the two resulting marginals and using translation invariance gives
$$
 I(X;Y)=\log z(nh)+n\,\mathbb E\!
       \left[\log Q^h(A_0,A_1)-\log Q^{2h}(A_0,A_2)\right] .
$$
The kernels in these logarithms are densities in the **same** reference measure. All indices here are cyclic.

## 3. A bound on rare pairs at every sweep

The pressure budget in (3) also controls unusually large values of the log likelihood. This needs an argument beyond a bound on the entropy. Write $p(x,y)$ for the joint density of $X,Y$ and $\pi,\nu$ for its marginals. Set
$$
       B=n\log z(h)-\log z(nh).
$$
The kernel comparison in §2 gives $p(x,y)\le e^B u(x)v(y)$ for probability densities $u,v$. In the proof below $dx,dy$ are the respective products of Haar measures. Let $k_j(x,x')$ be the $j$-sweep transition density **against the stationary law** $\pi(x')dx'$, and define
$$
     D_j(x)=k_j(x,x),\qquad
     L_j=\log k_j(X_0,X_j).
$$
The random pair in $L_j$ is sampled jointly from the stationary chain. Its mean is $I_j$. At every cutoff, for all $j\ge1$,
$$
 \begin{split}
   I_j &\le \mathbb E_\pi\log D_{2j}
          \le \log\operatorname{Tr}T^{2j},\\
   \mathbb E e^{L_j/2}
          &\le \mathbb E_\pi\sqrt{D_{2j}}
          \le \mathbb E_\pi\sqrt{D_1}\le e^{B/2},\\
   \mathbb P(L_j>B+s)&\le e^{-s/2}\qquad(s\ge0).
 \end{split}                                                       \tag{4}
$$
Here $T$ on the even cuts is the reversible one-sweep operator. Its kernel $k_1$ is a Gram kernel since
$$
      k_1(x,x')=\int
            \frac{p(x,y)p(x',y)}{\pi(x)\pi(x')\nu(y)}\,dy .
$$
In particular $T$ is a positive contraction. If $C$ is conditional expectation from even to odd cuts, then $T=C^*C$ and $k_j$ is the Gram kernel of the vectors $(CC^*)^{(j-1)/2}[p(x,\cdot)/(\pi(x)\nu(\cdot))]$ in $L^2(\nu)$. Thus $D_j$ decreases with $j$ and is at least one by the constant component. By reversibility,
$$
        \mathbb E[e^{L_j}\mid X_0=x]
             =\int k_j(x,x')^2\pi(x')\,dx'=D_{2j}(x).
$$
This explains the doubled time. Conditional Jensen gives the first inequalities in the first two lines of (4). The integral of $D_{2j}$ is the squared Hilbert–Schmidt norm of $T^j$, giving the trace bound. To bound the square root at one sweep, use $p\le e^B uv$ on only one copy of the density, followed by Cauchy–Schwarz in $x$.
$$
 \begin{split}
  \int\pi(x)\sqrt{D_1(x)}\,dx
   &=\int\left(\int \frac{p(x,y)^2}{\nu(y)}\,dy\right)^{1/2} dx\\
   &\le e^{B/2}
     \left(\int u(x)\,dx\right)^{1/2}
     \left(\iint v(y)\frac{p(x,y)}{\nu(y)}\,dy\,dx\right)^{1/2}
    =e^{B/2}.
 \end{split}
$$
This requires no mesh-uniform lower bound on either marginal density. Markov's inequality completes (4). The same upper tail bound holds for $\log D_j(X_0)$.

**A test allowing exceptional pairs.** For $H,s\ge0$ split the positive part of $L_m$ at $H$ and $B+s$. Integrating (4) gives
$$
       I_m\le H+(B+s-H)_+\,\mathbb P(L_m>H)+2e^{-s/2}.              \tag{5}
$$
Suppose the baseline pressure hypothesis gives $B=O_a(P^4)$ in mesh upper limit. For any fixed $\eta,\gamma>0$, a sufficient **open** estimate is
$$
 \limsup_d\mathbb P\{ L_m>P^{4-\eta}\}
                          \le P^{-\gamma+o(1)} .
$$
Use $s$ a sufficiently large constant times $\log P$ in (5). This gives (1) with $\beta=\min(\eta,\gamma)$. It also suffices to test $\log D_{2m}(X_0)$ with the same threshold and probability bound, by (4) and its upper tail. Checking the diagonal uses only a single equilibrium configuration. There is no assumption on the maximum likelihood ratio over configurations.

Conversely, $\mathbb E(-L_m)_+\le1/e$ by integrating $-r\log r$ on $0<r<1$ against the product law, with $r=k_m$. If (1) holds, then the displayed probability estimate holds with any $0<\eta<\min(\beta,4)$ and $\gamma=\min(\beta,4)-\eta$, by Markov's inequality on the positive part. Thus under the pressure bound, **existence** of a positive power saving in (1) is equivalent to existence of positive powers in this pair test. The diagonal version is only sufficient. The tail estimate proved in (4) begins at $B$, which can still have order $P^4$.

## 4. Detecting an arbitrarily small power saving

Let $E,O$ denote conditional expectation onto the even and odd records on the full probability space, $T=EOE$. For real $|F|\le1$ supported in a fixed bounded box in positive physical time take $G=2^{-p}(1-\tau_{2a})^p F$ for an integer $p$ to be chosen. Start from a full field $W$ in equilibrium with even cuts $X_0$. Run the sweep independently of $W$ given $X_0$. Since the chain on even cuts is reversible with operator $T$ restricted to that space,
$$
            \mathbb E[G(W)\mid X_j]= T^j G(X_j)
                       \quad(j\ge1),                               \tag{6}
$$
where $T^jG$ is interpreted as the function of even cuts. This uses $T^jE=T^j$. The same identity holds for every translate. The norms agree for translations by multiples of $2a$ in time and arbitrary integer spatial shifts.

Fix any $0<\delta<\min(1/4,\beta/4)$. Take $b=2\lceil P^{1-\delta}/2\rceil$ cells along each axis, of even tick length $l=2\lfloor Pd/(2b)\rfloor$. In each axis use a consecutive inner half of the cells. For each selected cell translate the original support center to within $O_a(1)$ physical units of the fractional location prescribed by the [cell continuation](WILSON_LOCAL_PRESSURE.md#2-a-complex-translation-bound-in-the-chessboard-seminorm), using multiples of $2a$ in time and integer spatial shifts. This placement can be made independently in each cell. The error divided by $P/b$ tends to zero, so the required fractional tolerance holds. There are $M\asymp P^{4-4\delta}$ translates $G_i$.

Generate conditionally independent signs $U_i$ with means $G_i(W)$ before the sweeps, using private coins. The [single-cell sign proof](WILSON_INTERIOR_SIGNS.md#2-product-bound-on-a-fixed-finite-lattice-of-centers) yields, for each subset $J$,
$$
     \limsup_d\left|\mathbb E\prod_{i\in J}G_i\right|
                              \le (C_{a,p}P^{-p\delta})^{|J|}.     \tag{7}
$$
Here is the check for a growing grid. At each fixed $P$ the number of cells and subsets is finite, the occupied rows omit a seam in every axis, and the trimming to $bl$ costs $1+o_{d;P}(1)$. The analytic vector estimate for each mark gives root cost at most
$$
       2^{-p}p!\left(\frac{4a}{\rho P/b}\right)^p
                   \exp(C(1+P^3)/b^4).
$$
The support and all $p$ displacements fit for sufficiently large $P$ at fixed $p,a$. Since $P^3/b^4=O(P^{-1+4\delta})$, the exponential is bounded uniformly. The offsets can be enforced at every cell by the rounding just described, without cumulative rounding of the grid spacing. This uses the single-cell analytic input for each fixed geometry before taking the large-volume limit.

The Walsh coefficient of the sign law relative to independent fair signs on $J$ is the corresponding moment in (7). Jensen and Parseval bound its entropy deficit divided by $M$ by $\log(1+C_{a,p}^2P^{-2p\delta})$ in mesh upper limit. Conditional entropy subadditivity and $\log2-h((1+x)/2)\ge x^2/2$ for the binary entropy $h$ imply
$$
 \begin{split}
 \tfrac12 M\|T^mG\|^2
      &\le M\log2-\mathsf H(U)+I(U;X_m),\\
 \limsup_d\|T^mG\|^2
      &\le C_{a,p}'P^{-2p\delta}
                        +C P^{-\beta+4\delta+o(1)} .                \tag{8}
 \end{split}
$$
The second line uses $U\to X_0\to X_m$ and (1). In particular control of just $I(U;X_m)$ in this experiment would suffice. Choose $p$ finite with $2p\delta>\beta-4\delta$.

## 5. Returning to physical time

The spectral measure of $T$ on $G$ assigns to $[b_0,1]$ mass at most $b_0^{-2m}\|T^mG\|^2$ for every $0<b_0<1$. By (8) the ordered limiting measure is supported on
$$
                   [0,\exp(-(\beta-4\delta)/(2c))].
$$
For precision, apply the bound first with any $b_0$ strictly above the displayed endpoint and use the relatively open set $(b_0,1]$ in weak convergence. The same positive spectral support bound holds on $EG$.

As in [the polynomial argument for alternating projections](WILSON_CUT_MULTIPLICITY.md#4-return-to-the-positive-hamiltonian), take a Chebyshev polynomial of degree $j$ equal to one at one and bounded on that support by $2\exp[-2j\operatorname{arcosh}\exp((\beta-4\delta)/(4c))]$. For time delay $l$ in physical units, $a(2j+6)\le l$, one can insert this polynomial applied to $EG$ in place of $G$ in the reflected pairing. Each conditional projection integrates independent strips, and at most $2j$ alternating projections follow the first even-cut projection. The initial extension of support is at most $2a$ per side and each subsequent extension is at most $a$. With the indicated room, no strip in the integration meets both supports. Each monomial preserves the pairing. The other arc also has room for fixed $l$ at all sufficiently large $P$.

Use the largest such $j$, fixed before the two limits. The reflected measure of $F$ then has no positive energy in any compact band below $a^{-1}\operatorname{arcosh}\exp((\beta-4\delta)/(4c))$ because the multiplier $2^{-2p}(1-e^{-2aE})^{2p}$ is positive on that band. This holds for every sufficiently small fixed $\delta$, with the order $p$ chosen separately each time. No limit uniform in $p$ is needed. Sending $\delta$ down to zero proves (2) by the selected-field passage.

## 6. A finite check

The [two-parity checks](scripts/wilson_cut_memory_density.py) compute the transition probabilities and the actual conditional information drop for small finite records. The [record](data/wilson_cut_memory_density.json) checks the cyclic transfer identity, (3) through (6), the first line of (8) and the information chain rule. It enumerates 8,160 configurations across 24 rings, with 96 conditional losses, 336 predictions and 384 tail tests. These finite models use sign spins. They do not bound the large Wilson cuts or prove (1).

The [free scalar calculation](WILSON_GAUSSIAN_CUT_MEMORY.md) checks the exponent in (2) on a refining Gaussian field. Fixed positive masses are recovered exactly. The same baseline pressure growth admits a mass tending to zero with only logarithmic improvement in information per unit volume.
