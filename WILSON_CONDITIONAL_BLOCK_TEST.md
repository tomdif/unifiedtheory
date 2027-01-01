# Fast conditional blocks can miss a collective mode

27 December 2026 (New York) · Audit and repair for review · [Route B §3.1](mass_gap_swarm_20261221/route_b_affinity/MECHANISM_HUNT2R_CLOVER_FULLLG_HK_WILSON_AND_CUBE390.md) · [Pinned density test](WILSON_CUBE_CHANNELS.md) · [Verification](scripts/wilson_conditional_block_test.py) · [Record](data/wilson_conditional_block_test.json)

## 1. Which operator has a gap?

[CheckMech2R.mh2r_6](mass_gap_swarm_20261221/route_b_affinity/CheckMech2R.lean) is a correct scalar implication given a decomposition of the required spectral weight with **zero** contribution on good fibers. That premise requires justification. For a direct integral of generators holding the fiber label fixed, the nonzero spectrum on each good fiber may indeed start above the threshold. This leaves every function of the label in the null space. For the full generator those functions can carry weight at small **positive** eigenvalues. Even a sum over blocks covering every link can have such modes.

For the [density test (1)–(3)](WILSON_CUBE_CHANNELS.md#1-test-on-the-actual-law), the generator is the sum of the one-link generators on **all links outside the earlier pins**. A bound on that generator on the fibers of exactly those pins would apply. It would have to be applied to the specified readings and summed over the revealed links with all normalization factors. A good Hessian for an additional conditioning on a block exterior or on an intermediate projected field does not give this bound. The second clause of MH2R-3A that explicitly supposes the required full spectral projection estimate avoids this problem if the propagation hypotheses are satisfied. That estimate remains open.

Here is an example showing the distinction with compact links, gauge invariance, bounded densities, averaged locality, exponential rarity of bad blocks and a positive fraction of links in each update. It is a test of the inference. The law is a mixture with a global sign and differs from the pure Wilson law.

## 2. A positive gauge law

Take side $P\ge16$ divisible by eight on the four-torus. In every spatial $(1,2)$ plane take the squares based at even values of coordinates 1 and 2. They have disjoint links. There are $N=P^4/4$ such squares and $N/P$ on each time cut. With $\tau=\operatorname{Tr}/2$ put a fair hidden sign $Z=\pm1$ on the whole torus. Conditional on $Z=z$, the density against product Haar is
$$
                \prod_{p=1}^N (1+z\,\tau(U_p)/2).                \tag{1}
$$
Unused links are independent Haar. Conditional on the sign the groups of four links are independent. Integrating any one link of a group erases its factor, so any three alone have exactly product Haar law. All single-link conditional densities are between $1/2$ and $3/2$, including after averaging. The mixture is strictly positive and invariant under lattice gauge transformations.

Let $G_S$ be the conditional mean of $Z$ given the squares in a subset $S$. With $q=31/32$,
$$
            \mathbb E(1-G_S^2)\le q^{|S|}.                         \tag{2}
$$
For likelihoods $a,b$ the integral is that of $2ab/(a+b)\le\sqrt{ab}$. Independence gives the product of the one-square affinities. Each is at most $1-\mathbb E_{\rm Haar}\tau^2/8=q$ by the chord inequality $\sqrt{1-x}\le1-x/2$ and $\mathbb E_{\rm Haar}\tau^2=1/4$.

For a pair of links in **different** groups the conditional maximal correlation given every other link has expectation at most $3q^{N-2}$. Conditional also on the sign the links are independent. The sign-conditioned conditional densities are each at most three times the sign-mixture marginal, so unit $L^2$ readings in the mixture have conditional means bounded by $\sqrt3$. Their covariance comes only from the remaining sign variance, times at most three. Use (2) on the unaffected groups. The distances within a square are bounded. Thus even a volume-independent exponential upper bound on the **averaged** pair coefficients is possible here.

## 3. Good conditional samples cover the links

Divide the squares into 128 equal sets. For each set and each of four side positions allow the links at that position in that set to vary while conditioning on all other links. Include a final block for unused links. These 513 blocks partition the link set. In each of the first 512, $n=N/128$ links vary and the other $N-n$ squares carry all information about the sign given the exterior.

Call a block good when the smaller posterior odds of the sign are at most $\exp(-N/32)$. The failure probability is at most
$$
                   e^{N/64}q^{N-n}\le e^{-N/80}.                  \tag{3}
$$
Indeed, given the actual sign, failure requires the opposite likelihood divided by the true one to exceed $\exp(-N/32)$. Apply Markov's inequality to the square root under the true law. By (2)'s affinity computation its expectation is at most $q^{N-n}$. Even the union over the blocks has probability below $10^{-50}$ at $P=16$, decreasing thereafter.

On a good exterior, after specifying the $n$ remaining variables the smaller component divided by the larger stays below
$$
           e^{-N/32}3^n\le e^{-N/64}=:\delta .
$$
Thus the density ratio to the majority product law lies between $(1+\delta)^{-1}$ and $1+\delta$. In the product law the sum of rate-one one-link heat baths has gap one by variance tensorization. In the mixture the gap is at least $(1+\delta)^{-2}$ by the comparison of variances and conditional Dirichlet forms. Each form is the infimum of a squared error over functions omitting the updated link.

Even the conditional diffusion has a uniform curvature bound. The one-factor potential $-\log(1+z\tau/2)$ on the unit three-sphere has Hessian bounded below by $-I$, since $\operatorname{Hess}\tau=-\tau I$ and the squared-gradient term is nonnegative. This remains true after translation or inversion of a link. Each one-factor gradient has norm at most one. In the mixture the Hessian of the negative log density is the weighted component Hessian minus the covariance of the component gradients. The last operator norm is at most $4n\delta$. Adding Ricci $2I$ leaves a lower bound $(1-4n\delta)I\ge I/2$. Unused links have their ordinary Haar bounds.

## 4. Nevertheless a pinned density reads a slow mode

Order the first four revelations on one selected square. Take $j$ to be its fourth link and $J$ its three predecessors. With $\widehat p$ denoting the other $N-1$ groups, the full one-link conditional density at $j$ is
$$
            f_j(Y)(v)=1+\tfrac12 G_{\widehat p}(Y)
                                \tau(U_p(Y_J,v)).
$$
Contract in the $v$ variable against $2\tau(U_p(Y_J,v))$, of unit Haar norm. This is a contraction to scalar functions of $Y$ commuting with all updates outside $J$ and hence their spectral projections, since its coefficients are pinned. Its output is $G_{\widehat p}/4$.

The generator $L_J$ is the sum of unit-rate one-link heat baths outside $J$. Its only null functions are functions of $Y_J$, since the density is bounded above and below at this finite volume. The output has zero conditional mean on $J$. Also
$$
   \|G_{\widehat p}\|_2^2\ge1-q^{N-1},\qquad
   \langle G_{\widehat p},L_JG_{\widehat p}\rangle
                            \le4(N-1)q^{N-2}.
$$
Only links in the other squares contribute. On omitting one of them approximate $G_{\widehat p}$ by the posterior mean after deleting that entire square. The squared error is at most the mean conditional variance of the sign given those $N-2$ full groups, by the nested projection identity. The true one-link conditional variance is no larger.

Consequently, with $\lambda=P^{-2}$,
$$
 \boxed{\displaystyle
 \|\mathbf1_{(0,\lambda]}(L_J)f_j\|_2^2\ge
      \frac{1-q^{N-1}-4(N-1)P^2q^{N-2}}{16}>\frac1{17}.}          \tag{4}
$$
The subtracted terms inside the numerator sum to less than $10^{-210}$ at $P=16$ and decrease. For the second term this follows by differentiating the log of $(N-1)\sqrt N q^{N-2}$ and using $\log q\le-1/32$. The lower bound persists on increasing the threshold.

For the four-cut test take $F$ to be the posterior mean from the cuts at 0 and $P/4$, and $F'$ its translate by $P/2$. They are bounded, gauge invariant and symmetric in each pair. They have zero mean and are independent given $Z$. Their common conditional mean given $Z$ is $Z\mathbb E F^2$ by projection and symmetry of the prior sign. Thus
$$
                 \operatorname{Cov}(F,F')=(\mathbb E F^2)^2
                         \ge(1-q^{2N/P})^2\longrightarrow1 .
$$
So the conditional estimates also fail to imply a small pair covariance. The example does not make a statement about masslessness of a selected phase. A stationary phase label alone can obstruct this sufficient test.

## 5. A sufficient repair retaining block relaxation

For a partition of the free links with any fixed pins, let $L$ be the single-link generator, $M=\sum_b(I-C_b)$ the generator refreshing whole blocks at rate one, and $C_b$ conditional expectation given the block exterior. Write $E$ for expectation given the pins. Suppose each conditional single-link dynamics inside its block has gap at least $\gamma>0$ outside a bad set of exteriors of probability $\eta_b$. For any bounded $h$,
$$
     \langle h,Mh\rangle\le\gamma^{-1}\langle h,Lh\rangle
                               +\sum_b\eta_b\,\|h\|_\infty^2 .
$$
Integrate the conditional inequalities on the good sets, using the trivial variance bound on the others. This works for Hilbert-valued readings too. A sufficient extra estimate, only needed on $h=e^{-tL}f$, is
$$
       \|h-Eh\|_2^2\le\beta^{-1}\langle h,Mh\rangle
                                     +a\|h\|_\infty^2,\quad \beta>0.
$$
Put $d=a+\sum_b\eta_b/\beta$. Since heat evolution contracts the sup norm, differentiating the squared centered norm gives
$$
 \|e^{-tL} f-E f\|_2^2
   \le e^{-2\gamma\beta t}\|f-E f\|_2^2+d\|f\|_\infty^2.
$$
For $0<d<1$, choose $2\gamma\beta t=\log(1/d)$. The spectral projection therefore obeys
$$
 \boxed{\displaystyle
     \|\mathbf1_{(0,\lambda]}(L)f\|_2^2
                  \le 2d^{\,1-\lambda/(\gamma\beta)}\|f\|_\infty^2
                                  \qquad(0<\lambda<\gamma\beta).} \tag{5}
$$
At $d=0$ let $t\to\infty$. If the conditional gaps hold only for a different diffusion or different pinned variables, a comparison to the stated generators is also required. For the density test sum (5) over the actual pins in order. The full block estimate is an open requirement on the Wilson history. It controls precisely the collective relaxation left out in the good-fiber inference.

~~~sh
python3 -B scripts/wilson_conditional_block_test.py
~~~

The replay uses integer incidence counts, exact rational slack checks and a finite binary control for the posterior identities. The analytic mixture proof uses Haar measure throughout. No estimate of the actual Wilson defect probability is inferred from these examples.

