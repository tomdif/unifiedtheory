# A surface bound for islands, including a marginal with short-range response

24 December 2026 AST · Proof for review · [Two-slice probability bound](WILSON_FLAT_PATHS.md) · [Gemini Route D Wave 55](mass_gap_swarm_20261221/route_d_rg_bridge/WAVE55_DIMER_CHORD_W1_AND_PERCOLATION_BRIDGE.md) · [Wave 51](mass_gap_swarm_20261221/route_d_rg_bridge/WAVE51_SEA_ISLAND_96_AND_ECOVER_CEILINGS.md)

## 1. What changes

Let $I$ be **any** set of $m\ge1$ sites of the three-dimensional cubic lattice or of a cubic torus of side $N\ge3$. Use unit spins in $S^3$, arbitrary orthogonal bond matrices, coupling at most $g$ in magnitude, and arbitrary one-site log weights. For the rate-one-per-site heat bath we obtain
$$
       \boxed{\displaystyle
         \operatorname{gap}_{\rm HB}(I)
                          \ge \exp[-(51/2)g\,m^{2/3}].}            \tag{1}
$$
The exponent grows as surface area even for a wildly irregular set. The gradient diffusion has the same estimate multiplied by any common lower bound for the one-site gaps of the **uncoupled** log weights. For a frozen exterior of the same model this factor can be taken to be $3e^{-12g}$ by comparison with uniform sphere measure. No smallness of $g$ is needed. For small sets the [beam and tree estimates](mass_gap_swarm_20261221/route_d_rg_bridge/WAVE55_DIMER_CHORD_W1_AND_PERCOLATION_BRIDGE.md) can be better when their hypotheses hold.

With this change, **any positive exponential rate** of the component size suffices for the polynomially weighted inverse-gap sum, even with any fixed power of the inverse gap. The [ordered face and path proof](WILSON_FLAT_PATHS.md) supplies such a rate for the actual two-sheet, twelve-face event at $b\le2.30$, threshold $0.32$ for $g\le0.94$ or threshold $0.29$ for $g\le2.30$.

The law after integrating the other spins can have many-body interactions. Section 3 handles this case given a uniform conditional covariance estimate on the complement. Section 4 gives a sufficient condition to combine such island estimates. These extra conditions are significant. In particular this is not a proof of the full seam gap or the Wilson mass gap.

## 2. Recursive cuts

For either gradient energy or the heat-bath form
$$
             \mathcal E(f)=\sum_{i\in I}\inf_{h_i}
                         \mathbb E|f-h_i|^2                       \tag{2}
$$
with $h_i$ independent of the $i$-th variable in the sense of not reading it, adding a log weight of oscillation $D$ lowers a gap by a factor of at most $e^D$. Bound the variance by the maximum density ratio times the old variance, and each energy by the minimum ratio times the old energy from below. In (2) this follows by taking the infimum after the bound. Their ratio is exactly $e^D$ with the normalization canceled. For a product the minimum gap of the factors suffices by tensorization.

Consider also a general positive density with log weight $H$. For $i\ne j$ suppose
$$
     |\Delta_i\Delta_j H|\le J_{ij}=J_{ji},
      \qquad M=\sup_i\sum_{j\ne i}d(i,j)J_{ij}<\infty .            \tag{3}
$$
Here $\Delta$ means any replacement difference between two values of that variable, and $d$ is ambient lattice distance, periodic on a torus. These bounds are inherited by freezing variables to a fixed reference. Suppose every ultimate one-site restriction has gap at least $k_0$. For the heat bath $k_0=1$ always. We claim
$$
                \operatorname{gap}(I)\ge
                          k_0\exp[-(17/4)M\,m^{2/3}].             \tag{4}
$$

To cut into blocks, replace $H$ by the sum of its restrictions to one block at a time with all other blocks fixed at a common reference. Up to a constant the pointwise difference is at most $\sum_{\{i,j\}\ {\rm separated}} J_{ij}$ in absolute value. Indeed telescope from the reference by blocks and then by sites within each block. The change made in an earlier block costs at most the sum of its mixed differences with the present block. Hence the oscillation price of this cut is at most twice the separated sum. Recursing on a block simply freezes more variables.

Here is the geometry, with $n=m^{1/3}$ and $C=17/4$. When $n\le C$, cutting into singletons costs at most $m M\le C M n^2$. Otherwise let $l$ be a nearest integer to $n/2$. In each cyclic coordinate use $\lceil N/l\rceil$ intervals of lengths at most $l$, shifted uniformly around the cycle. In the infinite lattice just shift a periodic grid of that spacing. The separation probability for a pair is at most
$$
              (1/l+1/N)d(i,j)\le (1/l+1/n)d(i,j),
$$
by following a shortest coordinate path. Thus some choice has oscillation price at most $m M(1/l+1/n)$. Each resulting block has at most $l^3$ sites. Tensorization takes the **maximum** of subsequent prices, so the induction closes if
$$
       m(1/l+1/n)+C l^2\le C n^2 .
$$
With $t=l/n$ this is $1\le C t(1-t)$. Since $|t-1/2|\le1/(2n)$, $C t(1-t)\ge(C-1/C)/4>1$ for $n>C$. This proves (4).

For pair bonds alone delete just the crossing interactions, retaining all original one-site weights. The price is at most $2g$ per deleted bond. There are at most $3m$ bonds. The same calculation now uses $6g$ in place of $M$, proving (1). Tensorization at the bottom uses ordinary one-site sphere gaps for the retained weights. If the only one-site field comes from a fixed boundary, its norm is at most $6g$, giving the diffusion factor stated above by the same oscillation comparison.

## 3. Integrating a surrounding region

On the full seam write $I_{\rm all}$ for the union of all islands, $\Omega$ for its complement. These sets may depend on the spatial gauge fields, held fixed throughout each spin comparison. Take the seam spin measure
$$
   \mu(dw)\propto
       \exp\left[g\sum_{\langle i,j\rangle} w_i\cdot O_{ij} w_j\right]
                           \prod_i d\sigma(w_i),\qquad g\ge0 .
$$
Conditioning all islands to values $u$, write $\mu_u$ for the conditional law on $\Omega$ and $\bar\mu$ for the island marginal. Assume, for every boundary $u$ and unit vectors $e,f$,
$$
        |\operatorname{Cov}_{\mu_u}(e\cdot w_i,f\cdot w_j)|
                       \le C_0 e^{-c_0 d(i,j)}
                           \qquad (i,j\in\Omega),\quad c_0>0.    \tag{5}
$$
Then all conditional blocks of $\bar\mu$, with other islands frozen, satisfy (4) with the **same** finite $M$ from
$$
        J_{ij}=4g\,{\bf1}_{i\sim j}
              +36\pi^2g^2 C_0 e^{-c_0(d(i,j)-2)} .                 \tag{6}
$$
Indeed for the log integral over the sea the mixed derivative in two different boundary spins along unit-speed great circles is the covariance of the two field derivatives. Each is a sum of at most six linear readings with coefficients of norm $\le g$. Apply (5), then integrate along the two arcs of length at most $\pi$. Direct island bonds contribute the first term of (6). Polynomial growth of lattice balls bounds $M$ uniformly even for wrapping sets. A single spin change still changes the full log integral including direct bonds by at most $12g$, so for diffusion $k_0=3e^{-12g}$ still suffices.

**One way to get (5).** Suppose the rate-one single-site heat bath of $\mu_u$ has gap $\gamma>0$ uniformly in the boundary. Write $Q_i=1-\mathbb E_i$ for its single-variable residuals and $L=\sum Q_i$. The $Q_i$ commute for distinct nonadjacent sites. For a single-site reading $F=e\cdot w_i$ let $a_j(t)=\|Q_j e^{-tL}F\|_2$. The identity
$$
 (\partial_t+L)Q_j e^{-tL}F
                  =\sum_{k\sim j}[Q_k,Q_j]e^{-tL}F
$$
and contraction of the semigroup give $a_j(t)\le a_j(0)+\int_0^t\sum_{k\sim j}(a_k+a_j)$. Thus
$$
                \sum_j e^{d(i,j)}a_j(t)\le e^{Dt},
                    \qquad D=6(1+e).
$$
Integrate the derivative of the covariance of $e^{-tL}F$ with the other reading through $t=d(i,j)/(2D)$. Only $Q_j$ of the second reading contributes. The integrated part is bounded by $e^{-d(i,j)/2}/D$ and the remainder by $e^{-\gamma d(i,j)/(2D)}$. Hence (5) holds with $C_0=2$ and $c_0=\min(1/2,\gamma/(2D))$. This proof needs only the indicated conditional gap, with no spatial mixing assumption on the marginal.


## 4. Combining interacting islands

We give the heat-bath argument explicitly to distinguish three issues. They are the conditional gap of the sea, the internal mixing on an island after integration, and the interaction between islands. The first and third are hypotheses in this section.

Assume the conditional gap $\gamma$ above. Let the islands $A$ partition $I_{\rm all}$, with $m_*=\max_A |A|$ (zero for no islands). Suppose the rate-one heat bath of $\bar\mu$ which refreshes each **whole island** conditionally on the rest has gap $\alpha>0$. Then with $k=\exp[-(17/4)M m_*^{2/3}]$ the full seam has
$$
 \operatorname{Var}_\mu f
  \le \frac{\mathcal E_\Omega(f)}{\gamma}
      +\frac{1}{\alpha k}
       \left(4e^{36g}\mathcal E_{I_{\rm all}}(f)
                  +\frac{72 e^{48g}}{\gamma^2}\mathcal E_\Omega(f)\right).
                                                                    \tag{7}
$$
Here the energies are the corresponding sums of the original single-site forms (2).

First condition on the islands, setting $F(u)=\mathbb E_{\mu_u} f(u,\cdot)$. The expected conditional variance costs the first term. The marginal variance of $F$ costs $(\alpha k)^{-1}\sum_{i\in I_{\rm all}}\bar{\mathcal E}_i(F)$ by first refreshing whole islands and then using (4) within each.

For a site $i$ and independent uniform sphere value $r$, let $u'=u^{i,r}$ and $R_{i,r}=d\mu_{u'}/d\mu_u$. This ratio is a function of at most six neighboring sea spins, of mean one and bounded above by $e^{24g}$ because the change of log weight is bounded in absolute value by $12g$. The difference $F(u')-F(u)$ is a sum of
$$
 \mathbb E_{\mu_{u'}}[f(u',w)-f(u,w)],\qquad
              \operatorname{Cov}_{\mu_u}(f(u,w),R_{i,r}).
$$
The integral of its square over $\bar\mu(du)d\sigma(r)$ bounds $\bar{\mathcal E}_i(F)$ from above. Jensen for the first term, comparison of $\mu_{u'}$ to $\mu_u$, and $d\sigma(r)\le e^{12g}d\mu_i(r\mid u_{-i},w)$ bound its integrated square by $2e^{36g}\mathcal E_i(f)$.

For the second term hold all the proposed $r_i$ fixed. For any real numbers $a_i$ the sea gap gives
$$
   \operatorname{Var}_{\mu_u}\sum_i a_i R_{i,r_i}
                 \le (36e^{48g}/\gamma)\sum_i a_i^2.
$$
At each sea-site update at most six terms are affected, and each term can be affected at most six times. Duality and Cauchy–Schwarz bound the sum of squared covariances by this coefficient times $\operatorname{Var}_{\mu_u} f$. Integrate and use the conditional gap again. The square of a sum costs a factor of two, proving (7).

A sufficient, often very stringent, test for the extra hypothesis on $\alpha$ is
$$
  \rho=\max_A\sum_{B\ne A}
       \tanh\left(\frac14\sum_{i\in A,\,j\in B}J_{ij}\right)<1 .    \tag{8}
$$
It gives $\alpha\ge1-\rho$. Indeed the log conditional density of $A$ changes by a function of oscillation at most the double sum when $B$ changes. Two probabilities whose density ratio lies in $[l,h]$ with $h/l\le e^d$ have total variation at most $\tanh(d/4)$. Interpolate $(x-1)_+$ at $l,h$ under the reference law, use mean one, and maximize at $l=e^{-d/2},h=e^{d/2}$. Thus the symmetric coefficients in (8) majorize the conditional total variation influences. Couple the two chains with common clocks and maximal couplings at each update. The expected number of unequal blocks contracts at rate $1-\rho$ by telescoping over differing blocks. For any bounded centered function the semigroup therefore decays in supremum norm with that exponent, allowing a prefactor depending on the number of blocks. Self-adjointness and density of bounded functions give the same spectral gap, independent of this prefactor.

## 5. Consequences of the tail

Suppose $\Pr(|\mathcal C(x)|\ge m)\le C e^{-cm}$ uniformly. For any fixed $D,p>0$ and $r\ge0$,
$$
        \sum_{m\ge1}m^r \exp(pD m^{2/3})\,\Pr(|\mathcal C(x)|=m)
                                                   <\infty         \tag{9}
$$
uniformly, since the extra exponent is $\le cm/2$ for $m\ge(2pD/c)^3$. Thus the inverse-island sum in [Wave 51](mass_gap_swarm_20261221/route_d_rg_bridge/WAVE51_SEA_ISLAND_96_AND_ECOVER_CEILINGS.md) is finite for the internal gaps in (1), and also for the conditional marginal gaps in (4) given (5). The rate required from the tail is independent of the coefficient of the surface penalty.

There is also a way to allow a volume loss and avoid assuming a volume-independent full gap. In volume $V=N^3$ the probability of $m_*\ge m$ is at most $\min(1,CV e^{-cm})$. For any fixed $p,D$,
$$
             \mathbb E\, e^{pD m_*^{2/3}}
                             \le \exp[O_{p,D,c,C}((1+\log V)^{2/3})].
$$
Split at $2\log(2+CV)/c$ and then use the preceding tail estimate with half the residual decay, increasing the split by an absolute constant if needed. Under the additional uniform hypotheses of §4, all fixed moments of the inverse gap of the full conditional seam are then $V^{o(1)}$ by (7).

For example let $QY$ be a seam score of conditional mean zero, a sum of bounded nearest-neighbor readings with a bounded number per site. With $L_{\rm seam}$ the conditional heat-bath generator, the energy of $QY$ is $O(V)$. The conditional Poincaré bound followed by the centered resolvent bound gives
$$
 \mathbb E\,\big\|\eta(L_{\rm seam}+\eta)^{-1}QY\big\|_2^2
           \le C\eta^2 V\,\mathbb E(\operatorname{gap}_{\rm seam}^{-3})
           =O(V^{-1/3+o(1)})\qquad(\eta=O(V^{-2/3})).
$$
The expectation is over the exterior. This is for the **conditional** generator. The square of an inverse is not operator monotone, so this calculation does not transfer to a different generator by ordering the generators. The exact [elimination of seam fluctuations](WILSON_SEAM_POISSON.md#4-eliminate-the-seam-fluctuations-before-testing) still leaves the exterior conditional mean.

## 6. What the size estimate cannot certify

A small cluster bound by itself cannot imply the covariant adjacency norm test in Route D. For example the bonds can be realized by taking identical spatial fields on the two sheets. The resulting action $q\mapsto U q U^{-1}$ fixes the real quaternion at every edge. The adjacency has norm six even if every site fails the mark. To arrange the latter on any even spatial torus take all first-axis links equal to one, the second-axis links equal to $1$ at even first coordinate and a fixed unit imaginary quaternion at odd first coordinate, and the third-axis links equal to one. Every $12$ plaquette has real trace coordinate zero. Thus the marked set is empty at all the thresholds in [the probability bound](WILSON_FLAT_PATHS.md), while the constant real section has zero covariant Laplacian. Small neighborhoods give the same obstruction to any proposed strict deterministic norm bound.

This example concerns a deterministic inference, not the typical random background. The missing sea estimate must detect transport of directions and may need a different partition into islands. The conditional covariance estimate (5), the block estimate in §4 and the exterior score are not consequences of (2) in [the probability note](WILSON_FLAT_PATHS.md).


[The Lean file](UnifiedTheory/Audit/WilsonFlatPaths.lean) and [axiom check](scripts/CheckWilsonFlatPaths.lean) cover 24 finite estimates shared by the four notes on paths, island boundaries, low modes and directional marks. The probability, geometry and spectral arguments remain analytic.
