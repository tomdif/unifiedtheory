# A finite last pin cannot give a Wilson law on all coarse links

23 December 2026 · Research proof for review · [Soft step](WILSON_SYM27_INTEGRAL.md) · [Integer-degree check](scripts/wilson_pin_separation.py) · [Record](data/wilson_pin_separation.json)

Let $P$ be any mixture of products of independent $SU(2)$ link laws with densities proportional to $\exp(h_e\cdot U_e)$ in real quaternion coordinates, $|h_e|\le K<\infty$. The mixing law is completely arbitrary. This includes **any** number of previous blocking steps, any parent measure and any polar centers if the last step uses independent soft pins with strength at most $K$. In particular Wave 16 uses $K=18 b_0$.

Let $Q_b$ be the ordinary periodic Wilson law on the same lattice with $0<a\le b\le d<\infty$. All four side lengths are at least three. With $\lambda_n(t)=I_{n+1}(t)/I_1(t)$, choose a positive integer $n$ such that
$$
 \delta=\tfrac12 e^{-40d}
       \left[\lambda_n(a)-\lambda_n(K+5d)^4\right]>0 .                 \tag{1}
$$
Such an $n$ always exists. For side lengths $L_\mu$, put $N=\prod_\mu\lfloor L_\mu/3\rfloor$. With total variation in $[0,1]$, the following bounds hold uniformly over the parent measure,
$$
 \boxed{\begin{aligned}
 \int\sqrt{dP\,dQ_b}&\le (1-\delta^2)^{N/2},\\
 \|P-Q_b\|_{\rm TV}&\ge1-(1-\delta^2)^{N/2},\\
 \min(D(P\Vert Q_b),D(Q_b\Vert P))&\ge2N\delta^2 .
 \end{aligned}}                                                       \tag{2}
$$
There is also a bound $\delta$ on the TV distance of the two conditional laws of the four links of any one plaquette given all other links. For fixed $K,a,d$ the two full laws become distinguishable with error tending to zero as volume increases.

## 1. A character that distinguishes the conditionals

Choose a plaquette and condition on its exterior. In the Wilson conditional every other plaquette touches at most one of its four edges. Thus, orienting its edges cyclically and denoting those quaternions by $U_1,\ldots,U_4$, the conditional density is proportional to
$$
             \exp\left(b\tau(U_1 U_2 U_3 U_4)+\sum_{i=1}^4 h_i\cdot U_i\right),
             \qquad |h_i|\le5b .
$$
All reversal and translation operations preserve the one-link tilt class. In the mixture $P$, conditioning only updates the mixing measure. Its conditional law is still a mixture of independent tilts of lengths at most $K$. Reweight **both** laws by $w=\exp(-\sum_i h_i\cdot U_i)$ and renormalize. Under the reweighted Wilson law the product has central tilt $b$. Under the reweighted mixture the four links are conditionally independent tilts with lengths at most $K+5d$.

Test the product by its spin-$n/2$ character divided by $n+1$, a function of absolute value at most one. By the [single-link integral](WILSON_GRAPH_EXCLUSION.md), its expectation in the first law is $\lambda_n(b)$. For a tilt at any center the representation matrix average is $\lambda_n(t)$ times a unitary matrix, by translation and centrality. Independence therefore bounds the absolute value for the second law by $\lambda_n(K+5d)^4$. Each $\lambda_n$ increases with $t\ge0$, since it is the product of successive ratios $I_{j+1}/I_j$ for $j=1,\ldots,n$, each the first moment under the real tilt of $(1-x^2)^{j-1/2}dx$ and hence increasing by its variance.

The positive reweighting increases TV distance by at most $\sup w/\inf w\le e^{40d}$. For an event $A$, subtract the expectation of $w(1_A-Q_w(A))$ under the second law from that under the first and divide by its first normalization. The numerator is bounded by $\sup w$ times the original TV distance by oscillation. Taking the supremum gives the claim. The character thus proves (1) as a lower bound before reweighting.

For existence of $n$ the series for $I_j$ gives
$$
 e^{-t^2/8}\frac{(t/2)^n}{(n+1)!}\le \lambda_n(t)
           \le \frac{(t/2)^n}{(n+1)!}.
$$
For the lower bound use only the first numerator term and $(k+1)!\ge2^k$ in the denominator series. The upper bound is a coefficientwise comparison after removing the leading powers. The fourth power on the right of (1) consequently loses three extra factorials. This works for arbitrarily weak or strong fixed positive Wilson parameters.

## 2. Packing and conditioning

Take one plaquette of orientation $01$ at each point of the grid with coordinates $0,3,\ldots,3(\lfloor L_\mu/3\rfloor-1)$. The periodic gap is at least three and no elementary face meets edges of two chosen plaquettes. First reveal the complement of all these edges, then reveal each selected group of four in turn. Under $Q_b$ the groups are conditionally independent given the complement. Under $P$ each next conditional is still a mixture as above. Thus the bound (1) holds at every stage for each common history.

The affinity $\int\sqrt{pq}$ of each such conditional pair is at most $\sqrt{1-\delta^2}$ by Cauchy–Schwarz applied to $|p-q|=|\sqrt p-\sqrt q|(\sqrt p+\sqrt q)$. Integrate the chain of square roots in reverse order and use the bound one for the complement. This proves the first inequality of (2). Total variation is one minus the integral of the pointwise minimum, bounded above inside the integral by $\sqrt{pq}$. For the last line apply the chain rule for relative entropy and Pinsker's inequality to each of the $N$ conditionals.

## 3. Size and scope

The [Arb calculation](scripts/wilson_pin_separation.py) gives the following deliberately conservative bounds with identical results at 192 and 320 bits.

| $K$ | Wilson interval | Degree | $\delta$ exceeds |
|---:|---:|---:|---:|
| 39.6 | 0.75–0.80 | 165 | $10^{-383}$ |
| 41.4 | 1.28–1.33 | 146 | $10^{-309}$ |
| 41.4 | 0.30–0.50 | 250 | $10^{-713}$ |
| 45 | 0.01–2.50 | 1319 | $10^{-6627}$ |

These tiny numbers give no experimentally useful discrepancy on a small box. The [low-degree reflection and force checks](WILSON_BLOCK_REFLECTION.md) address that question separately with simulations.

This obstruction concerns full-law comparisons at fixed parameters, including the comparison of their square-root densities in $L^2$. It permits local action corrections and a small difference of finite-size pressure **differences** in which a common bulk term cancels. It makes no claim about a transfer kernel constructed after integrating out most of the variables. The argument does not apply to hard projection or uniformly as $K\to\infty$ without tracking (1). A statement at $b=0$ would be false since a uniform independent center law can produce Haar output.

