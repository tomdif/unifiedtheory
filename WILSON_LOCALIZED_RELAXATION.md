# Localization of the true block dynamics for times of order b

27 December 2026 · Proof for review · [Comparison](WILSON_PROTECTED_STACK.md) · [Small residual variance inequality](WILSON_SHARP_POSTERIOR_GAP.md) · [Response inequality](WILSON_SHARP_POSTERIOR_RESPONSE.md)

## 1. Finite propagation and coupling

Use [the data $D=(V,U_F)$ and the set $\mathcal B$](WILSON_PROTECTED_STACK.md#1-data-and-comparison) for the real Wilson law and its comparison. Write $K,K^\circ$ for the two random translated packing kernels with the same geometry, each doing exact conditional resampling for its own density. Thus $K$ is a positive self-adjoint contraction in $\nu_D$, the true posterior, for all $D$. A common integer $s\le P$ covers the propagation speed $2L+2R$ and all radii needed to compare individual update factors. Write $A^{+r}$ for periodic maximum-distance enlargement. Increase $s$ where necessary below by fixed multiples.

Let $T=\lceil A_0'\log b\rceil$ be as in [the uniform comparison dynamics](WILSON_PROTECTED_STACK.md#3-uniform-comparison-dynamics) and put
$$
                   n=3T\left\lceil\frac{b}{3T}\right\rceil,
                    \qquad b\le n\le2b.
$$
Use $b\ge P$ throughout. The following bounds hold with an absolute $c>0$. A set $A$ is called clean for $n$ steps if $\mathcal B\cap A^{+s(n+1)}=\varnothing$. By [the exceptional-set bound (2)](WILSON_PROTECTED_STACK.md#1-data-and-comparison),
$$
        \Pr(A\text{ is not clean})\le P |A|(n+1)^4 e^{-b/P}.           \tag{1}
$$
This statement concerns any fixed $A$. The event depends only on the data.

Suppose two configurations at the same $D$ coincide off $A$. There is a coupling of their **true** $n$-step outputs $X,Y$ such that
$$
 \begin{aligned}
 X&=Y\quad\text{off }A^{+sn}\quad\text{always},\\
 \Pr(X\ne Y\mid\text{initial pair},D)&\le |A|e^{-cn}
                                      \quad\text{if $A$ is clean}.    \tag{2}
 \end{aligned}
$$
For the comparison dynamics alone one can couple one-site discrepancies for $3T$ steps as just cited. For a pair differing at more sites, pass from one member to the other by a fixed list of single-site changes and glue adjacent endpoint couplings. The expected Hamming distance is at most $b^{-1/2}$ times the initial Hamming distance. Repetition gives the factor $b^{-n/(6T)}\le e^{-cn}$. For a starting discrepancy supported on $A$, all these couplings agree outside $A$ enlarged by the propagation radius at the corresponding stage. Gluing can be done with measurable conditional kernels since the spaces are finite products of compact metric spaces and the transitions and single-discrepancy couplings are measurable. Equivalently the gluing can be taken in the law of the input pair itself, using regular conditional probabilities.

For clarity, to use this on the true kernel, start a single-discrepancy $3T$-step coupling at a site in the possible discrepancy set at the current stage. Use the identical-exterior rule and common random translations of [the block proof](WILSON_PINNED_RELAXATION.md#2-starting-with-a-single-discrepancy). Through those steps the deterministic growing ball of possible disagreements uses only unchanged update factors if $A$ is clean. Within it all kernels needed for either draw and the common draws feeding them are the comparison kernels. This can also be implemented by running a comparison pair from the same initial pair with the same translations. In the backwards dependence cones of the possible disagreements copy its updates exactly, including their coupled choices. The cones stay within $A^{+s(n+1)}$ by taking $s$ at least three times the single-step propagation speed plus the comparison radius. At each time, membership of a block in this construction can use a deterministic enlarged region containing the required later cones for **every** translation. Outside, use common true draws for the two true chains, which have identical exteriors there. Selected blocks at each step are independent given the previous state and translation in each member. Hence the true chains have the correct laws and inherit the comparison discrepancy bound. Glue over the starting discrepancies and repeat, using the actual propagation speed to locate the next discrepancies. For a nonclean $A$ use just the identical-exterior rule. This proves (2). No bound uniform over all bad data was needed.

## 2. Local laws and a local score

If $g$ is supported on the remaining links in $A$, then $K^i g$ is supported on $A^{+si}$ for fixed $D$. For a clean $A$,
$$
  K^n g=(K^\circ)^n g,\qquad
  \operatorname{osc} K^n g\le P |A|(n+1)^4 e^{-cn}\operatorname{osc}g. \tag{3}
$$
Equality follows by backwards propagation. For the bound telescope over the initial sites of the dependence set and use the comparison single-discrepancy bound. Integrate the common function against the two stationary measures. This yields
$$
       \|(\nu_D)_A-(\nu_D^\circ)_A\|_{\rm TV}
               \le P |A|(n+1)^4 e^{-cn}\qquad(A\text{ clean}),       \tag{4}
$$
using event TV. The oscillation and support assertions are in the integrated variables. Observable dependence on the data is allowed.

For an output link $v$, the actual score $S_v$ has fixed raw stencil $A_v$, magnitude at most $C b$ and Lipschitz bound $C b$ in the links of the stencil. Use a component of this score. On clean $A_v$,
$$
          \operatorname{Var}_{\nu_D} S_v\le P b,\qquad
          \operatorname{Var}_{\nu_D}(K^i S_v)\le P b e^{-c' i}
                        \quad (0\le i\le n).                         \tag{5}
$$
Indeed in the comparison law subtract the score at the comparison center. Its squared displacement is bounded by $P b^2$ times the sum of local squared link displacements. The mean of that sum is $\le P/b$ by [the comparison tail estimate](WILSON_PROTECTED_STACK.md#3-uniform-comparison-dynamics). Apply (4) to this bounded square. Equation (3) bounds the variance at $n$ by $P b e^{-c'n}$ after decreasing the absolute $c'$. Use the spectral theorem and Hölder on the centered vector, interpolating the squared norms at 0 and $n$. No spectral gap for $K$ on arbitrary data is used here.

## 3. Restricted block estimates for the true posterior

Fix a block $B$ from the packing. With the center $U_*^\circ(D)$ and the inverse-polynomial good product box of [the local log comparison](WILSON_BLOCK_BURN_IN.md#4-coupling-inside-a-fixed-good-chart), impose the following conditions.

1. All update factors for $B$ are unchanged, using the sufficient test that $B$ has no cell of $\mathcal B$ in its fixed comparison neighborhood.
2. The outside interaction layer and both interiors of an independent conditional redraw pair for $B$ are in the good box.

Failure of at least one condition has probability at most $e^{-b/P}$ in the true stationary redraw law. In fact take $A$ to be $B$ and its layer in (1). This has polynomial size. On the clean event the first condition holds. Each complete sample has the true posterior marginal. Use (4) and the comparison exponential moments for each one for the second condition. The polynomial and $e^P$ factors can be absorbed after increasing the single polynomial lower bound for $b$.

With both conditions, the contribution to half the expected squared difference of $f$ is bounded, at **fixed data**, by
$$
                      \frac{P}{b}\sum_{e\in B\cap I}
                                     \mathbb E_{\nu_D}|\nabla_e f|^2. \tag{6}
$$
Here and below $B\cap I$ means the unretained links based in $B$. To see this fix a good exterior. Restrict the block law to its good box. The conditional inside has negative log Hessian at least $h=b/P$ in these Euclidean coordinates, by the comparison with all remote links completed at the center. The inequality $\operatorname{Var}(f)\le h^{-1}\mathbb E|\nabla f|^2$ there follows, for example, from the triangular transport calculation in the cited local comparison. For details, tilt its density by $e^{t f}$ and transport to the tilt. In the last Cauchy step of that calculation keep the expectation instead of the supremum. The resulting pair $(X,Y)$ satisfies
$$
 h(\mathbb E|X-Y|^2)^{1/2}\le |t|(\mathbb E|\nabla f(Y)|^2)^{1/2}.
$$
Taylor-expand $f(Y)-f(X)$ at $X$ with bounded second derivatives on this fixed box, divide the expected difference by $t$ and let $t\downarrow0$. The derivative of the tilted mean at zero is the variance. Cauchy gives the claimed inequality. Gradients in the group and box coordinates are comparable. In the original pair integral the restricted variance is multiplied by the **square** of the probability of the box. One power pays for the conditioning in the gradient integral. Dropping the remaining factor at most one and averaging the exterior proves (6). The bad part will be treated by [a small-mass comparison](WILSON_RARE_COUPLINGS.md), keeping track of the probability of failure before changing variables.
