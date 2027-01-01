# Earlier-time iteration with order growing as a small power

29 December 2026 · Proposed proof for review · [Coefficient bound](WILSON_QUANTITATIVE_JOINT_FLOW.md) · [Tail application](WILSON_BOUNDED_CURL_TAILS.md)

## 1. Setup

Write $B=\sqrt b$ and fix
$$
        \delta=10^{-5},\qquad t_B=B^\delta,\qquad
            N=\lceil B^{4\delta}\rceil,\qquad S=\exp(t_B).
$$
Constants in the following bounds are independent of $B$ sufficiently large. Allow open cubes of side $2\le L\le S^3$ with, when applying the estimates at times through $T$, interior margins of $C(N+1)^2 2^T$ about all required tests. Thus $T\le C t_B$. Use the [rooted chart](WILSON_TRANSVERSE_WILSON_SCORE.md#1-coordinates) with scaled logs $a$ and canonical primitive $T_{\rm op}^*a$. Take a smooth $0\le\chi\le1$ supported where both sup norms are at most $B^{1/10}$, with the chart smoothly available on a slightly larger set. It can be a product of scalar cutoffs in squared magnitudes at all links and faces as in [the cutoff construction](WILSON_LARGE_FRAME_DERIVATIVE.md#3-raw-derivatives-on-the-large-chart). Use widths at least a fixed constant in the scaled magnitudes. In the linear chart coordinates we may use
$$
          \|\partial_a\chi\|_\infty\le C L^6{\bf1}_{\chi<1}
$$
using the absolute row bounds for $T_{\rm op}^*$ and the $O(L^4)$ factors. The derivative is along the slice or any ambient extension by the same formula. Write $q=\mathbb P(\chi<1)$ including the domain complement. We **do not** assume a small value for $q$ in deriving the estimates. Let $\mathbb J_\chi$ include the cutoff in the joint expectation of [the interpolation argument](WILSON_JOINT_FUTURE_EQUATION.md#1-the-identity).

Here and below fix the maximal order $N$ for every polynomial, using the actual prefactors $g^n=B^{-n}$ and $\tau=0$. Denote by $r=2^s$ the current length. We claim for any bounded row $w$ in even link components built from the real fields at fixed times at least $s$, $W=\sum_i|w_i|$,
$$
 \boxed{\displaystyle
 |\mathbb J_\chi[w F^{\rm ex}_x]|
 \le B^{-1/2} r^{-3}\mathbb E[\chi W]
          +\|W\|_\infty\big(e^{-t_B^3}+C L^6 q\big).}                \tag{1}
$$
Here the subscript $x$ denotes the real components of the bare **joint** force, before odd contraction. Smooth bounded tests with bounded derivatives suffice. At fixed $B$ their derivatives need only be finite, since the derivatives of later factors cancel. In using $\|W\|_\infty$ one may restrict to the chart collar.

For the single-face mark polynomial $h_s$, write $k_s E_s=\mathcal D_{\dot A_s}(h_s,E_s)(Z_s)$ as in [the fixed-order estimate](WILSON_JOINT_WEAK_ESTIMATE.md#1-parameters-and-claim). The following conditional bounds are used after chart construction. Condition on exterior links or less information. With $1\le p<\infty$ fixed, $B$ sufficiently large depending on $p$,
$$
 \boxed{\begin{aligned}
 \|\mathbb J_{\chi,\mathcal E}[R_s^h+k_s E_s]\|_p
               &\le e^{-t_B^3}+B L^6 q^{1/p},\\
 \|\mathbb J_{\chi,\mathcal E}[
     h_s(Z_s)-h_s(0)-\tfrac12|(dY_s)_f|^2]\|_p
               &\le B^{-1/2}r^{-4}.
 \end{aligned}}                                                       \tag{2}
$$
In the interpolation derivative of $h_s$ there is also the direct differentiated cutoff term, bounded by $B L^6 q^{1/p}$. For a bounded row acting on the real force as in the tail test, the direct differentiated cutoff has bound $C L^6q\|W\|_\infty$.

## 2. Uniform costs in the pairing argument

We give the counting details since a fixed-order estimate with uncontrolled constants would not suffice. Realize all odd pairings by [the two endpoint Gaussian construction](WILSON_LOW_GHOST_PAIRINGS.md#3-applying-the-estimates-to-products), conditional on a log field in the cutoff. Its operator smallness is valid uniformly, since $B^{-9/10}\log(2L)\to0$. The same applies to $Y_s=M_s a+\eta_s$ in smooth input norms after moving one derivative to $M_s$ using the primitive. Each slot at its own time, after the real substitutions, has input multiplier with conditional $L^h$ norm
$$
                   \le C(B^{1/10}+\sqrt{\log(2L)}+\sqrt h).
$$
This follows by the one-variable Gaussian tail, a union bound on the $C L^4$ entries and their first two differences, and integration of the resulting tail above $C\sqrt{\log(2L)}$. This bound holds for arbitrary real $h\ge1$. It also holds for an input smoothly cut off around an interior stencil, with an absolute constant. For any fixed $p$ and $h\le C p(N+2)^2$ this is at most $C_p B^{1/10}$.

Here are explicit upper bounds for the products in the weak iteration. Use $K_s$ for an earlier matrix, $F_s$ for the polynomial, $R_s$ for a force residual and $R_s^h$ for a price residual in the [earlier-force recurrence](WILSON_JOINT_FUTURE_EQUATION.md#3-earlier-force-iterations). An ordinary force or matrix contains only orders $n\ge1$. A residual is a sum of products of total order $n>N$ by cancellation in the quotient. In the following costs retain the factors
$$
 \begin{array}{c|cccccc}
      &F_s&K_s&R_s&R_s^h& k_s & h_s-h_s(0)\\ \hline
  \text{length factor}&r^{-3}&1&r^{-3}&r^{-4}&r^{-1}&r^{-4}.
 \end{array}                                                         \tag{3}
$$
They follow at once by (1) of [the quantitative estimate](WILSON_QUANTITATIVE_JOINT_FLOW.md#1-quantitative-claim) and the $C r^3$ cost of a shell followed by insertion in a smooth slot. Use the maximum absolute row sum after real substitutions, separately in a fixed sequence of input and output species. Residual products use the length of their actual time.

Consider at most $N$ earlier matrices, a possible initial price row, and one last factor, which can be a residual, force, time-zero error, exact force or differentiated cutoff. Count the powers of $g$ of the polynomial factors by their total $m$. The Taylor remainder of a time-zero error can be counted as order $N+1$ instead. Then $m\le (N+4)^2$. For the exact force left at the end of $N$ iterations allow order zero, discarding any smallness. The estimates below are for the sum of absolute bounds at that total order and a fixed branch length, in conditional $L^p$ for the auxiliary real variables given $a$.

* The number of slots is at most $2m+4$: each ordinary force of positive order contributes at most $n+1$, the one possible price contributes at most $n+2$, and an exact final force has at most two odd slots with its ordinary coefficients bounded on the chart. Those coefficients are bounded since the bare local force starts at $g$ with at most a quadratic log factor, on the scaled ball of radius $B^{1/10}$. Analytic Taylor remainders at time zero obey the same counting at $n=N+1$ with cost $C^{N+1}B^{-N-1}$, allowing $B^{1/10}$ per log factor as for a slot. This follows by convergent geometric majorization on the fixed analytic ball at $|ga|\le B^{-9/10}$. All time-zero terms are local, including the derivative of $\bar c^t D^*Q c$.
* Put $P=2+N+T$. The coefficients contribute at most $(C P)^{256(m+1)}$, since the order indices in (1) of the quantitative estimate sum to at most $m+1$. An extra field derivative before a shell costs $C(N+2)$ per differentiated factor. There are at most $m+4$ factors before taking derivatives, counting the two terms of a residual product as two. Per factor the order, three species counts, derivative and the finitely many type choices cost at most $(C P)^6$. At most $(2m+4)!$ pairings or reorderings are needed for the ordinary substitutions. In fact one can keep the original slot order and sum only over pairings. Even the factorial bound is at most $(C P)^{8(m+1)}$ since $m\le (N+4)^2$. The volumes of ordered time integrations are bounded by $(1+T)^{m+1}$ since every earlier matrix has positive order. Summing possible branch lengths at fixed $m$ costs at most $N+1$. Thus $(C_p P)^{400(m+1)}$ is an upper bound for all these costs together, including the fixed constants per slot from Hölder. In the substitution of odd variables it is important that the spatial indices in each matrix product are summed **after** filling the slots by the same ordinary arrays across the whole index set. This is the row norm argument in §3 of the low pairing proof.
* Apart from (3) and a possible cutoff derivative $C L^6{\bf1}_{\chi<1}$, the resulting total cost is bounded by
$$
       (C_p P)^{400(m+1)}
                  B^{-m+(2m+4)/10}\le B^{-3m/4+1/2}.                \tag{4}
$$
Indeed $C_p P\le B^{5\delta}$ for sufficiently large $B$. With no price and no final exact force use $2m$ slots and bound the right side by $B^{-7m/10}$ for $m\ge1$. For just a single positive-order price or its derivative one may use $m+2$ slots to obtain $B^{-3m/5}$. At order zero the price derivative after its shell costs at most $C_p B^{1/10}/r$, directly by its quadratic formula. The last bound of (2) follows by summing the single price estimate over $m\ge1$. All instances of $P$ here majorize the polynomial **order** and the number of time units, independently of the number of sites.

## 3. Tracking the cutoff

Apply the [joint derivative formula](WILSON_JOINT_FUTURE_EQUATION.md#2-proof) keeping $\chi$ in all integrals. Instead of discarding the extra term, replace the drift factor $\chi F^{\rm ex}$ there by $\chi F^{\rm ex}-(\partial_a\chi,0,0)$. This follows by the ordinary slice product rule, since the shell columns are transverse, and no odd derivative sees the cutoff. Thus each use of the earlier-force recurrence has one additional terminating alternative, a last matrix times this cutoff gradient in place of a continued error. It is inside the actual Wilson integral without a further cutoff multiplier. Its support and bound are those of §1. The sign does not affect any estimates. The direct term on the price derivative is bounded by $B L^6 q^{1/p}$ by (3)–(4) and the zeroth order. These assertions require only first derivatives of $\chi$. All algebra is finite at each $B$.

For the earlier-force error, iterate through $N$ matrices. In all branches other than the differentiated cutoff the total order is at least $N$ by the residual, time-zero Taylor or final iteration rule. The bounds (4) then sum to at most $e^{-2 t_B^3}$ for large $B$. The differentiated cutoff branches without the price use at least one matrix and hence at least one positive order. Their total cost before the tested row is at most $C L^6 q$ unconditionally, by the sharpened bound following (4). With a price row the conditional cost is at most $B L^6 q^{1/p}$ by conditional Jensen and the auxiliary moment estimate, since the probability of its support is at most $q$. This proves the first line of (2) and the error part of (1) after taking out $\|W\|_\infty$.

Finally separate $F_s$ from $F^{\rm ex}$ in (1). For this single factor we need the ordinary $\mathbb E[\chi W]$ on the main term. At fixed time the probability that the smooth norm of the real bridge exceeds $B^{1/10}$ on the required sites is at most $C L^4 e^{-c B^{1/5}}$ by the variance bounds. Outside this exception apply the single factor estimates with the real input fixed. The conditional moments of the odd substitutions are unchanged. Hence the maximum of the contracted polynomial force is at most $B^{-1/2}r^{-3}$ there. On the exception apply (4) at moment two and Cauchy–Schwarz with the bounded row to get a contribution smaller than $e^{-2t_B^3}\|W\|_\infty$. This proves (1). Smooth bounded functions of one real row used subsequently are permitted by elementary Gaussian differentiation, or by Gaussian smoothing followed by dominated convergence. In the earlier-force iteration their derivatives as later tests cancel before any bound.

