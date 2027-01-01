# How much improvement can accumulate in a sequence of energy lifts?

25 December 2026 AST · Proof for review · [Route B, Wave 28](mass_gap_swarm_20261221/route_b_affinity/WAVE28_OMEGA1_KERNEL_OPT_AND_0600_POLCHINSKI_LSI.md) · [Projected coefficient](WILSON_SYM19_LOOP.md) · [Scalar projection bound](WILSON_SCALAR_ARCS.md) · [Langevin time](WILSON_LANGEVIN_TIME.md)

## 1. The constraint

Take the Wilson law at coefficient $B=b_0$ on periodic four-boxes, with $B\to\infty$. Use $D=2^j$ fine ticks per stopping unit. Suppose
$$
  b_i\ge b_{\min}>0,\quad x_i=b_i+O(1)>0,\quad x_i\asymp b_i,\quad
  x_{i+1}=x_i-\kappa+O(1/b_i),\quad
  x_i-x_{i+1}\asymp1,\quad b_j\asymp1,                              \tag{1}
$$
where $\kappa=11\log2/(3\pi^2)$. All constants are uniform in $B$. In particular the [compensated running prescription](WILSON_SYM27_RUNNING_ERROR.md#2-a-parameter-with-uniform-decrease) has this form, allowing nonmonotone changes of $b_i$.

The physical input to this argument is the following condition at the **original** law.

**Signal.** There are centered gauge-invariant functions $F,G$ of two lists of links separated by at least $s_0 D$ in midpoint time distance with $\|F\|_2,\|G\|_2\le1$ and $|\mathbb E FG|\ge a$, for some $a,s_0>0$ independent of $B$.

This condition and (1) give a necessary bound on any proposed chain of lifts with controlled conditional variance losses, as specified in §2. If $C_i\ge0$ are the factors for Dirichlet **energy**, in the metric of the original proposal, put
$$
  c_i=b_i(4-C_i),\qquad c_* =4\kappa=1.0300472273\ldots\, .
$$
Then for every fixed $M>c_*$,
$$
     \boxed{\displaystyle
         \sum_{i<j}\frac{\min(c_i,M)-c_*}{b_i}\le O_M(1) .}        \tag{2}
$$
In particular a fixed surplus $C_i\le4-(c_*+\delta)/b_i+O(b_i^{-2})$, $\delta>0$, at every weak step is incompatible with the signal if the last finitely many factors are bounded and the loss condition holds. A bounded number of early or late exceptions with bounded factors does not change this. Equality to first order is allowed. No perturbative prediction for stochastic time is used.

This is a tradeoff. It does not exclude a **single** step with a coefficient above $c_*$. It also indicates what must be checked if the proposed strict surplus persists but the other assumptions are unclear.

## 2. Variance lost by the lift

Work on the indicated volumes. At each level use a scalar Dirichlet energy $\mathcal E_i$, with $\mathcal E_0$ the usual Wilson link-gradient energy. Suppose the levels form a Markov chain $S_0,\ldots,S_j$ with $S_0$ the fine field. Write $f_{i+1}=\mathbb E[f_i\mid S_{i+1}]$. At step $i<j$ the bounds are
$$
  \mathcal E_{i+1}(f_{i+1})\le C_i\mathcal E_i(f_i),\qquad
  \|f_i\|^2-\|f_{i+1}\|^2\le A_i\mathcal E_i(f_i).                    \tag{3}
$$
Use centered functions and $A_i\ge0$. The loss on the left is the mean conditional variance, so an inverse fiber gap suffices. At the last level assume $\|f_j\|^2\le A_j\mathcal E_j(f_j)$. The allowed growth includes
$$
              A_i\le C e^{\tau(j-i)},\qquad 0\le\tau<\log4.           \tag{4}
$$
There is **no** requirement here that $A_i=O(1/b_i)$, or even polynomial. If working in a symmetry sector the functions considered must stay in the sector for which the estimates hold.

To prove (2) for functions transported along one path, it suffices to have (3) on the descendants of the single function $f_0$ furnished by [(3)–(4) of the projection bound](WILSON_SCALAR_ARCS.md#2-a-low-mode-forced-by-one-pair). It has unit variance and
$$
    \mathcal E_0(f_0)\le K B 4^{-j},\qquad
    \langle f_0,F\rangle\ge a/4,\qquad K=12(2/a-1)/(a s_0^2).        \tag{5}
$$
Here $s_0D\ge1$ for large depth. Put $p_0=1$, $p_i=\prod_{\ell<i} C_\ell$, $R_i=B p_i/(4^i b_i)$. Telescoping gives the finite necessary inequality
$$
  1\le \mathcal E_0(f_0)\sum_{i=0}^j A_i p_i
       \le K \sum_{i=0}^j 4^{i-j} b_i A_i R_i .                     \tag{6}
$$

**First eigenfunction only.** The identical conclusion holds if one only proves (3) for a new normalized first eigenfunction at each level. Indeed, for the relevant scalar gaps $\lambda_i$, $1/\lambda_i\le A_i+C_i/\lambda_{i+1}$ by variance splitting and the next Poincaré bound. This requires the lift to be admissible for that next bound, not to be its minimizer. Iterate and use $1/\lambda_0\ge 4^j/(KB)$ by (5). Approximate minimizers suffice when the bounds hold on a minimizing sequence.

**Noisy last step.** Alternatively suppose the last transition dominates $\epsilon$ times a fixed probability law for every input, with $\epsilon>0$ uniform. Then $\|f_j\|^2\le(1-\epsilon)\|f_{j-1}\|^2$ for centered inputs. Indeed reveal a coin for the common output component, on which the conditional mean is zero. Revealing information can only increase the norm of the expectation. One may use $\epsilon$ on the left of (6) and omit the last summand, with no terminal energy assumption. For first eigenfunctions the last inverse gap is then bounded by $A_{j-1}/\epsilon$. One can end the calculation before this final lift.

## 3. Accumulation

By (1), $b_i\asymp 1+j-i$, $\sum b_i^{-2}=O(1)$ and, uniformly over subintervals,
$$
       \log(b_k/b_l)=\kappa\sum_{i=k}^{l-1}1/b_i+O(1)
           \qquad(0\le k\le l\le j).                               \tag{7}
$$
Expand the log of the ratio for $x_i$ first. The difference of the reciprocals of $x_i,b_i$ is $O(b_i^{-2})$, and at the two endpoints the log ratios are bounded. A fixed number of small parameters can be handled separately.

Write $\widehat c_i=\min(c_i,M)$, $g_i=\frac14\sum_{\ell<i}(\widehat c_\ell-c_*)/b_\ell$ and $p=M/c_*-1>0$. Since $C_i/4\le\exp(-\widehat c_i/(4b_i))$, including when $C_i=0$, (7) gives
$$
     R_i\le C e^{-g_i}\le C_M e^{-g_j}(1+j-i)^p.                    \tag{8}
$$
The second inequality uses only $\widehat c_\ell\le M$ on the **remaining** interval. In particular (6) forces
$$
 \boxed{\displaystyle
       e^{g_j}\le K C'_M \sum_{i=0}^j
                   4^{i-j}(1+j-i)^{1+p} A_i .}                     \tag{9}
$$
Under (4) the series is bounded. This proves (2), also with the noisy ending after a constant adjustment. The argument applies unchanged to the inverse-gap recurrence.

For the uniform surplus case take $M=c_*+\delta$. The left of (9) is at least a constant times $B^{\delta/c_*}$. Thus the weighted loss sum would have to grow by at least that power. For illustration, a maintained coefficient of $1.0396$ would force the power about $0.00927$. The small exponent makes a numerical test over moderate $B$ insensitive. For **bounded** $c_i$ the truncation can be dropped using $M$ large. The theorem places an upper bound on the logarithmically weighted average. It gives no universal perturbative value for that average.

## 4. When the signal is an output of the chain

Suppose $F=\mathbb E[Y\mid S_0]$ for a centered final reading $Y=Y(S_j)$, $\|Y\|\le1$. Require just the energy part of (3) along the path from (5), and a terminal bound $\|f_j\|^2\le A_j\mathcal E_j(f_j)$ with $A_j=O(1)$. Then
$$
   \|f_j\|\ge\langle f_j,Y\rangle=\langle f_0,F\rangle\ge a/4,\qquad
   R_j\ge\frac{a^2}{16 K b_j A_j}.                                 \tag{10}
$$
The equality follows from the Markov property in the forward direction. The last inequality uses (5). Hence (2) follows directly from (8), with **no intermediate variance bounds**. Here one can omit the truncation altogether by applying the first inequality of (8) with the actual $c_i$. This argument tests the actual descendants, so proving a lift estimate for a different minimizer at every step would instead require §2.

## 5. Application and limits

1. Under the [local comparison inputs](WILSON_TERMINAL_LOCAL_LAW.md#2-exact-inputs-to-this-deduction) and running estimates, [the bounded signal proof, §§2–3](WILSON_TERMINAL_SIGNAL.md#2-a-separated-signal-in-the-gaussian-comparison) gives the signal on boxes with all periods $mD$, for a **fixed** sufficiently large $m$. Fix the stopping threshold high and then $m$ high enough for all comparisons and separations. The final readings are centered versions of $\exp(-b_j|\operatorname{Im}(U_j)_{p_{12}}|^2)$. Their fine conditional means have separated supports and a uniformly positive covariance at one of the fixed displacements. One can use just the two-time difference in (5) of that proof by taking the larger absolute covariance. Both readings are neutral. The analytic inputs to this step, especially the marked integration estimate, still need independent justification.

2. For the actual marked chain, retain the marks in the state so that the Markov property is valid, and at the final level keep just the output links. Initial deterministic marks can be read from the original field. A fixed number of links with a final normalized product pin of bounded strength has a marginal density between two strictly positive constants relative to product Haar, uniformly in the earlier states. For example $n$ radial pins with exponent bounded by $h$ give bounds $e^{-2nh}, e^{2nh}$. Variance comparison and the product Haar Poincaré bound give $A_j\le e^{4nh}/3$ on unit three-spheres. This is enough for (10). Any claimed intermediate energy comparison must apply to the actual functions and include the final operation of forgetting marks. No regularity through a sharp marking decision is implicit here.

3. The unmarked sym19 law of [Wave 28](mass_gap_swarm_20261221/route_b_affinity/WAVE28_OMEGA1_KERNEL_OPT_AND_0600_POLCHINSKI_LSI.md) uses a **different** transition. Its final noisy radial pins on the same fixed box have the stated minorization when their strength is bounded. A signal of the original law suffices for §§2–3, using the same depth and (1), even if produced by a different transition. Formula (10) would require evidence that sym19 itself transports the signal. Its [tree calculation](WILSON_SYM19_ZONE.md) and [projected first correction](WILSON_SYM19_LOOP.md) do not establish (3) on the true modes.

4. If (1), (3), (4) and the bounded terminal inverse gap hold with a uniform surplus and **without** assuming a signal, they imply $\lambda_0\gtrsim B^{1+\delta/c_*}/D^2$ by the same summation whenever they give the inverse-gap recurrence. By [(6) of the scalar estimate](WILSON_SCALAR_ARCS.md#3-exponential-estimate-with-a-scalar-cutoff), using a lower bound of that order for $\lambda$ and $Q=2\lambda$, all normalized correlations in the controlled sector across $s_0D$ are then $O(\exp[-c B^{\delta/(2c_*)}])$. This is an independent way to see the incompatibility. Conversely a uniform critical bound, with $\delta=0$, would give a positive rate in $D$ units under the same hypotheses. A coefficient below threshold in this method is consistent with a true positive transfer gap.

The obstruction concerns a repeated Dirichlet energy estimate. Neither a fixed physical gap nor the construction of a nontrivial continuum theory follows from the one-loop calculation.
