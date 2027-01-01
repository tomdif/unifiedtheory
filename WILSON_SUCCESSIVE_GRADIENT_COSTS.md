# Weighted gradients between arbitrary levels of the sampled Wilson stack

27 December 2026 · Proof for review · [Classical identity](WILSON_STATIONARY_METRIC_TRANSPORT.md) · [Metric extension](WILSON_METRIC_EXTENSION.md) · [Posterior equation](WILSON_POSTERIOR_CONTINUITY.md)

## 1. Statement, including a bounded-reading version

Start at the ordinary four-dimensional $SU(2)$ Wilson law with bare coefficient $b$ and use the [actual normalized 79-path observations](WILSON_PINNED_ENERGY.md#1-model-and-conclusion) at that $b$, $\alpha=12$, $c=1/401$. Write $U^i$ for the original group field at level $i$ and $\mu_i$ for its true law. Take any $0\le i<s$, $N=2^s$, $n=2^{s-i}$, and rectangular fine periods divisible by $N$. Use a smooth gauge-invariant reading $f$ of level $i$ alone, $V=U^s$ and $H(V)=\mathbb E[f(U^i)\mid V]$. Define, with the uniformly equivalent **same metrics at shared levels** of [the extension](WILSON_METRIC_EXTENSION.md#1-statement),
$$
 \begin{aligned}
    \mathfrak E_i(f)&=\mathbb E_{\mu_i}
                      \langle\nabla f,W_i(U^i)\nabla f\rangle,\qquad
                         W_i=\mathsf B_i^{-1},\\
    \mathfrak D_i(f)&=\mathbb E_{\mu_i}\|D_{U^i}(W_i(U^i)\nabla f)\|^2,\\
    \mathcal E_{i,q}(f)&=\sum_{e\text{ at level }i}
                       \|\ |\nabla_e f|\ \|_{L^q(\mu_i)}^2 .
 \end{aligned}
$$
There is a polynomial $P=C N^a$ such that for $b\ge P$ one has
$$
 \boxed{\displaystyle
    \mathfrak E_s(H)+\tfrac1{80}\mathfrak D_s(H)
         \le (n^2+P/b)\mathfrak E_i(f)+e^{-b/P}\mathcal E_{i,2(P+1)}(f).} \tag{1}
$$
The last term may alternatively be replaced by
$$
                         e^{-b/P}|\Lambda_s|\,(\operatorname{osc}f)^2,  \tag{2}
$$
with $\Lambda_s$ the set of final vertices and $\operatorname{osc}f=\sup f-\inf f$. In (1) the metrics are fixed before $b$, the periods, and the two levels are chosen. They have bounds independent even of $N$. The polynomial in the error and threshold still depends on the **full** depth. Formula (2) can become large on big volumes.

The unweighted [bare-to-final bound](WILSON_GRADIENT_INVERSE_COST.md) has a different use. It measures both gradients in the original round metric at leading coefficient $N^2$, with a larger rare term and a size condition. Passing from (1) back to round metrics costs a bounded comparison factor. The assertions here are for the sampled stack, without restrictions on the realized fields.

## 2. Transport at a conditional center

On the simultaneous section below $V$, let $Z^l(V)$ denote level $l$ of the [protected comparison center](WILSON_PROTECTED_STACK.md#2-coercivity-and-a-smooth-center) with no additional retained links. Include tree links in the arrays. Write $A=\mathrm d Z^i(V)$ in terminal frames. Define a deterministic correction $T_{i:s}(V)$ from output links to vertex potentials at level $i$ as follows. For $l=s-1,\ldots,i$ use the one-step extended adjusted matrix $M_l(Z^{l+1})$ and transport kernel $T_l[Z^{l+1}]$ of [the metric construction](WILSON_STATIONARY_METRIC_TRANSPORT.md#1-result), with $Z^s=V$. Write
$$
 \begin{aligned}
     L_{s:s}&=I,\quad T_{s:s}=0,\\
     L_{l:s}&=M_l(Z^{l+1})L_{l+1:s},\\
     T_{l:s}&=T_l[Z^{l+1}] L_{l+1:s}+E_l T_{l+1:s}.
 \end{aligned}                                                        \tag{3}
$$
Here $E_l$ copies upper vertex potentials to all vertices of each lower cell. Use
$$
                       M_0=A+G_{Z^i}T_{i:s}                         \tag{4}
$$
as a matrix for this two-level comparison. The subscript $0$ in (4) denotes the stationary term, distinct from the single-step notation in (3).

For all data these matrices and their first data derivatives are bounded by $P$ times $e^{-\operatorname{diam}/P}$ in final cells. For (3), each undifferentiated factor has absolute exponential row and column sums bounded by a constant in its own upper units. The same holds in final units with a bounded change since flooring changes distances by at most an additive constant after rescaling. Thus products cost at most $C^{s+1}$ in a common exponential weight. A single derivative introduces at most one protected-center derivative, bounded by $P$ with inverse-polynomial exponential rate. Sum at most $s$ placements, decreasing all weights once to that smaller rate. This gives a polynomial, including the finite sums in the recursion for $T_{i:s}$. Formula (4) also uses at most two derivatives of the protected center. All formulas repeat with the [cover cutoff convention](WILSON_COVARIANT_VELOCITY.md#3-the-actual-stationary-derivative).

If all final chords are at most a sufficiently small inverse polynomial $1/P_1$, the comparison equals the original classical action, so the center agrees with [the unique regular minimizing history](WILSON_ISOTROPIC_MINIMUM.md#1-results). All levels lie inside the regular formulas of the metric construction. In particular $Z^l=Z_l(Z^{l+1})$ where $Z_l$ is the **one-step** map. By covariance, $\mathrm d Z_l\, G_{Z^{l+1}}=G_{Z^l} E_l$, since rotations are extended constantly within a cell. The chain rule in (3) now gives $M_0=L_{i:s}$. From [the exact identity (3)](WILSON_STATIONARY_METRIC_TRANSPORT.md#1-result),
$$
     n^{-2} M_0^*\mathsf B_i(Z^i)M_0+\eta D_V^*D_V\preceq\mathsf B_s(V),
                        \qquad \eta=1/80.                            \tag{5}
$$

For arbitrary data (5) holds with the additional diagonal cost $\sum_v q_v|a_v|^2$ on testing against $a$ on the right, with
$$
           0\le q_v(V)\le P,\qquad \mathbb E q_v\le e^{-b/P}.         \tag{6}
$$
To verify this locally, put back **all** the discarded positive squares in (5), using $2^{-(s-l)} L_{l:s}$ for the normalized product at level $l$ in those squares, including the final $C_{s-1}[V]$ square. The resulting difference of the two sides vanishes identically on regular data at threshold $1/P_1$. The preceding derivative estimates, (1) of [the extension](WILSON_METRIC_EXTENSION.md), and a sum over $s$ choices give polynomial exponential bounds for its entries and first derivatives. Apply the folded comparison [there, (5)](WILSON_METRIC_EXTENSION.md#4-inverse-maps-and-localized-identities). Absolute row sums of the residual are at most $P e^{-R_v/P}$ with $R_v$ the distance to a violating face. The [simultaneous moment estimate](WILSON_STACK_ENERGY_MOMENTS.md#3-one-exponential-inequality-including-the-transformed-variables) implies violation probability at each site at most $e^{-b/P}$. Sum an exponential over all possible violating sites to obtain (6). By symmetry of the matrix, the row sums bound the form using $2|a_v||a_w|\le|a_v|^2+|a_w|^2$. Discarding the restored positive squares now proves the assertion.

## 3. The true conditional transport

Set $h=\nabla f(U^i)$, using the **original** derivatives including tree entries in the section. All individual magnitudes, and the scalar $\langle h,W_i(U^i)h\rangle$, retain their original values by gauge invariance and covariance. The posterior continuity equation, with $B$ its level-$i$ regular fluctuation matrix, gives
$$
    \nabla H=\mathbb E[M^*h\mid V]+\mathcal Y,\qquad
            M=A+B+G_{U^i} T_{i:s}.                                  \tag{7}
$$
Here $B$ has zero tree rows, and $G_{U^i}^* h=0$. For $\mathcal Y$ one has both
$$
 \begin{aligned}
     \mathbb E|\mathcal Y|^2 &\le e^{-b/P}\mathcal E_{i,2(P+1)}(f),\\
     \sup_v\mathbb E|\mathcal Y_v|&\le e^{-b/P}\operatorname{osc} f .
 \end{aligned}                                                        \tag{8}
$$
Use [the functional estimate (3)](WILSON_POSTERIOR_CONTINUITY.md#1-statement) and Hölder for the first. For the second, the same residual is the covariance with the sum of the [local defects (7)](WILSON_POSTERIOR_CONTINUITY.md#3-the-exact-defect-of-the-compact-velocity). Each defect is bounded by $Pb e^{-d/P}$, vanishes except on a set of true joint probability at most $e^{-b/P}$, and is multiplied in the covariance by $f-\mathbb E[f\mid V]$. Sum those bounds.

We claim that for arbitrary output vectors $a$ the conditional version of (5) reads
$$
 \begin{aligned}
     n^{-2}\mathbb E[\langle Ma,\mathsf B_i(U^i)Ma\rangle\mid V]
             +\eta\|D_V a\|^2
       &\le\langle a,\mathsf B_s(V)a\rangle
                    +(P/b)|a|^2+\sum_v q_v|a_v|^2,                  \tag{9}
 \end{aligned}
$$
with weights still obeying (6). Here the input metric must move with the field.

To prove (9), take the indicators $J_e(V)$ of [the regular Gram estimate](WILSON_TRANSPORT_EXPANSION.md#1-one-extra-power-after-averaging) and include the zero displacements at the tree links. For the bounded principal logs $x_e$ relative to $Z_e^i$, and $\Delta=M-M_0$, that estimate and [the gauge adjustment argument](WILSON_GRADIENT_INVERSE_COST.md#3-averaging-before-taking-the-norm) give
$$
 \begin{aligned}
    |\mathbb E[x_e\mid V]|+\mathbb E[|x_e|^2\mid V]
                                     &\le P(b^{-1}+J_e),\\
    |\mathbb E[\Delta_{ev}\mid V]|+\mathbb E[|\Delta_{ev}|^2\mid V]
                                     &\le P e^{-d(e,v)/P}(b^{-1}+J_e).
 \end{aligned}                                                       \tag{10}
$$
In the first bound one may replace the cut log by the principal log since the conditional inner-chart failure probability is at most $e^{-b/P}$ when $J_e=0$. The deterministic boundedness of the log suffices otherwise.

Write $D_{ek}=(\mathsf B_i(U^i)-\mathsf B_i(Z^i))_{ek}$. Taylor through first order on the paths from $Z^i$ determined by $x$ gives
$$
   |\mathbb E[D_{ek}\mid V]|+\mathbb E[|D_{ek}|^2\mid V]
    \le P e^{-d(e,k)/P}
           \left(b^{-1}+\sum_l e^{-d(e,l)/P} J_l\right).             \tag{11}
$$
Indeed (1) of the metric extension controls differentiated entries by exponential diameter bounds throughout the paths. The linear term uses the first moment in (10), and the quadratic remainder uses $2|x_l||x_{l'}|\le |x_l|^2+|x_{l'}|^2$. For the second moment use first derivatives and weighted Cauchy. Working in final cells loses at most a polynomial in $N$ for the counts. In the product $M^*\mathsf B_i(U^i)M$ terms with exactly one of $\Delta,D$ use the signed means (10)–(11). Terms with at least two use the second moments on two of them and deterministic exponential bounds on any third. The product of the two square roots of prices is bounded by their half sum, after retaining the spatial exponential factors. Absolute row sums of the difference from $M_0^*\mathsf B_i(Z^i)M_0$ are therefore bounded by
$$
                     P/b+P\sum_l e^{-d(v,l)/P}J_l .
$$
The second term obeys (6). Combining with the extension of (5) proves (9).

## 4. Duality and the two choices for the residual

Use $a=W_s(V)\nabla H$, $T=\langle a,\mathsf B_s a\rangle$, so $|a|^2\le2T$. Write $P_2$ for the coefficient in $P_2/b$ in (9). Let $\tau=(4P_2+2)/b$, increasing the hypothesis on $b$ so that $0<\tau\le1$. Equation (7) and Young's inequality in the input metric give
$$
  2(1+\tau)T
     \le (1+\tau)^2 n^2 \mathbb E[\langle h,W_i h\rangle\mid V]
       +n^{-2}\mathbb E[\langle Ma,\mathsf B_i Ma\rangle\mid V]
       +2(1+\tau)\langle a,\mathcal Y\rangle.
$$
Substitute (9). The coefficient remaining at $T$ on the left is at least $1+\tau$, since $2\tau-2P_2/b\ge\tau$. Also $(1+\tau)^2 n^2\le n^2+P/b$.

For (1), use up the spare $\tau T$ on the last term at cost $C b|\mathcal Y|^2$, then (8). It remains to average the weighted error. By (7) and the exponential bounds on $W_s,M$,
$$
 |a_v|^2\le P\sum_e e^{-d(v,e)/P}\mathbb E[|h_e|^2\mid V]
                      +P\sum_w e^{-d(v,w)/P}|\mathcal Y_w|^2 .
$$
When multiplying by $q_v$, the second sum uses its deterministic upper bound. For the first sum apply Cauchy in the joint probability using (6), at a cost $e^{-b/P}\|\ |h_e|\ \|_4^2$ after changing $P$. Sum the kernels and apply the first estimate of (8). This proves (1).

For (2) use instead
$$
                         \sup_v|a_v|\le C b\,\operatorname{osc} f.
$$
Indeed the last observation has log derivative in its output link bounded by $12b$ in any unit direction. Differentiating the conditional expectation directly gives a covariance with that score. Use the uniform absolute row bound on $W_s$. Thus the $q_v$ terms cost at most $e^{-b/P}|\Lambda_s|(\operatorname{osc} f)^2$ after expectation. The same holds for the last term involving $\mathcal Y$ by the second estimate of (8). This proves (2).

## 5. Consecutive steps

The true law at level $l$ is an input law in this theorem. In particular one can set $i=l$, $s=l+1$ for all sufficiently early steps and use **the same** intermediate quadratic forms on gradients. The basic amplification is four and the cost of comparing to the round metric need only be paid at the two ends. The derivative term in (1) is strictly positive in directions with nonzero covariant differences. There is no strictly smaller uniform amplification on all gradients established here.

The constants in the posterior estimates used in §3 still depend polynomially on $2^s$. The all-depth regular identity and the all-field metric extension have uniform constants. They do not by themselves make (9) uniform in $s$. In particular the moment estimates on the original prices control a given output cell by a list of fine prices that grows with its depth. The proof has no infrared gap input for the last output.
